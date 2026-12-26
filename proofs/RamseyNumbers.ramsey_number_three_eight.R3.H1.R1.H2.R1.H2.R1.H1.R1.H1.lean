import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-
A triangle-free graph of order 22 with independence number at most six
and minimum degree four lies in one of at most three isomorphism classes.
A vertex of degree four is removed with its neighbours successively at
orders 22, 17, and 12. The small starting catalogues are verified from
the empty graph. Every coverage test and permutation is checked here.
The three final representatives agree with lines 65, 149, 150 of
Brendan McKay's catalogue https://users.cecs.anu.edu.au/~bdm/data/r37_22.g6.
-/

/- Sound Boolean checks for a graph encoded by lists of adjacency masks. -/

namespace RamseyMask

open Finset SimpleGraph

def graph (n : Nat) (adj : List Nat) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (adj[i.val]?.getD 0).testBit j.val = true ∧
    (adj[j.val]?.getD 0).testBit i.val = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : Nat) (adj : List Nat) : DecidableRel (graph n adj).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ (adj[i.val]?.getD 0).testBit j.val = true ∧
    (adj[j.val]?.getD 0).testBit i.val = true))

-- A directed edge requires its reverse, and the two rows must have no common bit.
def graphOK (n : Nat) (adj : List Nat) : Bool :=
  adj.length == n && (List.range n).all fun i =>
    let a := adj[i]?.getD 0
    decide (a < 1 <<< n) && !a.testBit i && (List.range n).all fun j =>
      let b := adj[j]?.getD 0
      !a.testBit j || (b.testBit i && (a &&& b == 0))

def maskSet (n mask : Nat) : Finset (Fin n) :=
  univ.filter fun i => mask.testBit i.val

-- Peel one set bit per step. The zero case also rules out surplus bits.
def independentOK (n : Nat) (adj : List Nat) : Nat → Nat → Bool
  | 0, mask => mask == 0
  | k + 1, mask =>
    let i := mask.log2
    let rest := mask % (1 <<< i)
    mask != 0 && decide (i < n) && ((adj[i]?.getD 0) &&& rest == 0) &&
      independentOK n adj k rest

variable {n k mask : Nat} {adj : List Nat}

private theorem edge_check (h : graphOK n adj = true) (i j : Fin n)
    (hit : (adj[i.val]?.getD 0).testBit j.val = true) :
    i ≠ j ∧ (adj[j.val]?.getD 0).testBit i.val = true ∧
      ((adj[i.val]?.getD 0) &&& (adj[j.val]?.getD 0)) = 0 := by
  simp only [graphOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨_, noLoop⟩, row⟩ := h.2 i.val i.isLt
  constructor
  · rintro rfl
    simp [hit] at noLoop
  · exact (row j.val j.isLt).resolve_left (by simp [hit])

theorem adj_iff (h : graphOK n adj = true) (i j : Fin n) :
    (graph n adj).Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true := by
  refine ⟨fun e => e.2.1, fun hit => ?_⟩
  obtain ⟨hne, reverse, _⟩ := edge_check h i j hit
  exact ⟨hne, hit, reverse⟩

private theorem no_common {a b : Nat} (zero : a &&& b = 0) {i : Nat}
    (ha : a.testBit i = true) (hb : b.testBit i = true) : False := by
  have heq := congrArg (fun x : Nat => x.testBit i) zero
  simp [ha, hb] at heq

theorem triangleFree (h : graphOK n adj = true) : (graph n adj).CliqueFree 3 := by
  intro s hs
  obtain ⟨i, j, v, ij, iv, jv, _⟩ := is3Clique_iff.mp hs
  exact no_common (edge_check h i j ij.2.1).2.2 iv.2.1 jv.2.1

@[simp] theorem mem_maskSet {i : Fin n} :
    i ∈ maskSet n mask ↔ mask.testBit i.val = true := by
  simp [maskSet]

theorem maskSet_insert (h : mask ≠ 0) (hi : mask.log2 < n) :
    maskSet n mask =
      insert (⟨mask.log2, hi⟩ : Fin n) (maskSet n (mask % (1 <<< mask.log2))) := by
  ext x
  rw [mem_maskSet, mem_insert, mem_maskSet, Nat.one_shiftLeft, Nat.testBit_mod_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro hit
    have le := (Nat.le_log2 h).mpr (Nat.ge_two_pow_of_testBit hit)
    rcases le.eq_or_lt with e | lt
    · exact Or.inl (Fin.ext e)
    · exact Or.inr ⟨lt, hit⟩
  · rintro (rfl | ⟨_, hit⟩)
    · exact Nat.testBit_log2 h
    · exact hit

theorem independent (h : independentOK n adj k mask = true) :
    (graph n adj)ᶜ.IsNClique k (maskSet n mask) := by
  induction k generalizing mask with
  | zero =>
    simp only [independentOK, beq_iff_eq] at h
    subst mask
    simp [maskSet]
  | succ k ih =>
    simp only [independentOK, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨hne, hi⟩, zero⟩, rest⟩ := h
    rw [maskSet_insert hne hi]
    apply (ih rest).insert
    intro x hx
    have hit := mem_maskSet.mp hx
    refine ⟨?_, fun adjx => no_common zero adjx.2.1 hit⟩
    rintro rfl
    simp [Nat.one_shiftLeft] at hit

end RamseyMask

namespace Ramsey17

open SimpleGraph Finset

def Block (D : SimpleGraph (Fin 17)) : Prop :=
  ∀ S : Finset (Fin 17), Dᶜ.IsClique S → ∃ J, Dᶜ.IsNClique 5 J ∧ Disjoint J S

-- Pull the proposed neighbourhood back to A, then push the five-set forward.
theorem Block.of_iso {A D : SimpleGraph (Fin 17)} (h : Block A) (e : A ≃g D) : Block D := by
  intro S hS
  let f := e.toEquiv.toEmbedding
  have adj {x y : Fin 17} : D.Adj (f x) (f y) ↔ A.Adj x y := e.map_adj_iff
  let P := univ.filter fun x => f x ∈ S
  have memP (x : Fin 17) : x ∈ P ↔ f x ∈ S := by simp [P]
  have hP : Aᶜ.IsClique P := by
    intro x hx y hy hxy
    have hn := hS ((memP x).mp hx) ((memP y).mp hy) (fun eq => hxy (f.injective eq))
    exact ⟨hxy, fun edge => hn.2 (adj.mpr edge)⟩
  obtain ⟨J, hJ, hd⟩ := h P hP
  refine ⟨J.map f, ⟨?_, (card_map f).trans hJ.card_eq⟩, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    have hn := hJ.isClique ha hb (fun eq => hxy (congrArg f eq))
    exact ⟨hxy, fun edge => hn.2 (adj.mp edge)⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hs
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    exact Finset.disjoint_left.mp hd ha ((memP a).mpr hs)

theorem block_iff_of_iso {A D : SimpleGraph (Fin 17)} (e : A ≃g D) :
    Block A ↔ Block D :=
  ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩

theorem block_of_cover (A : Fin 7 → SimpleGraph (Fin 17)) (checked : ∀ i, Block (A i))
    (cover : ∀ D : SimpleGraph (Fin 17), D.CliqueFree 3 → Dᶜ.CliqueFree 6 →
      ∃ i, Nonempty (A i ≃g D)) :
    ∀ D : SimpleGraph (Fin 17), D.CliqueFree 3 → Dᶜ.CliqueFree 6 → Block D := by
  intro D h3 h6
  obtain ⟨i, ⟨e⟩⟩ := cover D h3 h6
  exact (checked i).of_iso e


end Ramsey17

/- A finite obstruction to adding a vertex. Each mask describes a forbidden
five-set that any prospective independent neighbourhood would have to meet. -/

namespace Ramsey17
open SimpleGraph Finset

def deny (adj : List ℕ) : List ℕ → ℕ → Bool
  | [], _ => false
  | m :: ms, blocked =>
      (List.range 17).all fun i =>
        if m.testBit i && !blocked.testBit i then
          deny adj ms (blocked ||| (adj[i]?.getD 0))
        else true

theorem deny_sound (G : SimpleGraph (Fin 17)) (adj : List ℕ)
    (edge : ∀ i j : Fin 17, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (S : Finset (Fin 17)) (hS : Gᶜ.IsClique S) (ms : List ℕ) (b : ℕ)
    (free : ∀ j ∈ S, b.testBit j.val = false) (ok : deny adj ms b = true) :
    ∃ m ∈ ms, Disjoint (univ.filter (fun j : Fin 17 => m.testBit j.val)) S := by
  induction ms generalizing b with
  | nil => simp [deny] at ok
  | cons m ms ih =>
    by_cases h : Disjoint (univ.filter (fun j : Fin 17 => m.testBit j.val)) S
    · exact ⟨m, List.mem_cons_self, h⟩
    obtain ⟨i, hi, hiS⟩ := Finset.not_disjoint_iff.mp h
    have bit := (Finset.mem_filter.mp hi).2
    rw [deny, List.all_eq_true] at ok
    have step := ok i.val (List.mem_range.mpr i.isLt)
    simp only [bit, free i hiS, Bool.not_false, Bool.and_self, if_true] at step
    have allowed (j : Fin 17) (hj : j ∈ S) :
        (b ||| (adj[i.val]?.getD 0)).testBit j.val = false := by
      have no : ¬G.Adj i j := by
        by_cases he : i = j
        · exact he ▸ G.loopless.irrefl i
        · exact (hS hiS hj he).2
      have zero := Bool.eq_false_iff.mpr (mt (edge i j).mpr no)
      simp [Nat.testBit_or, free j hj, zero]
    obtain ⟨r, hr, dis⟩ := ih _ allowed step
    exact ⟨r, List.mem_cons_of_mem _ hr, dis⟩

end Ramsey17

/- The seven local obstructions, in McKay's graph6 order. -/
namespace Ramsey17

def a0 : List ℕ := [115200, 75904, 38144, 106816, 86176, 11792, 23560, 34322, 18956, 4513, 65764, 33122, 8788, 20522, 8529, 2189, 1051]
def f0 : List ℕ := [31, 102688, 76292, 4139, 42256, 82084, 65764, 542]
set_option maxHeartbeats 4000000 in
theorem d0 : deny a0 f0 0 = true := by decide +kernel

def a1 : List ℕ := [99840, 86144, 43264, 75920, 53512, 90688, 39968, 33546, 66708, 6305, 24897, 16972, 8786, 5164, 3122, 213, 299]
def f1 : List ℕ := [47, 123392, 2225, 33834, 82116, 39200, 3248, 299]
set_option maxHeartbeats 4000000 in
theorem d1 : deny a1 f1 0 = true := by decide +kernel

def a2 : List ℕ := [66320, 33936, 83976, 45060, 99, 43536, 87056, 94210, 59393, 21537, 10818, 5412, 2760, 1448, 964, 65834, 32965]
def f2 : List ℕ := [103, 68120, 37908, 2123, 70928, 43536, 1193, 16427]
set_option maxHeartbeats 4000000 in
theorem d2 : deny a2 f2 0 = true := by decide +kernel

def a3 : List ℕ := [1920, 83972, 45058, 115232, 106816, 11528, 22032, 30721, 20529, 10313, 98401, 33442, 65988, 692, 458, 3100, 5146]
def f3 : List ℕ := [458, 20529, 76096, 22032, 98752, 2380, 4123]
set_option maxHeartbeats 4000000 in
theorem d3 : deny a3 f3 0 = true := by decide +kernel

def a4 : List ℕ := [122880, 8740, 69890, 34960, 17480, 17794, 9104, 69736, 34916, 100418, 77872, 25352, 50308, 3139, 6193, 4873, 1669]
def f4 : List ℕ := [109, 9104, 100418, 18184, 34916, 69736, 403]
set_option maxHeartbeats 4000000 in
theorem d4 : deny a4 f4 0 = true := by decide +kernel

def a5 : List ℕ := [30, 24673, 88065, 99841, 41345, 68226, 70914, 21552, 19024, 12584, 10440, 34084, 33476, 67090, 33158, 22552, 8300]
def f5 : List ℕ := [124, 68225, 5409, 398, 24673, 67090, 8396, 8492, 33158]
set_option maxHeartbeats 4000000 in
theorem d5 : deny a5 f5 0 = true := by decide +kernel

def a6 : List ℕ := [30, 24673, 84993, 98945, 45313, 71938, 71170, 15368, 17968, 10568, 33220, 33444, 16624, 66194, 37126, 19480, 8300]
def f6 : List ℕ := [124, 71169, 71937, 32993, 3098, 10568, 66194, 16504]
set_option maxHeartbeats 4000000 in
theorem d6 : deny a6 f6 0 = true := by decide +kernel

end Ramsey17

namespace Ramsey17
open RamseyMask SimpleGraph Finset

def checkSeed (a f : List ℕ) : Bool :=
  graphOK 17 a && f.all (independentOK 17 a 5) && deny a f 0

theorem seed_sound {a f : List ℕ} (ok : checkSeed a f = true) : Block (graph 17 a) := by
  simp only [checkSeed, Bool.and_eq_true, List.all_eq_true] at ok
  intro S hS
  obtain ⟨m, hm, dis⟩ := deny_sound _ a (adj_iff ok.1.1) S hS f 0
    (fun i _ => Nat.zero_testBit i.val) ok.2
  exact ⟨maskSet 17 m, independent (ok.1.2 m hm), dis⟩

set_option maxHeartbeats 6000000 in
theorem checked0 : Block (graph 17 a0) :=
  seed_sound (f := f0) (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem checked1 : Block (graph 17 a1) :=
  seed_sound (f := f1) (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem checked2 : Block (graph 17 a2) :=
  seed_sound (f := f2) (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem checked3 : Block (graph 17 a3) :=
  seed_sound (f := f3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem checked4 : Block (graph 17 a4) :=
  seed_sound (f := f4) (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem checked5 : Block (graph 17 a5) :=
  seed_sound (f := f5) (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem checked6 : Block (graph 17 a6) :=
  seed_sound (f := f6) (by decide +kernel)

def representatives (i : Fin 7) : SimpleGraph (Fin 17) :=
  match i.val with
  | 0 => graph 17 a0
  | 1 => graph 17 a1
  | 2 => graph 17 a2
  | 3 => graph 17 a3
  | 4 => graph 17 a4
  | 5 => graph 17 a5
  | _ => graph 17 a6

theorem checked : ∀ i, Block (representatives i) := by
  intro i
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6

theorem from_seven
    (cover : ∀ D : SimpleGraph (Fin 17), D.CliqueFree 3 → Dᶜ.CliqueFree 6 →
      ∃ i, Nonempty (representatives i ≃g D)) :
    ∀ D : SimpleGraph (Fin 17), D.CliqueFree 3 → Dᶜ.CliqueFree 6 → Block D :=
  block_of_cover representatives checked cover

end Ramsey17

/- Extend a census by one vertex. A neighbourhood must be independent and hit
every independent k-set of the old graph. Vertex n is the newly added vertex. -/
namespace RamseyGrow

open SimpleGraph Finset
open scoped Classical

variable {n k : ℕ} {I J : Type}

def Covers (k : ℕ) (A : I → SimpleGraph (Fin n)) : Prop :=
  ∀ D : SimpleGraph (Fin n), D.CliqueFree 3 → Dᶜ.CliqueFree (k+1) →
    ∃ i, Nonempty (A i ≃g D)

def Allowed (k : ℕ) (A : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  Aᶜ.IsClique S ∧ ∀ T, Aᶜ.IsNClique k T → ¬ Disjoint T S

def add (A : SimpleGraph (Fin n)) (S : Finset (Fin n)) : SimpleGraph (Option (Fin n)) where
  Adj
    | none, none => False
    | none, some j => j ∈ S
    | some i, none => i ∈ S
    | some i, some j => A.Adj i j
  symm := by
    constructor
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact SimpleGraph.Adj.symm h
  loopless := by
    constructor
    rintro (_ | x) h
    · exact h
    · exact A.loopless.irrefl x h

def grow (A : SimpleGraph (Fin n)) (S : Finset (Fin n)) : SimpleGraph (Fin (n+1)) :=
  (add A S).comap finSuccEquivLast

theorem lift_cover {A : I → SimpleGraph (Fin n)} {B : J → SimpleGraph (Fin (n+1))}
    (base : Covers k A)
    (step : ∀ i S, Allowed k (A i) S → ∃ j, Nonempty (B j ≃g grow (A i) S)) :
    Covers k B := by
  intro D h3 hk
  let p : Fin n ↪ Fin (n+1) := ⟨Fin.castSucc, fun _ _ h => Fin.ext (congrArg (@Fin.val (n+1)) h)⟩
  let G := D.comap p
  let inc : G ↪g D := SimpleGraph.Embedding.comap p D
  let inc' : Gᶜ ↪g Dᶜ := SimpleGraph.Embedding.complEquiv inc
  obtain ⟨i, ⟨e⟩⟩ := base G (CliqueFree.comap inc.isContained h3)
    (CliqueFree.comap inc'.isContained hk)
  let f := e.toEquiv.toEmbedding.trans p
  have adj {x y : Fin n} : D.Adj (f x) (f y) ↔ (A i).Adj x y := e.map_adj_iff
  let r := Fin.last n
  let S := univ.filter fun x => D.Adj r (f x)
  have memS (x : Fin n) : x ∈ S ↔ D.Adj r (f x) := by simp [S]
  have ok : Allowed k (A i) S := by
    constructor
    · intro x hx y hy hxy
      refine ⟨hxy, fun a => ?_⟩
      exact h3 _ (is3Clique_triple_iff.mpr
        ⟨(memS x).mp hx, (memS y).mp hy, adj.mpr a⟩)
    · intro T ht dis
      have lifted : Dᶜ.IsNClique k (T.map f) := by
        refine ⟨?_, (card_map f).trans ht.card_eq⟩
        intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
        exact ⟨hxy, fun edge =>
          (ht.isClique ha hb (fun eq => hxy (congrArg f eq))).2 (adj.mp edge)⟩
      apply hk (insert r (T.map f))
      apply lifted.insert
      intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
      exact ⟨(Fin.castSucc_ne_last (e a)).symm, fun edge =>
        Finset.disjoint_left.mp dis ha ((memS a).mpr edge)⟩
  obtain ⟨j, ⟨u⟩⟩ := step i S ok
  let q := (Equiv.optionCongr e.toEquiv).trans finSuccEquivLast.symm
  have root : q none = r := finSuccEquivLast_symm_none
  have old (x : Fin n) : q (some x) = f x := finSuccEquivLast_symm_some (e x)
  have iso : add (A i) S ≃g D := by
    refine ⟨q, ?_⟩
    rintro (_ | x) (_ | y)
    · exact ⟨fun h => D.loopless.irrefl _ h, False.elim⟩
    · rw [root, old]
      exact (memS y).symm
    · rw [root, old, D.adj_comm]
      exact (memS x).symm
    · rw [old, old]
      exact adj
  exact ⟨j, ⟨(u.trans (SimpleGraph.Iso.comap finSuccEquivLast (add (A i) S))).trans iso⟩⟩

theorem bound17 {A : Fin 2576 → SimpleGraph (Fin 16)} (base : Covers 5 A)
    (step : ∀ i S, Allowed 5 (A i) S →
      ∃ j, Nonempty (Ramsey17.representatives j ≃g grow (A i) S)) :
    ∀ D : SimpleGraph (Fin 17), D.CliqueFree 3 → Dᶜ.CliqueFree 6 → Ramsey17.Block D :=
  Ramsey17.from_seven (lift_cover base step)

end RamseyGrow

/- Verify a permutation from a one-vertex extension to a graph encoded by masks.
    The new vertex is the last vertex. No separate symmetry assumptions are needed. -/
namespace RamseyGrow
open RamseyMask SimpleGraph

private def edgeBit (a : List Nat) (i j : Nat) : Bool :=
  i != j && (a[i]?.getD 0).testBit j && (a[j]?.getD 0).testBit i

private theorem edgeBit_iff {n : Nat} (a : List Nat) (i j : Fin n) :
    (graph n a).Adj i j ↔ edgeBit a i.val j.val = true := by
  have ne : i ≠ j ↔ i.val ≠ j.val := ⟨Fin.val_ne_of_ne, Fin.ne_of_val_ne⟩
  simp only [graph, edgeBit, ne, Bool.and_eq_true, bne_iff_ne, and_assoc]

private def extendedBit (n : Nat) (a : List Nat) (m i j : Nat) : Bool :=
  if i = n then j != n && m.testBit j
  else if j = n then m.testBit i
  else edgeBit a i j

private theorem extendedBit_iff {n : Nat} (a : List Nat) (m : Nat) (i j : Fin (n+1)) :
    (grow (graph n a) (maskSet n m)).Adj i j ↔ extendedBit n a m i.val j.val = true := by
  change (add (graph n a) (maskSet n m)).Adj (finSuccEquivLast i) (finSuccEquivLast j) ↔ _
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => simp [add, extendedBit]
    | cast j => simp [add, extendedBit, j.isLt.ne]
  | cast i =>
    cases j using Fin.lastCases with
    | last => simp [add, extendedBit, i.isLt.ne]
    | cast j => simpa [add, extendedBit, i.isLt.ne, j.isLt.ne] using edgeBit_iff a i j

-- A missing permutation entry evaluates to n+1 and fails the range check.
def checkGrowth (n : Nat) (a : List Nat) (m : Nat) (b p : List Nat) : Bool :=
  (List.range (n + 1)).all fun i =>
    let x := p[i]?.getD (n + 1)
    decide (x < n + 1) && (List.range (n + 1)).all fun j =>
      let y := p[j]?.getD (n + 1)
      (i == j || x != y) && (edgeBit b x y == extendedBit n a m i j)

theorem iso_of_checkGrowth {n m : Nat} {a b p : List Nat}
    (ok : checkGrowth n a m b p = true) :
    Nonempty (graph (n + 1) b ≃g grow (graph n a) (maskSet n m)) := by
  simp only [checkGrowth, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at ok
  let f : Fin (n + 1) → Fin (n + 1) := fun i => ⟨p[i.val]?.getD (n + 1), (ok _ i.isLt).1⟩
  have injective : Function.Injective f := by
    intro i j hij
    exact Fin.ext (((ok _ i.isLt).2 _ j.isLt).1.resolve_right
      (fun h => h (congrArg Fin.val hij)))
  let e := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨injective, rfl⟩)
  have forward : grow (graph n a) (maskSet n m) ≃g graph (n + 1) b := by
    refine ⟨e, ?_⟩
    intro i j
    change (graph (n + 1) b).Adj (f i) (f j) ↔ _
    rw [edgeBit_iff, extendedBit_iff]
    exact iff_of_eq (congrArg (fun z : Bool => z = true) (((ok _ i.isLt).2 _ j.isLt).2))
  exact ⟨forward.symm⟩

end RamseyGrow

/- Enumerate possible neighbourhoods by hitting a small list of independent
three-sets. The final search also checks proper subsets of maximal sets. -/
namespace RamseyTiny
open RamseyGrow RamseyMask Finset SimpleGraph

def finish (a out : List Nat) : Nat → Nat → Nat → Bool
  | 0, p, _ => out.contains p
  | k+1, p, b =>
    finish a out k p b &&
      (b.testBit k || p.testBit k ||
        finish a out k (p ||| (1 <<< k)) (b ||| a[k]?.getD 0))

def scan (n : Nat) (a out : List Nat) : List Nat → Nat → Nat → Bool
  | [], p, b => !out.isEmpty && finish a out n p b
  | m :: ms, p, b =>
    if m &&& p != 0 then scan n a out ms p b
    else if m &&& b == m then true
    else (List.range n).all fun k =>
      if m.testBit k && !b.testBit k then
        scan n a out ms (p ||| (1 <<< k)) (b ||| a[k]?.getD 0)
      else true

def screen (n : Nat) (a ms out : List Nat) : Bool :=
  graphOK n a && ms.all (independentOK n a 3) && scan n a out ms 0 0

variable {n : Nat} {a out : List Nat} {S : Finset (Fin n)} {p b : Nat}

private theorem add_bit {x : Fin n} (hx : x ∈ S) (sub : maskSet n p ⊆ S) :
    maskSet n (p ||| (1 <<< x.val)) ⊆ S := by
  intro y hy
  simp only [mem_maskSet, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at hy
  rcases hy with h | h
  · exact sub (mem_maskSet.mpr h)
  · exact (Fin.ext h : x = y) ▸ hx

private theorem more_blocked (g : graphOK n a = true) (ind : (graph n a)ᶜ.IsClique S)
    (free : ∀ y ∈ S, b.testBit y.val = false) {x : Fin n} (hx : x ∈ S) :
    ∀ y ∈ S, (b ||| a[x.val]?.getD 0).testBit y.val = false := by
  intro y hy
  have ne : ¬ (graph n a).Adj x y := by
    by_cases e : x = y
    · exact e ▸ (graph n a).loopless.irrefl x
    · exact (ind hx hy e).2
  have no := Bool.eq_false_iff.mpr (mt (adj_iff g x y).mpr ne)
  simp [Nat.testBit_or, free y hy, no]

private theorem finish_sound (g : graphOK n a = true) (ind : (graph n a)ᶜ.IsClique S)
    (k : Nat) (le : k ≤ n) (sub : maskSet n p ⊆ S)
    (free : ∀ y ∈ S, b.testBit y.val = false)
    (done : ∀ y ∈ S, k ≤ y.val → y ∈ maskSet n p)
    (ok : finish a out k p b = true) :
    ∃ m ∈ out, S = maskSet n m := by
  induction k generalizing p b with
  | zero =>
    refine ⟨p, ?_, Finset.Subset.antisymm (fun y hy => done y hy (Nat.zero_le _)) sub⟩
    simpa [finish] using ok
  | succ k ih =>
    rw [finish, Bool.and_eq_true] at ok
    let x : Fin n := ⟨k, le⟩
    by_cases hm : x ∈ S ∧ x ∉ maskSet n p
    · have fr : b.testBit k = false := free x hm.1
      have zero : p.testBit k = false := Bool.eq_false_iff.mpr (fun h => hm.2 (mem_maskSet.mpr h))
      have inc := ok.2
      simp only [fr, zero, Bool.false_or] at inc
      apply ih (by omega) (add_bit hm.1 sub) (more_blocked g ind free hm.1) _ inc
      intro y hy h
      rcases h.eq_or_lt with e | lt
      · have eq : x = y := Fin.ext e
        subst y
        simp [mem_maskSet]
      · have hit := mem_maskSet.mp (done y hy lt)
        simp [mem_maskSet, hit]
    · apply ih (by omega) sub free _ ok.1
      intro y hy h
      rcases h.eq_or_lt with e | lt
      · have eq : x = y := Fin.ext e
        subst y
        exact of_not_not fun ne => hm ⟨hy, ne⟩
      · exact done y hy lt

private theorem scan_sound (g : graphOK n a = true) (allowed : Allowed 3 (graph n a) S)
    (ms : List Nat) (valid : ms.all (independentOK n a 3) = true)
    (sub : maskSet n p ⊆ S) (free : ∀ y ∈ S, b.testBit y.val = false)
    (ok : scan n a out ms p b = true) :
    ∃ m ∈ out, S = maskSet n m := by
  induction ms generalizing p b with
  | nil =>
    rw [scan, Bool.and_eq_true] at ok
    exact finish_sound g allowed.1 n le_rfl sub free
      (fun y _ hy => (Nat.not_le_of_lt y.isLt hy).elim) ok.2
  | cons m ms ih =>
    rw [List.all_cons, Bool.and_eq_true] at valid
    rw [scan] at ok
    split at ok
    · exact ih valid.2 sub free ok
    obtain ⟨x, hxm, hx⟩ := Finset.not_disjoint_iff.mp (allowed.2 _ (independent valid.1))
    have hit := mem_maskSet.mp hxm
    have fr := free x hx
    split at ok
    · rename_i he
      have eq := congrArg (fun t : Nat => t.testBit x.val) (beq_iff_eq.mp he)
      simp [hit, fr] at eq
    · have next := List.all_eq_true.mp ok x.val (List.mem_range.mpr x.isLt)
      simp only [hit, fr, Bool.not_false, Bool.and_self, if_true] at next
      exact ih valid.2 (add_bit hx sub) (more_blocked g allowed.1 free hx) next

theorem screen_sound {ms : List Nat} (ok : screen n a ms out = true)
    (allowed : Allowed 3 (graph n a) S) : ∃ m ∈ out, S = maskSet n m := by
  simp only [screen, Bool.and_eq_true] at ok
  exact scan_sound ok.1.1 allowed ms ok.1.2 (by simp [maskSet])
    (fun y _ => Nat.zero_testBit y.val) ok.2

abbrev Wit := Nat × Nat × List Nat
abbrev Item := List Nat × List Nat × List Wit

def nextOK (n : Nat) (targets : List (List Nat)) (e : Item) : Bool :=
  screen n e.1 e.2.1 (e.2.2.map Prod.fst) && e.2.2.all fun w =>
    decide (w.2.1 < targets.length) &&
      checkGrowth n e.1 w.1 (targets[w.2.1]?.getD []) w.2.2

abbrev Catalog (n : Nat) (xs : List (List Nat)) (a : {l // l ∈ xs}) :=
  graph n a.val

theorem step {xs : List Item} {targets : List (List Nat)}
    (base : Covers 3 (Catalog n (xs.map Prod.fst)))
    (ok : xs.all (nextOK n targets) = true) :
    Covers 3 (Catalog (n+1) targets) := by
  apply lift_cover base
  rintro ⟨a, ha⟩ S hs
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  have check := List.all_eq_true.mp ok e he
  rw [nextOK, Bool.and_eq_true] at check
  obtain ⟨m, hm, rfl⟩ := screen_sound check.1 hs
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
  have h := List.all_eq_true.mp check.2 w hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨lt, perm⟩ := h
  rw [List.getElem?_eq_getElem lt] at perm
  exact ⟨⟨targets[w.2.1], List.getElem_mem lt⟩, iso_of_checkGrowth perm⟩

theorem start {xs : List (List Nat)} (h : [] ∈ xs) : Covers 3 (Catalog 0 xs) := by
  intro D _ _
  have eq : Catalog 0 xs ⟨[], h⟩ = D := by
    ext i
    exact Fin.elim0 i
  exact ⟨⟨[], h⟩, eq ▸ ⟨SimpleGraph.Iso.refl⟩⟩

theorem append_ok {xs ys : List Item} {targets : List (List Nat)}
    (h : xs.all (nextOK n targets) = true) (g : ys.all (nextOK n targets) = true) :
    (xs ++ ys).all (nextOK n targets) = true := by rw [List.all_append, h, g]; rfl

end RamseyTiny

namespace RamseyTiny
open RamseyGrow
def v0 : List (List Nat) := [[]]
def v1 : List (List Nat) := [[0]]
def v2 : List (List Nat) := [[0, 0], [2, 1]]
def v3 : List (List Nat) := [[0, 0, 0], [4, 0, 1], [4, 4, 3]]
def v4 : List (List Nat) := [[8, 0, 0, 1], [8, 8, 0, 3], [8, 8, 8, 7], [4, 8, 1, 2], [12, 8, 1, 3], [12, 12, 3, 3]]
def v5 : List (List Nat) := [[8, 16, 0, 1, 2], [24, 16, 0, 1, 3], [8, 16, 16, 1, 6], [24, 16, 16, 1, 7], [24, 24, 0, 3, 3], [24, 8, 16, 3, 5], [24, 24, 16, 3, 7], [24, 24, 24, 7, 7], [12, 24, 17, 3, 6]]
def v6 : List (List Nat) := [[8, 16, 32, 1, 2, 4], [40, 16, 32, 1, 2, 5], [40, 48, 32, 1, 2, 7], [24, 48, 32, 1, 3, 6], [56, 48, 32, 1, 3, 7], [24, 48, 0, 33, 3, 10], [24, 48, 32, 33, 3, 14], [8, 48, 48, 1, 6, 6], [40, 48, 48, 1, 6, 7], [56, 48, 48, 1, 7, 7], [24, 48, 48, 33, 7, 14], [24, 40, 48, 3, 5, 6], [56, 40, 48, 3, 5, 7], [56, 56, 48, 3, 7, 7], [56, 56, 56, 7, 7, 7]]
def v7 : List (List Nat) := [[40, 16, 96, 65, 2, 5, 12], [40, 80, 96, 65, 2, 5, 14], [40, 112, 96, 65, 2, 7, 14], [40, 48, 96, 65, 66, 7, 28], [24, 48, 96, 65, 3, 6, 12], [24, 112, 96, 65, 3, 6, 14], [56, 112, 96, 65, 3, 7, 14], [24, 112, 96, 97, 3, 14, 14], [56, 112, 112, 65, 7, 7, 14]]
def v8 : List (List Nat) := [[40, 80, 224, 193, 130, 5, 14, 28], [168, 112, 224, 65, 130, 7, 14, 21], [56, 112, 224, 193, 131, 7, 14, 28]]
theorem base0 : Covers 3 (Catalog 0 v0) := start (by decide +kernel)

def t0 : List Item := [
  ([], [], [(0,0,[0])])]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem ok0 : t0.all (nextOK 0 v1) = true := by decide +kernel
theorem base1 : Covers 3 (Catalog 1 v1) := step (xs := t0) base0 ok0

def t1 : List Item := [
  ([0], [], [(0,0,[0, 1]), (1,1,[0, 1])])]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem ok1 : t1.all (nextOK 1 v2) = true := by decide +kernel
theorem base2 : Covers 3 (Catalog 2 v2) := step (xs := t1) base1 ok1

def t2 : List Item := [
  ([0, 0], [], [(0,0,[0, 1, 2]), (1,1,[0, 1, 2]), (2,1,[1, 0, 2]), (3,2,[0, 1, 2])]),
  ([2, 1], [], [(0,1,[0, 2, 1]), (1,2,[2, 0, 1]), (2,2,[0, 2, 1])])]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem ok2 : t2.all (nextOK 2 v3) = true := by decide +kernel
theorem base3 : Covers 3 (Catalog 3 v3) := step (xs := t2) base2 ok2

def t3 : List Item := [
  ([0, 0, 0], [7], [(1,0,[0, 1, 2, 3]), (2,0,[1, 0, 2, 3]), (3,1,[0, 1, 2, 3]), (4,0,[1, 2, 0, 3]), (5,1,[0, 2, 1, 3]), (6,1,[2, 0, 1, 3]), (7,2,[0, 1, 2, 3])]),
  ([4, 0, 1], [], [(0,0,[0, 1, 3, 2]), (1,1,[3, 2, 0, 1]), (2,3,[0, 1, 2, 3]), (3,4,[0, 1, 2, 3]), (4,1,[0, 2, 3, 1]), (6,4,[1, 2, 3, 0])]),
  ([4, 4, 3], [], [(0,1,[0, 1, 3, 2]), (1,4,[0, 1, 3, 2]), (2,4,[1, 0, 3, 2]), (3,5,[0, 1, 2, 3]), (4,2,[0, 1, 3, 2])])]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem ok3 : t3.all (nextOK 3 v4) = true := by decide +kernel
theorem base4 : Covers 3 (Catalog 4 v4) := step (xs := t3) base3 ok3

def t4 : List Item := [
  ([8, 0, 0, 1], [7, 14], [(2,0,[0, 1, 2, 3, 4]), (3,1,[0, 1, 2, 3, 4]), (4,0,[0, 2, 1, 3, 4]), (5,1,[0, 2, 1, 3, 4]), (6,2,[0, 1, 2, 3, 4]), (7,3,[0, 1, 2, 3, 4]), (10,1,[1, 3, 2, 4, 0]), (12,1,[1, 2, 3, 4, 0]), (14,3,[3, 1, 2, 0, 4])]),
  ([8, 8, 0, 3], [7], [(1,1,[0, 1, 2, 4, 3]), (2,1,[1, 0, 2, 4, 3]), (3,4,[0, 1, 2, 3, 4]), (4,2,[1, 2, 0, 4, 3]), (5,5,[0, 1, 2, 3, 4]), (6,5,[1, 0, 2, 3, 4]), (7,6,[0, 1, 2, 3, 4]), (12,3,[1, 2, 3, 4, 0])]),
  ([8, 8, 8, 7], [7], [(1,3,[0, 1, 2, 4, 3]), (2,3,[1, 0, 2, 4, 3]), (3,6,[0, 1, 2, 4, 3]), (4,3,[1, 2, 0, 4, 3]), (5,6,[0, 2, 1, 4, 3]), (6,6,[2, 0, 1, 4, 3]), (7,7,[0, 1, 2, 3, 4])]),
  ([4, 8, 1, 2], [], [(0,0,[0, 1, 3, 4, 2]), (1,2,[4, 0, 1, 3, 2]), (2,2,[0, 4, 3, 1, 2]), (3,5,[3, 4, 1, 2, 0]), (4,2,[1, 0, 4, 3, 2]), (6,5,[1, 4, 3, 2, 0]), (8,2,[0, 1, 3, 4, 2]), (9,5,[3, 2, 1, 4, 0]), (12,5,[1, 2, 3, 4, 0])]),
  ([12, 8, 1, 3], [], [(0,1,[0, 1, 3, 4, 2]), (1,3,[4, 3, 1, 0, 2]), (2,5,[3, 4, 1, 0, 2]), (3,6,[4, 3, 2, 0, 1]), (4,5,[0, 1, 4, 3, 2]), (6,8,[0, 1, 2, 3, 4]), (8,3,[0, 1, 3, 4, 2]), (12,6,[0, 2, 3, 4, 1])]),
  ([12, 12, 3, 3], [], [(0,4,[0, 1, 3, 4, 2]), (1,6,[4, 3, 0, 1, 2]), (2,6,[3, 4, 0, 1, 2]), (3,7,[3, 4, 0, 1, 2]), (4,6,[0, 1, 4, 3, 2]), (8,6,[0, 1, 3, 4, 2]), (12,7,[0, 1, 3, 4, 2])])]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem ok4 : t4.all (nextOK 4 v5) = true := by decide +kernel
theorem base5 : Covers 3 (Catalog 5 v5) := step (xs := t4) base4 ok4

def t5 : List Item := [
  ([8, 16, 0, 1, 2], [7, 14, 21, 28], [(4,0,[0, 1, 2, 3, 4, 5]), (5,1,[0, 1, 2, 3, 4, 5]), (6,1,[1, 0, 2, 4, 3, 5]), (7,2,[0, 1, 2, 3, 4, 5]), (12,1,[2, 1, 3, 5, 4, 0]), (14,2,[3, 1, 2, 0, 4, 5]), (20,1,[1, 2, 3, 4, 5, 0]), (21,2,[0, 4, 2, 3, 1, 5]), (28,2,[3, 4, 2, 0, 1, 5])]),
  ([24, 16, 0, 1, 3], [7, 14, 28], [(4,1,[0, 2, 1, 3, 5, 4]), (5,2,[5, 3, 4, 2, 0, 1]), (6,3,[0, 1, 2, 3, 4, 5]), (7,4,[0, 1, 2, 3, 4, 5]), (10,5,[0, 1, 2, 3, 4, 5]), (12,3,[1, 2, 3, 4, 5, 0]), (14,6,[0, 1, 2, 3, 4, 5]), (20,2,[0, 2, 4, 3, 5, 1]), (28,4,[1, 2, 3, 4, 5, 0])]),
  ([8, 16, 16, 1, 6], [7, 14], [(2,1,[1, 0, 2, 4, 5, 3]), (3,3,[0, 1, 2, 3, 5, 4]), (4,1,[1, 2, 0, 4, 5, 3]), (5,3,[0, 2, 1, 3, 5, 4]), (6,7,[0, 1, 2, 3, 4, 5]), (7,8,[0, 1, 2, 3, 4, 5]), (10,3,[2, 4, 3, 5, 0, 1]), (12,3,[2, 3, 4, 5, 0, 1]), (14,8,[3, 1, 2, 0, 4, 5])]),
  ([24, 16, 16, 1, 7], [7, 14], [(2,2,[0, 1, 2, 3, 5, 4]), (3,4,[0, 1, 2, 3, 5, 4]), (4,2,[0, 2, 1, 3, 5, 4]), (5,4,[0, 2, 1, 3, 5, 4]), (6,8,[0, 1, 2, 3, 5, 4]), (7,9,[0, 1, 2, 3, 4, 5]), (10,6,[1, 3, 2, 4, 5, 0]), (12,6,[1, 2, 3, 4, 5, 0]), (14,10,[0, 1, 2, 3, 4, 5])]),
  ([24, 24, 0, 3, 3], [7, 28], [(4,7,[1, 2, 0, 4, 5, 3]), (5,8,[5, 4, 3, 1, 2, 0]), (6,8,[4, 5, 3, 1, 2, 0]), (7,9,[4, 5, 3, 1, 2, 0]), (12,8,[1, 2, 3, 5, 4, 0]), (20,8,[1, 2, 3, 4, 5, 0]), (28,9,[1, 2, 3, 4, 5, 0])]),
  ([24, 8, 16, 3, 5], [7], [(1,2,[5, 3, 4, 0, 1, 2]), (2,3,[1, 0, 2, 4, 5, 3]), (3,8,[5, 4, 3, 1, 0, 2]), (4,3,[1, 2, 0, 5, 4, 3]), (5,8,[5, 3, 4, 0, 1, 2]), (6,11,[0, 1, 2, 3, 4, 5]), (7,12,[0, 1, 2, 3, 4, 5]), (12,6,[1, 2, 0, 5, 4, 3]), (18,6,[1, 0, 2, 4, 5, 3])]),
  ([24, 24, 16, 3, 7], [7], [(1,4,[0, 1, 2, 4, 5, 3]), (2,4,[1, 0, 2, 4, 5, 3]), (3,9,[4, 5, 3, 1, 0, 2]), (4,8,[1, 2, 0, 4, 5, 3]), (5,12,[0, 1, 2, 3, 5, 4]), (6,12,[1, 0, 2, 3, 5, 4]), (7,13,[0, 1, 2, 3, 4, 5]), (12,10,[1, 2, 0, 5, 4, 3])]),
  ([24, 24, 24, 7, 7], [7], [(1,9,[0, 1, 2, 4, 5, 3]), (2,9,[1, 0, 2, 4, 5, 3]), (3,13,[0, 1, 2, 4, 5, 3]), (4,9,[1, 2, 0, 4, 5, 3]), (5,13,[0, 2, 1, 4, 5, 3]), (6,13,[2, 0, 1, 4, 5, 3]), (7,14,[0, 1, 2, 3, 4, 5])]),
  ([12, 24, 17, 3, 6], [], [(0,5,[0, 1, 3, 4, 5, 2]), (1,6,[5, 0, 1, 3, 4, 2]), (2,6,[0, 5, 4, 3, 1, 2]), (3,10,[4, 5, 0, 1, 3, 2]), (4,6,[1, 0, 5, 4, 3, 2]), (6,10,[0, 5, 4, 3, 1, 2]), (8,6,[1, 3, 4, 5, 0, 2]), (12,10,[1, 0, 5, 4, 3, 2]), (16,6,[0, 1, 3, 4, 5, 2]), (17,10,[4, 3, 1, 0, 5, 2]), (24,10,[0, 1, 3, 4, 5, 2])])]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem ok5 : t5.all (nextOK 5 v6) = true := by decide +kernel
theorem base6 : Covers 3 (Catalog 6 v6) := step (xs := t5) base5 ok5

def t6 : List Item := [
  ([8, 16, 32, 1, 2, 4], [7, 14, 21, 28, 35, 42, 49, 56], []),
  ([40, 16, 32, 1, 2, 5], [7, 14, 21, 28, 42, 56], [(12,0,[0, 1, 2, 3, 4, 5, 6]), (14,1,[0, 1, 2, 3, 4, 5, 6]), (28,1,[0, 4, 2, 3, 1, 5, 6])]),
  ([40, 48, 32, 1, 2, 7], [7, 14, 21, 28, 56], [(12,1,[2, 1, 3, 5, 4, 6, 0]), (14,2,[0, 1, 2, 3, 4, 5, 6]), (20,1,[1, 2, 3, 4, 5, 6, 0]), (21,2,[1, 0, 2, 4, 3, 5, 6]), (28,3,[0, 1, 2, 3, 4, 5, 6])]),
  ([24, 48, 32, 1, 3, 6], [7, 14, 28, 56], [(10,1,[0, 6, 4, 5, 3, 1, 2]), (12,4,[0, 1, 2, 3, 4, 5, 6]), (14,5,[0, 1, 2, 3, 4, 5, 6]), (20,1,[1, 2, 0, 4, 6, 5, 3]), (28,5,[2, 3, 4, 5, 6, 0, 1])]),
  ([56, 48, 32, 1, 3, 7], [7, 14, 28, 56], [(10,2,[5, 6, 4, 0, 2, 1, 3]), (12,5,[1, 2, 3, 4, 5, 6, 0]), (14,6,[0, 1, 2, 3, 4, 5, 6]), (20,2,[1, 2, 0, 4, 6, 5, 3]), (28,6,[1, 2, 3, 4, 5, 6, 0])]),
  ([24, 48, 0, 33, 3, 10], [7, 14, 28, 37, 52], [(4,0,[0, 2, 1, 3, 5, 6, 4]), (5,1,[6, 0, 4, 2, 3, 5, 1]), (6,1,[0, 6, 4, 5, 3, 2, 1]), (7,2,[5, 6, 4, 0, 2, 3, 1]), (12,1,[2, 0, 4, 6, 5, 3, 1]), (14,2,[0, 6, 4, 5, 3, 2, 1]), (20,1,[2, 3, 4, 5, 6, 0, 1]), (28,2,[2, 0, 4, 6, 5, 3, 1]), (36,1,[0, 2, 4, 3, 5, 6, 1]), (37,2,[5, 3, 4, 2, 0, 6, 1]), (52,2,[0, 2, 4, 3, 5, 6, 1])]),
  ([24, 48, 32, 33, 3, 14], [7, 14, 28], [(4,1,[0, 2, 1, 3, 5, 6, 4]), (5,3,[5, 3, 4, 2, 0, 6, 1]), (6,5,[0, 1, 2, 3, 4, 6, 5]), (7,6,[0, 1, 2, 3, 4, 6, 5]), (10,2,[0, 6, 4, 5, 3, 1, 2]), (12,5,[3, 4, 5, 6, 0, 1, 2]), (14,7,[0, 1, 2, 3, 4, 5, 6]), (20,3,[0, 2, 4, 3, 5, 6, 1]), (28,6,[2, 3, 4, 5, 6, 0, 1])]),
  ([8, 48, 48, 1, 6, 6], [7, 14, 49, 56], []),
  ([40, 48, 48, 1, 6, 7], [7, 14, 56], [(10,5,[3, 1, 2, 0, 5, 6, 4]), (12,5,[3, 2, 1, 0, 5, 6, 4]), (14,7,[0, 5, 6, 4, 2, 3, 1])]),
  ([56, 48, 48, 1, 7, 7], [7, 14, 56], [(10,7,[1, 3, 2, 4, 5, 6, 0]), (12,7,[1, 2, 3, 4, 5, 6, 0]), (14,8,[0, 1, 2, 3, 4, 5, 6])]),
  ([24, 48, 48, 33, 7, 14], [7, 14], [(2,2,[0, 1, 2, 3, 5, 6, 4]), (3,6,[0, 1, 2, 3, 5, 6, 4]), (4,2,[0, 2, 1, 3, 5, 6, 4]), (5,6,[0, 2, 1, 3, 5, 6, 4]), (6,7,[0, 5, 6, 4, 3, 1, 2]), (7,8,[0, 1, 2, 3, 4, 6, 5]), (10,6,[3, 1, 2, 0, 6, 5, 4]), (12,6,[3, 2, 1, 0, 6, 5, 4]), (14,8,[3, 1, 2, 0, 6, 4, 5])]),
  ([24, 40, 48, 3, 5, 6], [7, 56], [(12,3,[3, 4, 5, 6, 0, 1, 2]), (18,3,[3, 5, 4, 0, 6, 1, 2]), (33,3,[5, 3, 4, 0, 1, 6, 2])]),
  ([56, 40, 48, 3, 5, 7], [7, 56], [(12,6,[1, 2, 0, 6, 4, 5, 3]), (18,6,[1, 0, 2, 4, 6, 5, 3])]),
  ([56, 56, 48, 3, 7, 7], [7, 56], [(12,8,[1, 2, 0, 6, 4, 5, 3])]),
  ([56, 56, 56, 7, 7, 7], [7, 56], [])]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem ok6 : t6.all (nextOK 6 v7) = true := by decide +kernel
theorem base7 : Covers 3 (Catalog 7 v7) := step (xs := t6) base6 ok6

def t7 : List Item := [
  ([40, 16, 96, 65, 2, 5, 12], [7, 14, 21, 28, 42, 56, 67, 81, 98, 112], []),
  ([40, 80, 96, 65, 2, 5, 14], [7, 14, 21, 28, 42, 56, 81, 112], [(28,0,[0, 1, 2, 3, 4, 5, 6, 7])]),
  ([40, 112, 96, 65, 2, 7, 14], [7, 14, 21, 28, 56, 81, 112], [(20,0,[0, 6, 7, 5, 1, 3, 2, 4]), (21,1,[0, 1, 2, 3, 4, 5, 6, 7]), (28,1,[3, 1, 2, 0, 4, 6, 5, 7])]),
  ([40, 48, 96, 65, 66, 7, 28], [7, 14, 21, 28, 56, 67], [(14,1,[3, 1, 2, 0, 4, 6, 7, 5]), (21,1,[1, 3, 2, 4, 0, 6, 7, 5])]),
  ([24, 48, 96, 65, 3, 6, 12], [7, 14, 28, 56, 67, 97, 112], []),
  ([24, 112, 96, 65, 3, 6, 14], [7, 14, 28, 56, 97, 112], []),
  ([56, 112, 96, 65, 3, 7, 14], [7, 14, 28, 56, 112], [(20,1,[0, 2, 1, 3, 7, 5, 6, 4]), (28,2,[0, 1, 2, 3, 4, 5, 6, 7])]),
  ([24, 112, 96, 97, 3, 14, 14], [7, 14, 28, 97, 112], []),
  ([56, 112, 112, 65, 7, 7, 14], [7, 14, 56, 112], [])]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem ok7 : t7.all (nextOK 7 v8) = true := by decide +kernel
theorem base8 : Covers 3 (Catalog 8 v8) := step (xs := t7) base7 ok7

end RamseyTiny

namespace RamseyDirect12
open SimpleGraph RamseyMask

-- In the exact order of the final seed layer in opt17_small.json.
def v8 : List (List Nat) :=
  [[40,80,224,193,130,5,14,28],
   [168,112,224,65,130,7,14,21],
   [56,112,224,193,131,7,14,28]]

-- Check the three degree sums directly, without computing edge finsets.
set_option maxHeartbeats 2000000 in
private theorem totals : ∀ i : Fin 3,
    (∑ x : Fin 8, (graph 8 (v8[i.val]?.getD [])).degree x) = 20 + 2 * i.val := by
  decide +kernel

theorem h8 (h : RamseyGrow.Covers 3 (fun i : Fin 3 => graph 8 (v8[i.val]?.getD [])))
    (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 4) : 10 ≤ G.edgeFinset.card := by
  obtain ⟨i, ⟨e⟩⟩ := h G tri small
  have count := totals i
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, e.card_edgeFinset_eq] at count
  omega

end RamseyDirect12

/- Elementary upper bounds R(3,3) ≤ 6, R(3,4) ≤ 9 and R(3,5) ≤ 14. -/

namespace RamseySmall

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {k : ℕ}

-- An independent k-set among the non-neighbours extends by the deleted vertex.
theorem peel (G : SimpleGraph V) (h3 : G.CliqueFree 3)
    (hk : Gᶜ.CliqueFree (k + 1)) (v : V) :
    (G.induce (Gᶜ.neighborSet v)).CliqueFree 3 ∧
    (G.induce (Gᶜ.neighborSet v))ᶜ.CliqueFree k := by
  have eq : (G.induce (Gᶜ.neighborSet v))ᶜ = Gᶜ.induce (Gᶜ.neighborSet v) := by
    ext x y
    change (x ≠ y ∧ ¬G.Adj x.val y.val) ↔ (x.val ≠ y.val ∧ ¬G.Adj x.val y.val)
    exact ⟨fun h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩,
      fun h => ⟨fun e => h.1 (congrArg Subtype.val e), h.2⟩⟩
  rw [eq, cliqueFree_induce_iff, cliqueFree_induce_iff]
  refine ⟨h3.cliqueFreeOn, ?_⟩
  intro t ht hc
  exact hk (insert v t) (hc.insert (fun _ hb => ht hb))

variable [Fintype V]

-- In a triangle-free graph every open neighbourhood is independent.
theorem degree_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.CliqueFree 3) (hk : Gᶜ.CliqueFree k) (v : V) : G.degree v < k := by
  have independent : Gᶜ.IsClique (G.neighborFinset v) := by
    rw [G.coe_neighborFinset, G.isClique_compl]
    exact G.isIndepSet_neighborSet_of_triangleFree h3 v
  exact lt_of_not_ge fun h => hk.mono h (G.neighborFinset v) ⟨independent, rfl⟩

theorem r33_card (G : SimpleGraph V) (h3 : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 3) :
    Fintype.card V ≤ 5 := by
  by_contra! many
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have lo := degree_lt G h3 hc v
  have hi := degree_lt Gᶜ hc (by simpa using h3 : Gᶜᶜ.CliqueFree 3) v
  rw [G.degree_compl] at hi
  omega

theorem r34_card (G : SimpleGraph V) (h3 : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) :
    Fintype.card V ≤ 8 := by
  by_contra! many
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  -- Equality would force a cubic graph on nine vertices.
  have forced (w : V) : G.degree w = 3 ∧ Fintype.card V = 9 := by
    have up := degree_lt G h3 hc w
    obtain ⟨ht, hi⟩ := peel G h3 hc w
    have rem := r33_card _ ht hi
    rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl] at rem
    omega
  have deg (w : V) : G.degree w = 3 := (forced w).1
  have handshake := G.sum_degrees_eq_twice_card_edges
  simp only [deg, sum_const, card_univ, nsmul_eq_mul, (forced v).2] at handshake
  omega

theorem r35_card (G : SimpleGraph V) (h3 : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) :
    Fintype.card V ≤ 13 := by
  by_contra! many
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have up := degree_lt G h3 hc v
  obtain ⟨ht, hi⟩ := peel G h3 hc v
  have rem := r34_card _ ht hi
  rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl] at rem
  omega

theorem r35_of_card (G : SimpleGraph V) (card : 14 ≤ Fintype.card V)
    (h3 : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) : False :=
  (Nat.not_lt_of_ge (r35_card G h3 hc)) card

theorem r35 : ∀ G : SimpleGraph (Fin 14), G.CliqueFree 3 → Gᶜ.CliqueFree 5 → False :=
  fun G => r35_of_card G (by simp)

end RamseySmall

/- Removing a vertex and its neighbourhood leaves a smaller Ramsey graph.
This also reconstructs the entire labelled extension, including repeated rows. -/
namespace RamseyRoot
open SimpleGraph Finset
open scoped Classical

variable {V I : Type} [Fintype V] {n d k : ℕ}

abbrev Nodes (n d : ℕ) := Option (Fin n ⊕ Fin d)

def build (A : SimpleGraph (Fin n)) (R : Fin d → Finset (Fin n)) : SimpleGraph (Nodes n d) where
  Adj
    | some (.inl x), some (.inl y) => A.Adj x y
    | some (.inl x), some (.inr i) => x ∈ R i
    | some (.inr i), some (.inl x) => x ∈ R i
    | none, some (.inr _) => True
    | some (.inr _), none => True
    | _, _ => False
  symm := by
    constructor
    rintro (_ | (x | i)) (_ | (y | j)) h <;> first | exact h | exact SimpleGraph.Adj.symm h
  loopless := by
    constructor
    rintro (_ | (x | i)) h
    · exact h
    · exact A.loopless.irrefl x h
    · exact h

def admissible (A : SimpleGraph (Fin n)) (R : Fin d → Finset (Fin n)) (k : ℕ) : Prop :=
  (∀ i, Aᶜ.IsClique (R i)) ∧
  ∀ (S : Finset (Fin n)) (T : Finset (Fin d)), Aᶜ.IsClique S →
    (∀ i ∈ T, Disjoint S (R i)) → S.card + T.card ≤ k

theorem necessary (A : SimpleGraph (Fin n)) (R : Fin d → Finset (Fin n))
    (tri : (build A R).CliqueFree 3) (small : (build A R)ᶜ.CliqueFree (k+1)) :
    admissible A R k := by
  let p : Fin n ↪ Nodes n d := ⟨fun x => some (.inl x), by intro x y; simp⟩
  let q : Fin d ↪ Nodes n d := ⟨fun i => some (.inr i), by intro x y; simp⟩
  constructor
  · intro i x hx y hy hxy
    exact ⟨hxy, fun edge => tri {q i, p x, p y} (is3Clique_triple_iff.mpr ⟨hx, hy, edge⟩)⟩
  intro S T hS misses
  have apart : Disjoint (S.map p) (T.map q) := by
    apply Finset.disjoint_left.mpr
    intro z hz ht
    obtain ⟨x, _, rfl⟩ := mem_map.mp hz
    obtain ⟨i, _, hi⟩ := mem_map.mp ht
    change some (Sum.inr i : Fin n ⊕ Fin d) = some (.inl x) at hi
    simp at hi
  have ind : (build A R)ᶜ.IsClique (S.map p ∪ T.map q : Finset (Nodes n d)) := by
    intro x hx y hy hxy
    refine ⟨hxy, ?_⟩
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact (hS hu hv (fun h => hxy (congrArg p h))).2
    · obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hy
      exact Finset.disjoint_left.mp (misses i hi) hu
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hy
      exact Finset.disjoint_left.mp (misses i hi) hu
    · obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      obtain ⟨j, _, rfl⟩ := mem_map.mp hy
      exact id
  have size : (S.map p ∪ T.map q).card = S.card + T.card := by
    rw [Finset.card_union_of_disjoint apart, card_map, card_map]
  by_contra! lt
  exact small.mono (show k+1 ≤ (S.map p ∪ T.map q).card by omega) _ ⟨ind, rfl⟩

theorem reconstruct (A : I → SimpleGraph (Fin n))
    (cover : ∀ H : SimpleGraph (Fin n), H.CliqueFree 3 → Hᶜ.CliqueFree k →
      ∃ i, Nonempty (A i ≃g H))
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (card : Fintype.card V = n+d+1)
    (deg : G.degree v = d) (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree (k+1)) :
    ∃ (i : I) (R : Fin d → Finset (Fin n)), admissible (A i) R k ∧ Nonempty (build (A i) R ≃g G) := by
  let H := G.induce (Gᶜ.neighborSet v)
  have triH : H.CliqueFree 3 := by
    unfold H
    rw [cliqueFree_induce_iff]
    exact tri.cliqueFreeOn
  have smallH : Hᶜ.CliqueFree k := by
    have eq : Hᶜ = Gᶜ.induce (Gᶜ.neighborSet v) := by
      ext x y
      change (x ≠ y ∧ ¬G.Adj x.val y.val) ↔ (x.val ≠ y.val ∧ ¬G.Adj x.val y.val)
      exact ⟨fun h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩,
        fun h => ⟨fun e => h.1 (congrArg Subtype.val e), h.2⟩⟩
    rw [eq, cliqueFree_induce_iff]
    intro s hs hc
    exact small _ (hc.insert (fun _ h => hs h))
  let a : Fin n ≃ Gᶜ.neighborSet v := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Gᶜ.card_neighborSet_eq_degree v, G.degree_compl v, card, deg]
    omega)
  let q : Fin d ≃ G.neighborSet v := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, G.card_neighborSet_eq_degree v, deg])
  let iso := SimpleGraph.Iso.comap a H
  let emb : (H.comap a)ᶜ ↪g Hᶜ := SimpleGraph.Embedding.complEquiv iso.toEmbedding
  obtain ⟨i, ⟨e⟩⟩ := cover (H.comap a) (CliqueFree.comap iso.toEmbedding.isContained triH)
    (CliqueFree.comap emb.isContained smallH)
  let p := (e.trans iso).toEquiv
  have old (x y : Fin n) : G.Adj (p x) (p y) ↔ (A i).Adj x y := (e.trans iso).map_rel_iff
  have out (x : Fin n) : Gᶜ.Adj v (p x) := (p x).property
  have hit (j : Fin d) : G.Adj v (q j) := (q j).property
  have sep (x : Fin n) (j : Fin d) : (p x).val ≠ (q j).val := by
    intro eq
    exact (out x).2 (eq.symm ▸ hit j)
  let f : Nodes n d → V
    | none => v
    | some (.inl x) => p x
    | some (.inr j) => q j
  have inj : Function.Injective f := by
    rintro (_ | (x | r)) (_ | (y | s)) h
    · rfl
    · exact ((out y).1 h).elim
    · exact ((hit s).ne h).elim
    · exact ((out x).1 h.symm).elim
    · rw [p.injective (Subtype.ext h)]
    · exact (sep x s h).elim
    · exact ((hit r).ne h.symm).elim
    · exact (sep y r h.symm).elim
    · rw [q.injective (Subtype.ext h)]
  let b := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by simp [Nodes, card]⟩)
  let R := fun j : Fin d => univ.filter fun x : Fin n => G.Adj (p x) (q j)
  have memR (x : Fin n) (j : Fin d) : x ∈ R j ↔ G.Adj (p x) (q j) := by simp [R]
  have u : build (A i) R ≃g G := by
    refine ⟨b, ?_⟩
    rintro (_ | (x | r)) (_ | (y | s))
    · exact iff_false_intro (G.loopless.irrefl v)
    · exact iff_false_intro (out y).2
    · exact iff_true_intro (hit s)
    · exact iff_false_intro (fun h => (out x).2 (SimpleGraph.Adj.symm h))
    · exact old x y
    · exact (memR x s).symm
    · exact iff_true_intro (hit r).symm
    · exact (G.adj_comm _ _).trans (memR y r).symm
    · exact iff_false_intro fun h => tri {v, (q r).val, (q s).val}
        (is3Clique_triple_iff.mpr ⟨hit r, hit s, h⟩)
  have c : (build (A i) R)ᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv u.toEmbedding
  exact ⟨i, R, necessary _ _ (CliqueFree.comap u.toEmbedding.isContained tri)
    (CliqueFree.comap c.isContained small), ⟨u⟩⟩

end RamseyRoot

namespace RamseyRoot
open SimpleGraph Finset
open scoped Classical

variable {n d : ℕ} (A : SimpleGraph (Fin n)) (R : Fin d → Finset (Fin n))

def old : Fin n ↪ Nodes n d := ⟨fun x => some (.inl x), by intro x y; simp⟩
def row : Fin d ↪ Nodes n d := ⟨fun i => some (.inr i), by intro x y; simp⟩

theorem row_degree [DecidableRel (build A R).Adj] (i : Fin d) :
    (build A R).degree (row i) = (R i).card + 1 := by
  have eq : (build A R).neighborFinset (row i) = insert none ((R i).map old) := by
    ext x
    rw [mem_neighborFinset, mem_insert, mem_map]
    rcases x with _ | (x | j)
    · exact iff_of_true trivial (Or.inl rfl)
    · change x ∈ R i ↔ some (Sum.inl x : Fin n ⊕ Fin d) = none ∨
        ∃ y ∈ R i, some (Sum.inl y : Fin n ⊕ Fin d) = some (.inl x)
      simp
    · change False ↔ some (Sum.inr j : Fin n ⊕ Fin d) = none ∨
        ∃ y ∈ R i, some (Sum.inl y : Fin n ⊕ Fin d) = some (.inr j)
      simp
  have fresh : (none : Nodes n d) ∉ (R i).map old := by
    intro h
    obtain ⟨x, _, hx⟩ := mem_map.mp h
    change some (Sum.inl x : Fin n ⊕ Fin d) = none at hx
    simp at hx
  rw [← card_neighborFinset_eq_degree, eq, card_insert_of_notMem fresh, card_map]

def hits (x : Fin n) := univ.filter fun j => x ∈ R j

theorem old_degree [DecidableRel (build A R).Adj] [DecidableRel A.Adj] (x : Fin n) :
    (build A R).degree (old x) = A.degree x + (hits R x).card := by
  have eq : (build A R).neighborFinset (old x) =
      (A.neighborFinset x).map old ∪ (hits R x).map row := by
    ext y
    rw [mem_neighborFinset, mem_union, mem_map, mem_map]
    rcases y with _ | (y | j)
    · change False ↔ (∃ z ∈ A.neighborFinset x, some (Sum.inl z : Fin n ⊕ Fin d) = none) ∨
        ∃ r ∈ hits R x, some (Sum.inr r : Fin n ⊕ Fin d) = none
      simp
    · change A.Adj x y ↔ (∃ z ∈ A.neighborFinset x, some (Sum.inl z : Fin n ⊕ Fin d) = some (.inl y)) ∨
        ∃ r ∈ hits R x, some (Sum.inr r : Fin n ⊕ Fin d) = some (.inl y)
      simp
    · change x ∈ R j ↔ (∃ z ∈ A.neighborFinset x, some (Sum.inl z : Fin n ⊕ Fin d) = some (.inr j)) ∨
        ∃ r ∈ hits R x, some (Sum.inr r : Fin n ⊕ Fin d) = some (.inr j)
      simp [hits]
  have apart : Disjoint ((A.neighborFinset x).map old) ((hits R x).map row : Finset (Nodes n d)) := by
    apply Finset.disjoint_left.mpr
    intro z hz ht
    obtain ⟨y, _, rfl⟩ := mem_map.mp hz
    obtain ⟨j, _, hj⟩ := mem_map.mp ht
    change some (Sum.inr j : Fin n ⊕ Fin d) = some (.inl y) at hj
    simp at hj
  rw [← card_neighborFinset_eq_degree, eq, card_union_of_disjoint apart, card_map, card_map,
    card_neighborFinset_eq_degree]

theorem total_hits : ∑ x, (hits R x).card = ∑ i, (R i).card := by
  simp only [hits, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_filter]
  simp

theorem regular_core {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : SimpleGraph (Fin 15)) [DecidableRel B.Adj] (S : Fin 6 → Finset (Fin 15))
    (iso : build B S ≃g G) (reg : G.IsRegularOfDegree 6) :
    (∀ j, (S j).card = 5) ∧ (∀ x, B.degree x + (hits S x).card = 6) ∧
    B.edgeFinset.card = 30 := by
  have r (j : Fin 6) : (S j).card = 5 := by
    have h := reg (iso (row j))
    rw [iso.degree_eq, row_degree] at h
    omega
  have s (x : Fin 15) : B.degree x + (hits S x).card = 6 := by
    rw [← old_degree, ← iso.degree_eq]
    exact reg _
  refine ⟨r, s, ?_⟩
  have sum : (∑ x, (B.degree x + (hits S x).card)) = ∑ _x : Fin 15, 6 :=
    Finset.sum_congr rfl (fun x _ => s x)
  rw [Finset.sum_add_distrib, total_hits, B.sum_degrees_eq_twice_card_edges] at sum
  simp [r] at sum
  omega

end RamseyRoot

namespace RamseyDirect12
open SimpleGraph Finset RamseyRoot
open scoped Classical

-- If all twelve degrees were three, removing a vertex and its neighbours
-- would leave a triangle-free eight-vertex core with only nine edges.
theorem degree_four
    (h8 : ∀ (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj],
      G.CliqueFree 3 → Gᶜ.CliqueFree 4 → 10 ≤ G.edgeFinset.card)
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 5) : ∃ v, G.degree v = 4 := by
  by_contra! never
  have cubic (v : Fin 12) : G.degree v = 3 := by
    have hi := RamseySmall.degree_lt G tri small v
    obtain ⟨ht, hs⟩ := RamseySmall.peel G tri small v
    have low := RamseySmall.r34_card _ ht hs
    rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl, Fintype.card_fin] at low
    have miss := never v
    omega
  let Core := {H : SimpleGraph (Fin 8) // H.CliqueFree 3 ∧ Hᶜ.CliqueFree 4}
  let core : Core → SimpleGraph (Fin 8) := Subtype.val
  have all (H : SimpleGraph (Fin 8)) (ht : H.CliqueFree 3) (hs : Hᶜ.CliqueFree 4) :
      ∃ i, Nonempty (core i ≃g H) := ⟨⟨H, ht, hs⟩, ⟨SimpleGraph.Iso.refl⟩⟩
  obtain ⟨i, R, _, ⟨e⟩⟩ := reconstruct (k := 4) (d := 3) core all G 0
    (Fintype.card_fin _) (cubic 0) tri small
  have sizes (j : Fin 3) : (R j).card = 2 := by
    have h := cubic (e (row j))
    rw [e.degree_eq, row_degree] at h
    omega
  have oldSum : (∑ x, ((core i).degree x + (hits R x).card)) = ∑ _x : Fin 8, 3 := by
    apply Finset.sum_congr rfl
    intro x _
    rw [← old_degree, ← e.degree_eq]
    exact cubic _
  rw [Finset.sum_add_distrib, total_hits, (core i).sum_degrees_eq_twice_card_edges] at oldSum
  simp [sizes] at oldSum
  have bound := h8 (core i) i.property.1 i.property.2
  omega

theorem direct {I J : Type}
    (h8 : ∀ (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj],
      G.CliqueFree 3 → Gᶜ.CliqueFree 4 → 10 ≤ G.edgeFinset.card)
    (A : I → SimpleGraph (Fin 7)) (B : J → SimpleGraph (Fin 12))
    (base : ∀ H : SimpleGraph (Fin 7), H.CliqueFree 3 → Hᶜ.CliqueFree 4 →
      ∃ i, Nonempty (A i ≃g H))
    (extend : ∀ i (R : Fin 4 → Finset (Fin 7)), admissible (A i) R 4 →
      ∃ j, Nonempty (B j ≃g build (A i) R))
    (G : SimpleGraph (Fin 12)) (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 5) :
    ∃ j, Nonempty (B j ≃g G) := by
  obtain ⟨v, dv⟩ := degree_four h8 G tri small
  obtain ⟨i, R, ok, ⟨iso⟩⟩ := reconstruct (k := 4) A base G v (Fintype.card_fin _) dv tri small
  obtain ⟨j, ⟨e⟩⟩ := extend i R ok
  exact ⟨j, ⟨e.trans iso⟩⟩

end RamseyDirect12

/- Check a relabelling from a rooted extension to a graph given by masks.
    The permutation lists core vertices, then neighbours, then the root. -/
namespace RamseyFour
open SimpleGraph RamseyRoot RamseyMask

variable {n d : Nat}

private def nodes (n d : Nat) : List (Nodes n d) :=
  none :: ((List.finRange n).map (fun x => some (.inl x)) ++
           (List.finRange d).map (fun i => some (.inr i)))

private theorem mem_nodes (x : Nodes n d) : x ∈ nodes n d := by
  rcases x with _ | (x | i) <;> simp [nodes]

private def idx : Nodes n d → Nat
  | none => n + d
  | some (.inl x) => x.val
  | some (.inr i) => n + i.val

private def edgeBit (a : List Nat) (i j : Nat) : Bool :=
  i != j && (a[i]?.getD 0).testBit j && (a[j]?.getD 0).testBit i

private theorem edgeBit_iff (a : List Nat) (i j : Fin n) :
    (graph n a).Adj i j ↔ edgeBit a i.val j.val = true := by
  have ne : i ≠ j ↔ i.val ≠ j.val := ⟨Fin.val_ne_of_ne, Fin.ne_of_val_ne⟩
  simp only [graph, edgeBit, ne, Bool.and_eq_true, bne_iff_ne, and_assoc]

private def buildBit (a r : List Nat) : Nodes n d → Nodes n d → Bool
  | some (.inl x), some (.inl y) => edgeBit a x.val y.val
  | some (.inl x), some (.inr i) => (r[i.val]?.getD 0).testBit x.val
  | some (.inr i), some (.inl x) => (r[i.val]?.getD 0).testBit x.val
  | none, some (.inr _) => true
  | some (.inr _), none => true
  | _, _ => false

private theorem buildBit_iff (a r : List Nat) (i j : Nodes n d) :
    (build (graph n a) (fun k : Fin d => maskSet n (r[k.val]?.getD 0))).Adj i j ↔
      buildBit a r i j = true := by
  rcases i with _ | (x | u) <;> rcases j with _ | (y | v) <;>
    simp [build, buildBit, edgeBit_iff]

def checkRoot (n d : Nat) (a r b p : List Nat) : Bool :=
  (nodes n d).all fun i =>
    let u := p[idx i]?.getD (n + d + 1)
    decide (u < n + d + 1) && (nodes n d).all fun j =>
      let v := p[idx j]?.getD (n + d + 1)
      (decide (i = j) || u != v) && (edgeBit b u v == buildBit a r i j)

theorem iso_of_checkRoot {a r b p : List Nat} (ok : checkRoot n d a r b p = true) :
    Nonempty (graph (n + d + 1) b ≃g
      build (graph n a) (fun j : Fin d => maskSet n (r[j.val]?.getD 0))) := by
  simp only [checkRoot, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at ok
  let f : Nodes n d → Fin (n + d + 1) := fun i =>
    ⟨p[idx i]?.getD (n + d + 1), (ok i (mem_nodes i)).1⟩
  have injective : Function.Injective f := by
    intro i j hij
    exact ((ok i (mem_nodes i)).2 j (mem_nodes j)).1.resolve_right
      (fun h => h (congrArg Fin.val hij))
  let e := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨injective, by simp [Nodes]⟩)
  have forward : build (graph n a) (fun j : Fin d => maskSet n (r[j.val]?.getD 0)) ≃g
      graph (n + d + 1) b := by
    refine ⟨e, ?_⟩
    intro i j
    change (graph (n + d + 1) b).Adj (f i) (f j) ↔ _
    rw [edgeBit_iff, buildBit_iff]
    exact iff_of_eq (congrArg (fun z : Bool => z = true)
      (((ok i (mem_nodes i)).2 j (mem_nodes j)).2))
  exact ⟨forward.symm⟩

end RamseyFour

namespace RamseyDirect
open SimpleGraph RamseyMask RamseyRoot

def a0 : List Nat := [1094, 2089, 177, 210, 2316, 262, 521, 1548, 1584, 2496, 385, 530]
def a1 : List Nat := [198, 2089, 305, 82, 140, 1542, 1289, 529, 2628, 416, 2144, 1282]
def a2 : List Nat := [198, 2089, 305, 82, 1164, 1542, 1289, 529, 2628, 416, 2160, 1282]
def a3 : List Nat := [198, 1065, 2097, 82, 140, 774, 265, 529, 1120, 2208, 2306, 1540]
def a4 : List Nat := [198, 2089, 561, 594, 1164, 262, 1289, 273, 224, 2060, 2128, 1538]
def a5 : List Nat := [198, 553, 1073, 1106, 652, 262, 777, 2321, 224, 2130, 2060, 1664]
def a6 : List Nat := [198, 553, 2097, 1106, 652, 1286, 777, 1297, 224, 2130, 2216, 1540]
def a7 : List Nat := [198, 553, 2097, 1106, 652, 1286, 777, 1297, 2272, 2130, 2216, 1796]
def a8 : List Nat := [198, 2089, 1073, 1106, 652, 774, 777, 273, 224, 2160, 2060, 1538]
def a9 : List Nat := [198, 2089, 1073, 1106, 652, 774, 777, 273, 1248, 2160, 2316, 1538]
def a10 : List Nat := [198, 2089, 1073, 1106, 652, 774, 777, 2321, 1248, 2160, 2316, 1666]
def a11 : List Nat := [70, 41, 305, 338, 2188, 646, 649, 1136, 1548, 2400, 2432, 1552]

def A (i : Fin 12) : SimpleGraph (Fin 12) :=
  match i.val with
  | 0 => graph 12 a0
  | 1 => graph 12 a1
  | 2 => graph 12 a2
  | 3 => graph 12 a3
  | 4 => graph 12 a4
  | 5 => graph 12 a5
  | 6 => graph 12 a6
  | 7 => graph 12 a7
  | 8 => graph 12 a8
  | 9 => graph 12 a9
  | 10 => graph 12 a10
  | _ => graph 12 a11

def records : List (Nat × List Nat) := [
  (1, [1164, 1298, 2272, 2577]),
  (1, [1410, 1553, 2160, 2188]),
  (3, [396, 1248, 1553, 2322]),
  (3, [594, 1548, 2272, 2313]),
  (3, [777, 1604, 2130, 2216]),
  (3, [785, 1136, 1164, 2434]),
  (4, [1696, 2316, 784, 2272]),
  (4, [1696, 2316, 785, 2272]),
  (4, [1696, 2316, 786, 2272]),
  (4, [1696, 2321, 1794, 2180]),
  (4, [1696, 2321, 1794, 2188]),
  (4, [1696, 2321, 1794, 2244]),
  (4, [1696, 770, 2272, 2313]),
  (4, [1696, 786, 2272, 2312]),
  (4, [1696, 786, 2272, 2313]),
  (4, [1696, 1794, 2240, 2313]),
  (4, [1696, 1794, 2244, 2305]),
  (4, [1696, 1794, 2244, 2313]),
  (4, [1696, 1794, 2272, 2313]),
  (4, [2316, 785, 1664, 2272]),
  (4, [2316, 785, 1666, 2272]),
  (4, [2321, 672, 1794, 2188]),
  (4, [2321, 736, 1794, 2188]),
  (8, [1184, 1794, 2188, 2320]),
  (8, [1184, 1794, 2188, 2321]),
  (8, [1248, 1794, 2188, 2320]),
  (8, [1248, 1794, 2188, 2321]),
  (8, [1297, 1664, 2272, 2308]),
  (8, [1297, 1664, 2272, 2316]),
  (8, [1297, 1666, 2272, 2308]),
  (8, [1297, 1666, 2272, 2316]),
  (11, [1065, 1554, 2118, 2433]),
  (11, [1094, 1553, 2089, 2434])]

private def Hit (i : Fin 12) (r : List Nat) : Prop :=
  ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A i)
      (fun j : Fin 4 => maskSet 12 (r[j.val]?.getD 0)))

set_option maxHeartbeats 4000000 in
private theorem hit0 : Hit 1 [1164, 1298, 2272, 2577] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a1)
    (r := [1164, 1298, 2272, 2577]) (b := Ramsey17.a1) (p := [3, 13, 4, 2, 8, 12, 11, 7, 14, 1, 6, 5, 15, 10, 9, 16, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1 : Hit 1 [1410, 1553, 2160, 2188] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a1)
    (r := [1410, 1553, 2160, 2188]) (b := Ramsey17.a1) (p := [3, 11, 4, 2, 8, 14, 13, 7, 12, 1, 5, 6, 9, 16, 10, 15, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit2 : Hit 3 [396, 1248, 1553, 2322] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a3)
    (r := [396, 1248, 1553, 2322]) (b := Ramsey17.a4) (p := [5, 8, 7, 2, 12, 6, 1, 10, 9, 4, 11, 3, 16, 13, 14, 15, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3 : Hit 3 [594, 1548, 2272, 2313] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a3)
    (r := [594, 1548, 2272, 2313]) (b := Ramsey17.a4) (p := [5, 7, 8, 12, 2, 6, 10, 1, 4, 9, 3, 11, 16, 15, 13, 14, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit4 : Hit 3 [777, 1604, 2130, 2216] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a3)
    (r := [777, 1604, 2130, 2216]) (b := Ramsey17.a4) (p := [6, 8, 7, 11, 3, 5, 9, 4, 1, 10, 2, 12, 13, 16, 15, 14, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit5 : Hit 3 [785, 1136, 1164, 2434] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a3)
    (r := [785, 1136, 1164, 2434]) (b := Ramsey17.a4) (p := [6, 7, 8, 3, 11, 5, 4, 9, 10, 1, 12, 2, 13, 14, 15, 16, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit6 : Hit 4 [1696, 2316, 784, 2272] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 2316, 784, 2272]) (b := Ramsey17.a4) (p := [2, 1, 8, 9, 15, 5, 16, 12, 7, 11, 0, 13, 14, 6, 3, 10, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit7 : Hit 4 [1696, 2316, 785, 2272] := by
  refine ⟨0, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 2316, 785, 2272]) (b := Ramsey17.a0) (p := [12, 2, 6, 8, 14, 10, 9, 4, 5, 3, 0, 15, 16, 11, 13, 7, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit8 : Hit 4 [1696, 2316, 786, 2272] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 2316, 786, 2272]) (b := Ramsey17.a1) (p := [1, 14, 12, 5, 9, 4, 16, 7, 3, 6, 0, 10, 15, 13, 11, 8, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit9 : Hit 4 [1696, 2321, 1794, 2180] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 2321, 1794, 2180]) (b := Ramsey17.a4) (p := [9, 16, 15, 2, 8, 0, 1, 11, 13, 12, 5, 7, 14, 6, 10, 3, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit10 : Hit 4 [1696, 2321, 1794, 2188] := by
  refine ⟨0, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 2321, 1794, 2188]) (b := Ramsey17.a0) (p := [8, 9, 14, 12, 6, 0, 2, 3, 15, 4, 10, 5, 16, 11, 7, 13, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit11 : Hit 4 [1696, 2321, 1794, 2244] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 2321, 1794, 2244]) (b := Ramsey17.a1) (p := [5, 16, 9, 1, 12, 0, 14, 6, 10, 7, 4, 3, 15, 13, 8, 11, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit12 : Hit 4 [1696, 770, 2272, 2313] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 770, 2272, 2313]) (b := Ramsey17.a2) (p := [9, 14, 0, 6, 4, 8, 10, 5, 11, 16, 1, 7, 15, 2, 13, 12, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit13 : Hit 4 [1696, 786, 2272, 2312] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 786, 2272, 2312]) (b := Ramsey17.a4) (p := [1, 5, 2, 10, 16, 8, 13, 9, 6, 12, 0, 14, 15, 7, 11, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit14 : Hit 4 [1696, 786, 2272, 2313] := by
  refine ⟨0, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 786, 2272, 2313]) (b := Ramsey17.a0) (p := [13, 5, 1, 4, 16, 11, 14, 3, 6, 7, 0, 9, 15, 10, 8, 12, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit15 : Hit 4 [1696, 1794, 2240, 2313] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 1794, 2240, 2313]) (b := Ramsey17.a2) (p := [5, 9, 4, 10, 1, 0, 13, 15, 8, 6, 7, 12, 16, 14, 3, 11, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit16 : Hit 4 [1696, 1794, 2244, 2305] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 1794, 2244, 2305]) (b := Ramsey17.a4) (p := [10, 13, 16, 1, 2, 0, 5, 12, 14, 9, 8, 6, 15, 11, 7, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit17 : Hit 4 [1696, 1794, 2244, 2313] := by
  refine ⟨0, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 1794, 2244, 2313]) (b := Ramsey17.a0) (p := [4, 14, 16, 13, 1, 0, 5, 7, 9, 3, 11, 6, 15, 8, 10, 12, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit18 : Hit 4 [1696, 1794, 2272, 2313] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 1794, 2272, 2313]) (b := Ramsey17.a3) (p := [15, 4, 2, 16, 1, 13, 3, 11, 5, 12, 14, 6, 7, 8, 9, 10, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit19 : Hit 4 [2316, 785, 1664, 2272] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [2316, 785, 1664, 2272]) (b := Ramsey17.a2) (p := [11, 2, 12, 14, 9, 3, 8, 5, 13, 6, 0, 16, 7, 10, 4, 15, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit20 : Hit 4 [2316, 785, 1666, 2272] := by
  refine ⟨0, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [2316, 785, 1666, 2272]) (b := Ramsey17.a0) (p := [6, 10, 12, 5, 13, 2, 11, 3, 8, 4, 1, 7, 9, 14, 16, 15, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit21 : Hit 4 [2321, 672, 1794, 2188] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [2321, 672, 1794, 2188]) (b := Ramsey17.a2) (p := [13, 7, 10, 12, 11, 1, 3, 5, 15, 6, 2, 14, 8, 4, 16, 9, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit22 : Hit 4 [2321, 736, 1794, 2188] := by
  refine ⟨0, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [2321, 736, 1794, 2188]) (b := Ramsey17.a0) (p := [5, 11, 13, 6, 12, 1, 10, 4, 7, 3, 2, 8, 9, 16, 15, 14, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit23 : Hit 8 [1184, 1794, 2188, 2320] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a8)
    (r := [1184, 1794, 2188, 2320]) (b := Ramsey17.a2) (p := [2, 11, 14, 12, 7, 8, 3, 16, 15, 13, 9, 10, 0, 5, 6, 1, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit24 : Hit 8 [1184, 1794, 2188, 2321] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a8)
    (r := [1184, 1794, 2188, 2321]) (b := Ramsey17.a3) (p := [8, 5, 4, 10, 6, 13, 0, 12, 7, 9, 15, 3, 2, 11, 16, 14, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit25 : Hit 8 [1248, 1794, 2188, 2320] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a8)
    (r := [1248, 1794, 2188, 2320]) (b := Ramsey17.a3) (p := [0, 10, 8, 6, 14, 5, 9, 7, 11, 3, 4, 16, 13, 15, 12, 1, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit26 : Hit 8 [1248, 1794, 2188, 2321] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a8)
    (r := [1248, 1794, 2188, 2321]) (b := Ramsey17.a6) (p := [10, 6, 7, 9, 11, 12, 8, 15, 14, 5, 13, 16, 4, 1, 3, 2, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit27 : Hit 8 [1297, 1664, 2272, 2308] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a8)
    (r := [1297, 1664, 2272, 2308]) (b := Ramsey17.a2) (p := [11, 2, 8, 3, 13, 14, 12, 10, 9, 7, 15, 16, 5, 1, 6, 0, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit28 : Hit 8 [1297, 1664, 2272, 2316] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a8)
    (r := [1297, 1664, 2272, 2316]) (b := Ramsey17.a3) (p := [10, 0, 5, 9, 3, 8, 6, 16, 4, 14, 11, 7, 15, 1, 12, 13, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit29 : Hit 8 [1297, 1666, 2272, 2308] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a8)
    (r := [1297, 1666, 2272, 2308]) (b := Ramsey17.a3) (p := [5, 8, 13, 0, 9, 4, 10, 3, 15, 6, 7, 12, 11, 14, 16, 2, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit30 : Hit 8 [1297, 1666, 2272, 2316] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a8)
    (r := [1297, 1666, 2272, 2316]) (b := Ramsey17.a6) (p := [6, 10, 12, 8, 5, 7, 9, 16, 13, 11, 14, 15, 1, 2, 3, 4, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit31 : Hit 11 [1065, 1554, 2118, 2433] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a11)
    (r := [1065, 1554, 2118, 2433]) (b := Ramsey17.a5) (p := [13, 16, 9, 6, 12, 5, 10, 7, 8, 11, 14, 15, 1, 2, 3, 4, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit32 : Hit 11 [1094, 1553, 2089, 2434] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a11)
    (r := [1094, 1553, 2089, 2434]) (b := Ramsey17.a5) (p := [13, 16, 9, 6, 8, 5, 10, 11, 12, 7, 15, 14, 3, 4, 1, 2, 0]) (by decide +kernel)

set_option maxHeartbeats 3000000 in
theorem record_sound (i : Fin 12) (r : List Nat) (h : (i.val, r) ∈ records) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A i)
      (fun j : Fin 4 => maskSet 12 (r[j.val]?.getD 0))) := by
  simp only [records, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩
  · have he : i = (1 : Fin 12) := Fin.ext hi
    subst i
    exact hit0
  · have he : i = (1 : Fin 12) := Fin.ext hi
    subst i
    exact hit1
  · have he : i = (3 : Fin 12) := Fin.ext hi
    subst i
    exact hit2
  · have he : i = (3 : Fin 12) := Fin.ext hi
    subst i
    exact hit3
  · have he : i = (3 : Fin 12) := Fin.ext hi
    subst i
    exact hit4
  · have he : i = (3 : Fin 12) := Fin.ext hi
    subst i
    exact hit5
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit6
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit7
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit8
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit9
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit10
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit11
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit12
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit13
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit14
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit15
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit16
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit17
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit18
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit19
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit20
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit21
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit22
  · have he : i = (8 : Fin 12) := Fin.ext hi
    subst i
    exact hit23
  · have he : i = (8 : Fin 12) := Fin.ext hi
    subst i
    exact hit24
  · have he : i = (8 : Fin 12) := Fin.ext hi
    subst i
    exact hit25
  · have he : i = (8 : Fin 12) := Fin.ext hi
    subst i
    exact hit26
  · have he : i = (8 : Fin 12) := Fin.ext hi
    subst i
    exact hit27
  · have he : i = (8 : Fin 12) := Fin.ext hi
    subst i
    exact hit28
  · have he : i = (8 : Fin 12) := Fin.ext hi
    subst i
    exact hit29
  · have he : i = (8 : Fin 12) := Fin.ext hi
    subst i
    exact hit30
  · have he : i = (11 : Fin 12) := Fin.ext hi
    subst i
    exact hit31
  · have he : i = (11 : Fin 12) := Fin.ext hi
    subst i
    exact hit32


end RamseyDirect

namespace RamseyDirect12
open SimpleGraph RamseyMask RamseyRoot

def a7_0 : List Nat := [40, 16, 96, 65, 2, 5, 12]
def a7_1 : List Nat := [40, 80, 96, 65, 2, 5, 14]
def a7_2 : List Nat := [40, 112, 96, 65, 2, 7, 14]
def a7_3 : List Nat := [40, 48, 96, 65, 66, 7, 28]
def a7_4 : List Nat := [24, 48, 96, 65, 3, 6, 12]
def a7_5 : List Nat := [24, 112, 96, 65, 3, 6, 14]
def a7_6 : List Nat := [56, 112, 96, 65, 3, 7, 14]
def a7_7 : List Nat := [24, 112, 96, 97, 3, 14, 14]
def a7_8 : List Nat := [56, 112, 112, 65, 7, 7, 14]

def A7 (i : Fin 9) : SimpleGraph (Fin 7) :=
  match i.val with
  | 0 => graph 7 a7_0
  | 1 => graph 7 a7_1
  | 2 => graph 7 a7_2
  | 3 => graph 7 a7_3
  | 4 => graph 7 a7_4
  | 5 => graph 7 a7_5
  | 6 => graph 7 a7_6
  | 7 => graph 7 a7_7
  | _ => graph 7 a7_8

private def Hit (i : Fin 9) (r : List Nat) : Prop :=
  ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 i)
    (fun j : Fin 4 => maskSet 7 (r[j.val]?.getD 0)))

private def Sound (xs : List (Nat × List Nat)) : Prop :=
  ∀ (i : Fin 9) (r : List Nat), (i.val, r) ∈ xs → Hit i r

private theorem soundNil : Sound [] := by
  intro i r h
  exact (List.not_mem_nil h).elim

private theorem soundCons {i : Fin 9} {r : List Nat} {xs : List (Nat × List Nat)}
    (ok : Hit i r) (rest : Sound xs) : Sound ((i.val, r) :: xs) := by
  intro j s h
  rcases List.mem_cons.mp h with eq | mem
  · obtain ⟨hi, rfl⟩ := Prod.mk.inj eq
    have he : j = i := Fin.ext hi
    subst j
    exact ok
  · exact rest j s mem

private theorem soundAppend {xs ys : List (Nat × List Nat)}
    (hx : Sound xs) (hy : Sound ys) : Sound (xs ++ ys) := by
  intro i r h
  exact (List.mem_append.mp h).elim (hx i r) (hy i r)

private def data0 : List (Nat × List Nat) := [
  (0, [3, 20, 42, 112]),
  (0, [3, 21, 42, 112]),
  (0, [3, 28, 42, 80]),
  (0, [3, 28, 42, 81]),
  (0, [3, 28, 42, 112]),
  (0, [6, 17, 56, 98]),
  (0, [6, 21, 56, 98]),
  (0, [6, 24, 81, 98]),
  (0, [6, 28, 81, 98]),
  (0, [6, 56, 81, 98]),
  (0, [7, 17, 56, 98]),
  (0, [7, 20, 42, 112]),
  (0, [7, 21, 42, 112]),
  (0, [7, 21, 56, 98]),
  (0, [7, 24, 34, 81]),
  (0, [7, 24, 42, 81]),
  (0, [7, 24, 81, 98]),
  (0, [7, 28, 34, 80]),
  (0, [7, 28, 34, 81]),
  (0, [7, 28, 34, 112]),
  (0, [7, 28, 42, 80]),
  (0, [7, 28, 42, 81]),
  (0, [7, 28, 42, 112]),
  (0, [7, 28, 80, 98]),
  (0, [7, 28, 81, 98]),
  (0, [7, 28, 98, 112]),
  (0, [7, 34, 56, 81]),
  (0, [7, 42, 56, 81]),
  (0, [7, 56, 81, 98]),
  (0, [10, 20, 67, 112]),
  (0, [10, 21, 48, 67]),
  (0, [10, 21, 56, 67]),
  (0, [10, 21, 67, 112]),
  (0, [10, 28, 67, 112]),
  (0, [14, 17, 56, 66]),
  (0, [14, 17, 56, 67]),
  (0, [14, 17, 56, 98]),
  (0, [14, 20, 67, 112]),
  (0, [14, 21, 48, 66]),
  (0, [14, 21, 48, 67]),
  (0, [14, 21, 48, 98]),
  (0, [14, 21, 56, 66]),
  (0, [14, 21, 56, 67]),
  (0, [14, 21, 56, 98]),
  (0, [14, 21, 66, 112]),
  (0, [14, 21, 67, 112]),
  (0, [14, 21, 98, 112]),
  (0, [14, 24, 81, 98]),
  (0, [14, 28, 67, 112]),
  (0, [14, 28, 81, 98]),
  (0, [14, 56, 66, 81]),
  (0, [14, 56, 67, 81]),
  (0, [14, 56, 81, 98]),
  (0, [20, 42, 67, 112]),
  (0, [21, 42, 48, 67]),
  (0, [21, 42, 56, 67]),
  (0, [21, 42, 67, 112]),
  (0, [28, 42, 67, 80]),
  (0, [28, 42, 67, 81]),
  (0, [28, 42, 67, 112])]

set_option maxHeartbeats 4000000 in
private theorem hit0_0 : Hit 0 [3, 20, 42, 112] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [3, 20, 42, 112]) (b := RamseyDirect.a3) (p := [6, 10, 7, 3, 11, 0, 4, 8, 9, 1, 2, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_1 : Hit 0 [3, 21, 42, 112] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [3, 21, 42, 112]) (b := RamseyDirect.a4) (p := [2, 11, 7, 5, 10, 0, 8, 9, 4, 1, 6, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_2 : Hit 0 [3, 28, 42, 80] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [3, 28, 42, 80]) (b := RamseyDirect.a3) (p := [6, 10, 4, 0, 11, 3, 7, 8, 2, 1, 9, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_3 : Hit 0 [3, 28, 42, 81] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [3, 28, 42, 81]) (b := RamseyDirect.a4) (p := [2, 11, 8, 0, 10, 5, 7, 9, 6, 1, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_4 : Hit 0 [3, 28, 42, 112] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [3, 28, 42, 112]) (b := RamseyDirect.a1) (p := [3, 7, 10, 1, 9, 6, 11, 4, 5, 0, 8, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_5 : Hit 0 [6, 17, 56, 98] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [6, 17, 56, 98]) (b := RamseyDirect.a3) (p := [6, 11, 7, 3, 10, 0, 4, 9, 8, 1, 2, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_6 : Hit 0 [6, 21, 56, 98] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [6, 21, 56, 98]) (b := RamseyDirect.a4) (p := [7, 11, 2, 8, 10, 0, 5, 9, 4, 6, 1, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_7 : Hit 0 [6, 24, 81, 98] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [6, 24, 81, 98]) (b := RamseyDirect.a3) (p := [4, 10, 6, 7, 11, 3, 0, 8, 9, 2, 1, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_8 : Hit 0 [6, 28, 81, 98] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [6, 28, 81, 98]) (b := RamseyDirect.a4) (p := [8, 11, 2, 7, 10, 5, 0, 9, 4, 6, 1, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_9 : Hit 0 [6, 56, 81, 98] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [6, 56, 81, 98]) (b := RamseyDirect.a1) (p := [10, 4, 9, 11, 3, 5, 8, 7, 1, 6, 2, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_10 : Hit 0 [7, 17, 56, 98] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 17, 56, 98]) (b := RamseyDirect.a4) (p := [2, 10, 7, 5, 11, 0, 8, 4, 9, 1, 6, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_11 : Hit 0 [7, 20, 42, 112] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 20, 42, 112]) (b := RamseyDirect.a4) (p := [7, 10, 2, 8, 11, 0, 5, 4, 9, 6, 1, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_12 : Hit 0 [7, 21, 42, 112] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 21, 42, 112]) (b := RamseyDirect.a5) (p := [1, 10, 6, 5, 11, 0, 8, 3, 9, 2, 7, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_13 : Hit 0 [7, 21, 56, 98] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 21, 56, 98]) (b := RamseyDirect.a5) (p := [1, 11, 6, 5, 10, 0, 8, 9, 3, 2, 7, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_14 : Hit 0 [7, 24, 34, 81] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 24, 34, 81]) (b := RamseyDirect.a3) (p := [0, 11, 4, 6, 10, 7, 3, 2, 8, 9, 1, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_15 : Hit 0 [7, 24, 42, 81] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 24, 42, 81]) (b := RamseyDirect.a4) (p := [0, 10, 8, 2, 11, 7, 5, 6, 9, 4, 1, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_16 : Hit 0 [7, 24, 81, 98] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 24, 81, 98]) (b := RamseyDirect.a1) (p := [5, 3, 11, 9, 4, 10, 8, 1, 7, 2, 6, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_17 : Hit 0 [7, 28, 34, 80] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 28, 34, 80]) (b := RamseyDirect.a3) (p := [3, 10, 0, 4, 11, 6, 7, 1, 2, 8, 9, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_18 : Hit 0 [7, 28, 34, 81] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 28, 34, 81]) (b := RamseyDirect.a1) (p := [5, 4, 8, 10, 3, 9, 11, 2, 6, 7, 1, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_19 : Hit 0 [7, 28, 34, 112] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 28, 34, 112]) (b := RamseyDirect.a4) (p := [5, 11, 0, 8, 10, 2, 7, 1, 6, 9, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_20 : Hit 0 [7, 28, 42, 80] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 28, 42, 80]) (b := RamseyDirect.a1) (p := [10, 3, 8, 5, 4, 11, 9, 6, 2, 1, 7, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_21 : Hit 0 [7, 28, 42, 81] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 28, 42, 81]) (b := RamseyDirect.a2) (p := [6, 7, 1, 10, 9, 3, 11, 0, 5, 4, 8, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_22 : Hit 0 [7, 28, 42, 112] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 28, 42, 112]) (b := RamseyDirect.a2) (p := [3, 7, 10, 1, 9, 6, 11, 4, 5, 0, 8, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_23 : Hit 0 [7, 28, 80, 98] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 28, 80, 98]) (b := RamseyDirect.a4) (p := [8, 10, 0, 5, 11, 7, 2, 6, 1, 9, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_24 : Hit 0 [7, 28, 81, 98] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 28, 81, 98]) (b := RamseyDirect.a2) (p := [1, 7, 6, 11, 9, 3, 10, 0, 8, 5, 4, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_25 : Hit 0 [7, 28, 98, 112] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 28, 98, 112]) (b := RamseyDirect.a5) (p := [5, 10, 0, 8, 11, 1, 6, 2, 7, 3, 9, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_26 : Hit 0 [7, 34, 56, 81] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 34, 56, 81]) (b := RamseyDirect.a4) (p := [0, 11, 5, 7, 10, 2, 8, 1, 9, 4, 6, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_27 : Hit 0 [7, 42, 56, 81] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 42, 56, 81]) (b := RamseyDirect.a5) (p := [0, 11, 8, 1, 10, 6, 5, 7, 9, 3, 2, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_28 : Hit 0 [7, 56, 81, 98] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 56, 81, 98]) (b := RamseyDirect.a2) (p := [6, 9, 11, 3, 7, 10, 1, 8, 4, 0, 5, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_29 : Hit 0 [10, 20, 67, 112] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [10, 20, 67, 112]) (b := RamseyDirect.a3) (p := [4, 11, 6, 7, 10, 3, 0, 9, 8, 2, 1, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_30 : Hit 0 [10, 21, 48, 67] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [10, 21, 48, 67]) (b := RamseyDirect.a3) (p := [0, 10, 4, 6, 11, 7, 3, 8, 2, 9, 1, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_31 : Hit 0 [10, 21, 56, 67] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [10, 21, 56, 67]) (b := RamseyDirect.a4) (p := [0, 11, 8, 2, 10, 7, 5, 9, 6, 4, 1, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_32 : Hit 0 [10, 21, 67, 112] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [10, 21, 67, 112]) (b := RamseyDirect.a1) (p := [5, 4, 11, 9, 3, 10, 8, 7, 1, 2, 6, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_33 : Hit 0 [10, 28, 67, 112] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [10, 28, 67, 112]) (b := RamseyDirect.a4) (p := [5, 11, 7, 2, 10, 8, 0, 9, 4, 1, 6, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_34 : Hit 0 [14, 17, 56, 66] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 17, 56, 66]) (b := RamseyDirect.a3) (p := [6, 11, 4, 0, 10, 3, 7, 2, 8, 1, 9, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_35 : Hit 0 [14, 17, 56, 67] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 17, 56, 67]) (b := RamseyDirect.a4) (p := [2, 10, 8, 0, 11, 5, 7, 6, 9, 1, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_36 : Hit 0 [14, 17, 56, 98] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 17, 56, 98]) (b := RamseyDirect.a1) (p := [3, 9, 10, 1, 7, 6, 11, 5, 4, 0, 8, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_37 : Hit 0 [14, 20, 67, 112] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 20, 67, 112]) (b := RamseyDirect.a4) (p := [8, 10, 2, 7, 11, 5, 0, 4, 9, 6, 1, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_38 : Hit 0 [14, 21, 48, 66] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 21, 48, 66]) (b := RamseyDirect.a3) (p := [3, 11, 0, 4, 10, 6, 7, 2, 1, 8, 9, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_39 : Hit 0 [14, 21, 48, 67] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 21, 48, 67]) (b := RamseyDirect.a1) (p := [5, 3, 8, 10, 4, 9, 11, 6, 2, 7, 1, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_40 : Hit 0 [14, 21, 48, 98] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 21, 48, 98]) (b := RamseyDirect.a4) (p := [5, 10, 0, 8, 11, 2, 7, 6, 1, 9, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_41 : Hit 0 [14, 21, 56, 66] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 21, 56, 66]) (b := RamseyDirect.a1) (p := [10, 4, 8, 5, 3, 11, 9, 2, 6, 1, 7, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_42 : Hit 0 [14, 21, 56, 67] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 21, 56, 67]) (b := RamseyDirect.a2) (p := [6, 9, 1, 10, 7, 3, 11, 5, 0, 4, 8, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_43 : Hit 0 [14, 21, 56, 98] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 21, 56, 98]) (b := RamseyDirect.a2) (p := [3, 9, 10, 1, 7, 6, 11, 5, 4, 0, 8, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_44 : Hit 0 [14, 21, 66, 112] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 21, 66, 112]) (b := RamseyDirect.a4) (p := [8, 11, 0, 5, 10, 7, 2, 1, 6, 9, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_45 : Hit 0 [14, 21, 67, 112] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 21, 67, 112]) (b := RamseyDirect.a2) (p := [1, 7, 10, 3, 9, 11, 6, 4, 5, 0, 8, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_46 : Hit 0 [14, 21, 98, 112] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 21, 98, 112]) (b := RamseyDirect.a5) (p := [5, 11, 0, 8, 10, 1, 6, 7, 2, 9, 3, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_47 : Hit 0 [14, 24, 81, 98] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 24, 81, 98]) (b := RamseyDirect.a4) (p := [5, 10, 7, 2, 11, 8, 0, 4, 9, 1, 6, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_48 : Hit 0 [14, 28, 67, 112] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 28, 67, 112]) (b := RamseyDirect.a5) (p := [8, 11, 1, 6, 10, 5, 0, 9, 3, 7, 2, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_49 : Hit 0 [14, 28, 81, 98] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 28, 81, 98]) (b := RamseyDirect.a5) (p := [8, 10, 1, 6, 11, 5, 0, 3, 9, 7, 2, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_50 : Hit 0 [14, 56, 66, 81] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 56, 66, 81]) (b := RamseyDirect.a4) (p := [7, 11, 5, 0, 10, 8, 2, 1, 6, 9, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_51 : Hit 0 [14, 56, 67, 81] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 56, 67, 81]) (b := RamseyDirect.a5) (p := [1, 11, 8, 0, 10, 5, 6, 7, 2, 9, 3, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_52 : Hit 0 [14, 56, 81, 98] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 56, 81, 98]) (b := RamseyDirect.a2) (p := [3, 9, 11, 6, 7, 1, 10, 8, 0, 4, 5, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_53 : Hit 0 [20, 42, 67, 112] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [20, 42, 67, 112]) (b := RamseyDirect.a1) (p := [10, 3, 9, 11, 4, 5, 8, 7, 1, 6, 2, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_54 : Hit 0 [21, 42, 48, 67] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [21, 42, 48, 67]) (b := RamseyDirect.a4) (p := [0, 10, 5, 7, 11, 2, 8, 1, 4, 9, 6, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_55 : Hit 0 [21, 42, 56, 67] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [21, 42, 56, 67]) (b := RamseyDirect.a5) (p := [0, 10, 8, 1, 11, 6, 5, 7, 3, 9, 2, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_56 : Hit 0 [21, 42, 67, 112] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [21, 42, 67, 112]) (b := RamseyDirect.a2) (p := [6, 7, 11, 3, 9, 10, 1, 8, 4, 0, 5, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_57 : Hit 0 [28, 42, 67, 80] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [28, 42, 67, 80]) (b := RamseyDirect.a4) (p := [7, 10, 5, 0, 11, 8, 2, 1, 6, 4, 9, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_58 : Hit 0 [28, 42, 67, 81] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [28, 42, 67, 81]) (b := RamseyDirect.a5) (p := [1, 10, 8, 0, 11, 5, 6, 7, 2, 3, 9, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_59 : Hit 0 [28, 42, 67, 112] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [28, 42, 67, 112]) (b := RamseyDirect.a2) (p := [3, 7, 11, 6, 9, 1, 10, 8, 0, 4, 5, 2]) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem sound0 : Sound data0 :=
  soundCons hit0_0 (
  soundCons hit0_1 (
  soundCons hit0_2 (
  soundCons hit0_3 (
  soundCons hit0_4 (
  soundCons hit0_5 (
  soundCons hit0_6 (
  soundCons hit0_7 (
  soundCons hit0_8 (
  soundCons hit0_9 (
  soundCons hit0_10 (
  soundCons hit0_11 (
  soundCons hit0_12 (
  soundCons hit0_13 (
  soundCons hit0_14 (
  soundCons hit0_15 (
  soundCons hit0_16 (
  soundCons hit0_17 (
  soundCons hit0_18 (
  soundCons hit0_19 (
  soundCons hit0_20 (
  soundCons hit0_21 (
  soundCons hit0_22 (
  soundCons hit0_23 (
  soundCons hit0_24 (
  soundCons hit0_25 (
  soundCons hit0_26 (
  soundCons hit0_27 (
  soundCons hit0_28 (
  soundCons hit0_29 (
  soundCons hit0_30 (
  soundCons hit0_31 (
  soundCons hit0_32 (
  soundCons hit0_33 (
  soundCons hit0_34 (
  soundCons hit0_35 (
  soundCons hit0_36 (
  soundCons hit0_37 (
  soundCons hit0_38 (
  soundCons hit0_39 (
  soundCons hit0_40 (
  soundCons hit0_41 (
  soundCons hit0_42 (
  soundCons hit0_43 (
  soundCons hit0_44 (
  soundCons hit0_45 (
  soundCons hit0_46 (
  soundCons hit0_47 (
  soundCons hit0_48 (
  soundCons hit0_49 (
  soundCons hit0_50 (
  soundCons hit0_51 (
  soundCons hit0_52 (
  soundCons hit0_53 (
  soundCons hit0_54 (
  soundCons hit0_55 (
  soundCons hit0_56 (
  soundCons hit0_57 (
  soundCons hit0_58 (
  soundCons hit0_59 (
  soundNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private def data1 : List (Nat × List Nat) := [
  (1, [3, 20, 42, 112]),
  (1, [3, 21, 42, 112]),
  (1, [3, 28, 42, 80]),
  (1, [3, 28, 42, 81]),
  (1, [3, 28, 42, 112]),
  (1, [3, 28, 56, 81]),
  (1, [3, 28, 40, 81]),
  (1, [7, 20, 42, 112]),
  (1, [7, 21, 42, 112]),
  (1, [7, 24, 34, 81]),
  (1, [7, 24, 42, 81]),
  (1, [7, 28, 34, 80]),
  (1, [7, 28, 34, 81]),
  (1, [7, 28, 34, 112]),
  (1, [7, 28, 42, 80]),
  (1, [7, 28, 42, 81]),
  (1, [7, 28, 42, 112]),
  (1, [7, 28, 56, 81]),
  (1, [7, 28, 40, 81]),
  (1, [7, 34, 56, 81]),
  (1, [7, 42, 56, 81]),
  (1, [21, 28, 34, 112]),
  (1, [21, 28, 42, 112]),
  (1, [28, 34, 5, 112]),
  (1, [28, 42, 5, 112])]

set_option maxHeartbeats 4000000 in
private theorem hit1_0 : Hit 1 [3, 20, 42, 112] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [3, 20, 42, 112]) (b := RamseyDirect.a4) (p := [8, 2, 10, 7, 9, 6, 4, 5, 11, 0, 3, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_1 : Hit 1 [3, 21, 42, 112] := by
  refine ⟨0, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [3, 21, 42, 112]) (b := RamseyDirect.a0) (p := [0, 9, 5, 10, 11, 2, 8, 6, 1, 7, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_2 : Hit 1 [3, 28, 42, 80] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [3, 28, 42, 80]) (b := RamseyDirect.a1) (p := [4, 1, 9, 2, 11, 7, 5, 3, 8, 0, 10, 6]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_3 : Hit 1 [3, 28, 42, 81] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [3, 28, 42, 81]) (b := RamseyDirect.a2) (p := [4, 1, 9, 2, 11, 7, 5, 3, 8, 0, 10, 6]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_4 : Hit 1 [3, 28, 42, 112] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [3, 28, 42, 112]) (b := RamseyDirect.a2) (p := [7, 8, 3, 0, 11, 4, 6, 9, 1, 2, 10, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_5 : Hit 1 [3, 28, 56, 81] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [3, 28, 56, 81]) (b := RamseyDirect.a5) (p := [2, 8, 11, 4, 6, 10, 7, 5, 9, 3, 0, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_6 : Hit 1 [3, 28, 40, 81] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [3, 28, 40, 81]) (b := RamseyDirect.a4) (p := [1, 8, 10, 3, 7, 11, 6, 5, 4, 9, 0, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_7 : Hit 1 [7, 20, 42, 112] := by
  refine ⟨8, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 20, 42, 112]) (b := RamseyDirect.a8) (p := [7, 9, 2, 8, 11, 0, 5, 4, 10, 6, 1, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_8 : Hit 1 [7, 21, 42, 112] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 21, 42, 112]) (b := RamseyDirect.a6) (p := [6, 10, 1, 8, 11, 0, 5, 3, 9, 7, 2, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_9 : Hit 1 [7, 24, 34, 81] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 24, 34, 81]) (b := RamseyDirect.a4) (p := [1, 4, 9, 5, 7, 11, 2, 3, 8, 10, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_10 : Hit 1 [7, 24, 42, 81] := by
  refine ⟨8, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 24, 42, 81]) (b := RamseyDirect.a8) (p := [0, 9, 8, 2, 11, 7, 5, 6, 10, 4, 1, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_11 : Hit 1 [7, 28, 34, 80] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 28, 34, 80]) (b := RamseyDirect.a1) (p := [4, 5, 0, 3, 10, 7, 1, 2, 6, 9, 11, 8]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_12 : Hit 1 [7, 28, 34, 81] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 28, 34, 81]) (b := RamseyDirect.a2) (p := [4, 8, 0, 3, 11, 7, 6, 2, 1, 9, 10, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_13 : Hit 1 [7, 28, 34, 112] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 28, 34, 112]) (b := RamseyDirect.a2) (p := [7, 1, 2, 9, 11, 4, 5, 0, 8, 3, 10, 6]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_14 : Hit 1 [7, 28, 42, 80] := by
  refine ⟨11, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 28, 42, 80]) (b := RamseyDirect.a11) (p := [0, 7, 3, 2, 10, 1, 4, 6, 8, 5, 11, 9]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_15 : Hit 1 [7, 28, 42, 81] := by
  refine ⟨9, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 28, 42, 81]) (b := RamseyDirect.a9) (p := [0, 9, 8, 2, 11, 7, 5, 6, 10, 4, 1, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_16 : Hit 1 [7, 28, 42, 112] := by
  refine ⟨9, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 28, 42, 112]) (b := RamseyDirect.a9) (p := [7, 9, 2, 8, 11, 0, 5, 4, 10, 6, 1, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_17 : Hit 1 [7, 28, 56, 81] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 28, 56, 81]) (b := RamseyDirect.a6) (p := [2, 8, 10, 4, 6, 11, 7, 5, 3, 9, 0, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_18 : Hit 1 [7, 28, 40, 81] := by
  refine ⟨8, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 28, 40, 81]) (b := RamseyDirect.a8) (p := [0, 10, 4, 6, 11, 7, 3, 2, 9, 8, 1, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_19 : Hit 1 [7, 34, 56, 81] := by
  refine ⟨0, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 34, 56, 81]) (b := RamseyDirect.a0) (p := [2, 9, 10, 5, 11, 0, 8, 7, 6, 1, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_20 : Hit 1 [7, 42, 56, 81] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 42, 56, 81]) (b := RamseyDirect.a6) (p := [0, 10, 8, 1, 11, 6, 5, 7, 3, 9, 2, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_21 : Hit 1 [21, 28, 34, 112] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [21, 28, 34, 112]) (b := RamseyDirect.a5) (p := [8, 10, 0, 5, 3, 7, 2, 6, 1, 11, 4, 9]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_22 : Hit 1 [21, 28, 42, 112] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [21, 28, 42, 112]) (b := RamseyDirect.a6) (p := [8, 11, 0, 5, 9, 7, 2, 6, 1, 10, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_23 : Hit 1 [28, 34, 5, 112] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [28, 34, 5, 112]) (b := RamseyDirect.a4) (p := [8, 11, 0, 5, 9, 6, 1, 2, 10, 7, 3, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_24 : Hit 1 [28, 42, 5, 112] := by
  refine ⟨8, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [28, 42, 5, 112]) (b := RamseyDirect.a8) (p := [7, 10, 6, 4, 11, 0, 3, 9, 2, 8, 1, 5]) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem sound1 : Sound data1 :=
  soundCons hit1_0 (
  soundCons hit1_1 (
  soundCons hit1_2 (
  soundCons hit1_3 (
  soundCons hit1_4 (
  soundCons hit1_5 (
  soundCons hit1_6 (
  soundCons hit1_7 (
  soundCons hit1_8 (
  soundCons hit1_9 (
  soundCons hit1_10 (
  soundCons hit1_11 (
  soundCons hit1_12 (
  soundCons hit1_13 (
  soundCons hit1_14 (
  soundCons hit1_15 (
  soundCons hit1_16 (
  soundCons hit1_17 (
  soundCons hit1_18 (
  soundCons hit1_19 (
  soundCons hit1_20 (
  soundCons hit1_21 (
  soundCons hit1_22 (
  soundCons hit1_23 (
  soundCons hit1_24 (
  soundNil)))))))))))))))))))))))))

private def data2 : List (Nat × List Nat) := [
  (2, [3, 28, 56, 81]),
  (2, [3, 28, 81, 40]),
  (2, [7, 28, 56, 81]),
  (2, [7, 28, 81, 40]),
  (2, [10, 21, 56, 81]),
  (2, [10, 21, 56, 65]),
  (2, [14, 21, 56, 81]),
  (2, [14, 21, 56, 65])]

set_option maxHeartbeats 4000000 in
private theorem hit2_0 : Hit 2 [3, 28, 56, 81] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_2)
    (r := [3, 28, 56, 81]) (b := RamseyDirect.a6) (p := [2, 10, 8, 0, 3, 5, 7, 11, 6, 1, 4, 9]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit2_1 : Hit 2 [3, 28, 81, 40] := by
  refine ⟨0, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_2)
    (r := [3, 28, 81, 40]) (b := RamseyDirect.a0) (p := [2, 1, 6, 7, 11, 0, 3, 5, 9, 4, 10, 8]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit2_2 : Hit 2 [7, 28, 56, 81] := by
  refine ⟨7, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_2)
    (r := [7, 28, 56, 81]) (b := RamseyDirect.a7) (p := [0, 3, 9, 2, 10, 1, 4, 6, 11, 5, 7, 8]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit2_3 : Hit 2 [7, 28, 81, 40] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_2)
    (r := [7, 28, 81, 40]) (b := RamseyDirect.a6) (p := [0, 9, 3, 7, 11, 6, 4, 1, 10, 2, 8, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit2_4 : Hit 2 [10, 21, 56, 81] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_2)
    (r := [10, 21, 56, 81]) (b := RamseyDirect.a6) (p := [0, 10, 8, 2, 3, 7, 5, 11, 6, 4, 1, 9]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit2_5 : Hit 2 [10, 21, 56, 65] := by
  refine ⟨0, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_2)
    (r := [10, 21, 56, 65]) (b := RamseyDirect.a0) (p := [2, 9, 10, 4, 6, 7, 8, 11, 0, 3, 5, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit2_6 : Hit 2 [14, 21, 56, 81] := by
  refine ⟨7, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_2)
    (r := [14, 21, 56, 81]) (b := RamseyDirect.a7) (p := [0, 10, 8, 2, 3, 7, 5, 11, 6, 4, 1, 9]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit2_7 : Hit 2 [14, 21, 56, 65] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_2)
    (r := [14, 21, 56, 65]) (b := RamseyDirect.a6) (p := [2, 6, 1, 4, 8, 0, 9, 3, 5, 7, 11, 10]) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem sound2 : Sound data2 :=
  soundCons hit2_0 (
  soundCons hit2_1 (
  soundCons hit2_2 (
  soundCons hit2_3 (
  soundCons hit2_4 (
  soundCons hit2_5 (
  soundCons hit2_6 (
  soundCons hit2_7 (
  soundNil))))))))

private def data3 : List (Nat × List Nat) := [
  (3, [10, 21, 48, 67]),
  (3, [10, 21, 56, 65]),
  (3, [10, 21, 56, 67]),
  (3, [14, 17, 40, 67]),
  (3, [14, 17, 56, 66]),
  (3, [14, 17, 56, 67]),
  (3, [14, 21, 40, 65]),
  (3, [14, 21, 40, 67]),
  (3, [14, 21, 48, 66]),
  (3, [14, 21, 48, 67]),
  (3, [14, 21, 56, 65]),
  (3, [14, 21, 56, 66]),
  (3, [14, 21, 56, 67])]

set_option maxHeartbeats 4000000 in
private theorem hit3_0 : Hit 3 [10, 21, 48, 67] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [10, 21, 48, 67]) (b := RamseyDirect.a2) (p := [0, 5, 3, 7, 10, 1, 4, 9, 6, 11, 2, 8]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_1 : Hit 3 [10, 21, 56, 65] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [10, 21, 56, 65]) (b := RamseyDirect.a2) (p := [6, 9, 11, 0, 5, 8, 1, 7, 10, 2, 3, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_2 : Hit 3 [10, 21, 56, 67] := by
  refine ⟨9, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [10, 21, 56, 67]) (b := RamseyDirect.a9) (p := [2, 9, 7, 10, 6, 4, 8, 11, 0, 3, 5, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_3 : Hit 3 [14, 17, 40, 67] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [14, 17, 40, 67]) (b := RamseyDirect.a2) (p := [0, 5, 11, 6, 9, 1, 8, 10, 7, 3, 2, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_4 : Hit 3 [14, 17, 56, 66] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [14, 17, 56, 66]) (b := RamseyDirect.a2) (p := [7, 10, 3, 0, 5, 4, 1, 6, 9, 2, 11, 8]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_5 : Hit 3 [14, 17, 56, 67] := by
  refine ⟨9, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [14, 17, 56, 67]) (b := RamseyDirect.a9) (p := [9, 2, 7, 6, 10, 4, 8, 0, 11, 3, 5, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_6 : Hit 3 [14, 21, 40, 65] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [14, 21, 40, 65]) (b := RamseyDirect.a2) (p := [6, 9, 2, 10, 7, 8, 4, 5, 0, 11, 3, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_7 : Hit 3 [14, 21, 40, 67] := by
  refine ⟨9, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [14, 21, 40, 67]) (b := RamseyDirect.a9) (p := [2, 9, 3, 0, 11, 4, 1, 6, 10, 7, 5, 8]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_8 : Hit 3 [14, 21, 48, 66] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [14, 21, 48, 66]) (b := RamseyDirect.a2) (p := [7, 10, 2, 9, 6, 4, 8, 5, 0, 3, 11, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_9 : Hit 3 [14, 21, 48, 67] := by
  refine ⟨9, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [14, 21, 48, 67]) (b := RamseyDirect.a9) (p := [4, 5, 6, 7, 1, 9, 0, 8, 3, 11, 2, 10]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_10 : Hit 3 [14, 21, 56, 65] := by
  refine ⟨9, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [14, 21, 56, 65]) (b := RamseyDirect.a9) (p := [0, 11, 3, 2, 9, 1, 4, 10, 6, 5, 7, 8]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_11 : Hit 3 [14, 21, 56, 66] := by
  refine ⟨9, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [14, 21, 56, 66]) (b := RamseyDirect.a9) (p := [7, 1, 2, 8, 3, 0, 10, 5, 4, 6, 11, 9]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_12 : Hit 3 [14, 21, 56, 67] := by
  refine ⟨10, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [14, 21, 56, 67]) (b := RamseyDirect.a10) (p := [0, 11, 3, 2, 9, 1, 4, 10, 6, 5, 7, 8]) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem sound3 : Sound data3 :=
  soundCons hit3_0 (
  soundCons hit3_1 (
  soundCons hit3_2 (
  soundCons hit3_3 (
  soundCons hit3_4 (
  soundCons hit3_5 (
  soundCons hit3_6 (
  soundCons hit3_7 (
  soundCons hit3_8 (
  soundCons hit3_9 (
  soundCons hit3_10 (
  soundCons hit3_11 (
  soundCons hit3_12 (
  soundNil)))))))))))))

private def data5 : List (Nat × List Nat) := [
  (5, [7, 20, 40, 97]),
  (5, [7, 20, 56, 97]),
  (5, [7, 28, 40, 97]),
  (5, [7, 28, 56, 97])]

set_option maxHeartbeats 4000000 in
private theorem hit5_0 : Hit 5 [7, 20, 40, 97] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_5)
    (r := [7, 20, 40, 97]) (b := RamseyDirect.a5) (p := [2, 3, 9, 5, 10, 6, 1, 4, 11, 8, 0, 7]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit5_1 : Hit 5 [7, 20, 56, 97] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_5)
    (r := [7, 20, 56, 97]) (b := RamseyDirect.a6) (p := [2, 1, 6, 11, 5, 3, 9, 0, 8, 10, 4, 7]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit5_2 : Hit 5 [7, 28, 40, 97] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_5)
    (r := [7, 28, 40, 97]) (b := RamseyDirect.a6) (p := [2, 9, 3, 5, 11, 6, 1, 4, 10, 8, 0, 7]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit5_3 : Hit 5 [7, 28, 56, 97] := by
  refine ⟨7, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_5)
    (r := [7, 28, 56, 97]) (b := RamseyDirect.a7) (p := [0, 8, 10, 1, 6, 11, 5, 7, 3, 9, 2, 4]) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem sound5 : Sound data5 :=
  soundCons hit5_0 (
  soundCons hit5_1 (
  soundCons hit5_2 (
  soundCons hit5_3 (
  soundNil))))

def records : List (Nat × List Nat) := data0 ++ (data1 ++ (data2 ++ (data3 ++ (data5 ++ ([])))))

theorem record_sound (i : Fin 9) (r : List Nat) (h : (i.val, r) ∈ records) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 i)
      (fun j : Fin 4 => maskSet 7 (r[j.val]?.getD 0))) :=
  (soundAppend sound0 (soundAppend sound1 (soundAppend sound2 (soundAppend sound3 (soundAppend sound5 (soundNil)))))) i r h


end RamseyDirect12

namespace RamseyMask

open SimpleGraph Finset

def setOfMask (n mask : Nat) : Finset (Fin n) :=
  univ.filter fun i => mask.testBit i.val

-- Bit t of a column records membership in row t.
def column (i : Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => Nat.bit (r.testBit i) (column i rs)

theorem column_bit (i : Nat) (rows : List Nat) (t : Nat) (ht : t < rows.length) :
    (column i rows).testBit t = rows[t].testBit i := by
  induction rows generalizing t with
  | nil => simp at ht
  | cons r rs ih =>
    cases t with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ t =>
      rw [column, Nat.testBit_bit_succ]
      exact ih t (Nat.lt_of_succ_lt_succ ht)

-- Process vertices k-1 down to 0. The two masks record forbidden vertices
-- and the rows still containing every selected vertex, respectively.
def coverDFS (adj columns : List Nat) : Nat → Nat → Nat → Bool
  | 0, _, possible => possible != 0
  | k + 1, blocked, possible =>
    coverDFS adj columns k blocked possible &&
      (blocked.testBit k || coverDFS adj columns k (blocked ||| adj[k]?.getD 0)
        (possible &&& columns[k]?.getD 0))

def checkCover (n : Nat) (adj rows columns : List Nat) : Bool :=
  (List.range n).all (fun i => columns[i]?.getD 0 == column i rows) &&
    coverDFS adj columns n 0 (2 ^ rows.length - 1)

private theorem dfs_sound {n : Nat} (G : SimpleGraph (Fin n)) (adj columns : List Nat)
    (hAdj : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (S : Finset (Fin n)) (hS : Gᶜ.IsClique S)
    (k blocked possible : Nat) (hk : k ≤ n)
    (free : ∀ i ∈ S, i.val < k → blocked.testBit i.val = false)
    (ok : coverDFS adj columns k blocked possible = true) :
    ∃ t, possible.testBit t = true ∧
      ∀ i ∈ S, i.val < k → (columns[i.val]?.getD 0).testBit t = true := by
  induction k generalizing blocked possible with
  | zero =>
    have h : possible ≠ 0 := by simpa [coverDFS] using ok
    have hex : ∃ t, possible.testBit t = true := by
      by_contra hnone
      apply h
      apply Nat.eq_of_testBit_eq
      intro t
      cases he : possible.testBit t with
      | false => exact (Nat.zero_testBit t).symm
      | true => exact (hnone ⟨t, he⟩).elim
    obtain ⟨t, ht⟩ := hex
    exact ⟨t, ht, fun i _ hi => (Nat.not_lt_zero i.val hi).elim⟩
  | succ k ih =>
    rw [coverDFS, Bool.and_eq_true] at ok
    let v : Fin n := ⟨k, hk⟩
    have lower : k ≤ n := Nat.le_of_succ_le hk
    by_cases hv : v ∈ S
    · have hz : blocked.testBit k = false := free v hv (Nat.lt_succ_self _)
      have take := ok.2
      rw [hz, Bool.false_or] at take
      have next : ∀ i ∈ S, i.val < k → (blocked ||| adj[k]?.getD 0).testBit i.val = false := by
        intro i hi hik
        have hne : v ≠ i := fun h => (Nat.ne_of_lt hik) (congrArg Fin.val h.symm)
        have hn : ¬ (adj[k]?.getD 0).testBit i.val = true :=
          fun h => (hS hv hi hne).2 ((hAdj v i).mpr h)
        rw [Nat.testBit_or, free i hi (Nat.lt_succ_of_lt hik), Bool.false_or]
        exact Bool.eq_false_iff.mpr hn
      obtain ⟨t, ht, hrest⟩ := ih _ _ lower next take
      rw [Nat.testBit_and, Bool.and_eq_true] at ht
      refine ⟨t, ht.1, ?_⟩
      intro i hi hik
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hik) with h | h
      · exact hrest i hi h
      · rw [h]
        exact ht.2
    · have rest : ∀ i ∈ S, i.val < k → blocked.testBit i.val = false :=
        fun i hi hik => free i hi (Nat.lt_succ_of_lt hik)
      obtain ⟨t, ht, hrest⟩ := ih _ _ lower rest ok.1
      refine ⟨t, ht, ?_⟩
      intro i hi hik
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hik) with h | h
      · exact hrest i hi h
      · have he : i = v := Fin.ext h
        exact (hv (he ▸ hi)).elim

theorem cover_of_check {n : Nat} (G : SimpleGraph (Fin n)) (adj rows columns : List Nat)
    (hAdj : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (ok : checkCover n adj rows columns = true) :
    ∀ S : Finset (Fin n), Gᶜ.IsClique S → ∃ r ∈ rows, S ⊆ setOfMask n r := by
  intro S hS
  rw [checkCover, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨t, ht, hcol⟩ := dfs_sound G adj columns hAdj S hS n 0 _ le_rfl
    (fun i _ _ => Nat.zero_testBit i.val) ok.2
  have hlt : t < rows.length := by simpa using ht
  refine ⟨rows[t], List.getElem_mem hlt, ?_⟩
  intro i hi
  have hc : columns[i.val]?.getD 0 = column i.val rows :=
    eq_of_beq (ok.1 i.val (List.mem_range.mpr i.isLt))
  have h := hcol i hi i.isLt
  rw [hc, column_bit _ _ _ hlt] at h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

-- Remove the highest bit six times. Zero remains zero, so rows may be shorter.
def smallOK : Nat → Nat → Bool
  | 0, mask => mask == 0
  | k + 1, mask => smallOK k (mask % (1 <<< mask.log2))

theorem small_of_check (n k mask : Nat) (ok : smallOK k mask = true) :
    (setOfMask n mask).card ≤ k := by
  induction k generalizing mask with
  | zero =>
    have hz : mask = 0 := eq_of_beq ok
    simp [hz, setOfMask]
  | succ k ih =>
    let rest := mask % (1 <<< mask.log2)
    have top (x : Fin n) (hx : x ∈ setOfMask n mask \ setOfMask n rest) :
        x.val = mask.log2 := by
      obtain ⟨hmem, hout⟩ := Finset.mem_sdiff.mp hx
      have hit := (Finset.mem_filter.mp hmem).2
      have hne : mask ≠ 0 := by
        intro hz
        simp [hz] at hit
      apply le_antisymm ((Nat.le_log2 hne).mpr (Nat.ge_two_pow_of_testBit hit))
      by_contra! lt
      apply hout
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [rest, Nat.one_shiftLeft, Nat.testBit_mod_two_pow, hit, lt,
        decide_true, Bool.and_self]
    have hone : (setOfMask n mask \ setOfMask n rest).card ≤ 1 :=
      Finset.card_le_one.mpr fun x hx y hy => Fin.ext ((top x hx).trans (top y hy).symm)
    exact Finset.card_le_card_sdiff_add_card.trans
      ((Nat.add_le_add hone (ih rest ok)).trans_eq (Nat.add_comm 1 k))

def coverOK (n : Nat) (adj rows columns : List Nat) : Bool :=
  checkCover n adj rows columns && rows.all (smallOK 6)

theorem coverIndex {n : Nat} (G : SimpleGraph (Fin n)) (adj rows columns : List Nat)
    (hAdj : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (ok : coverOK n adj rows columns = true) :
    ∀ S : Finset (Fin n), Gᶜ.IsClique S →
      ∃ a : Fin rows.length, S ⊆ setOfMask n (rows.get a) := by
  intro S hS
  rw [coverOK, Bool.and_eq_true] at ok
  obtain ⟨r, hr, hsub⟩ := cover_of_check G adj rows columns hAdj ok.1 S hS
  obtain ⟨a, rfl⟩ := List.mem_iff_get.mp hr
  exact ⟨a, hsub⟩

theorem noSeven {n : Nat} (G : SimpleGraph (Fin n)) (adj rows columns : List Nat)
    (hAdj : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (ok : coverOK n adj rows columns = true) : Gᶜ.CliqueFree 7 := by
  intro S hS
  rw [coverOK, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨r, hr, hsub⟩ := cover_of_check G adj rows columns hAdj ok.1 S hS.isClique
  have hle := (Finset.card_le_card hsub).trans (small_of_check n 6 r (ok.2 r hr))
  rw [hS.card_eq] at hle
  exact (by decide : ¬ (7 : ℕ) ≤ 6) hle

end RamseyMask

namespace RamseyDirect12
open RamseyMask SimpleGraph Finset

def finish (a out : List Nat) : Nat → Nat → Nat → Bool
  | 0, p, _ => out.contains p
  | k+1, p, b =>
    finish a out k p b &&
      (b.testBit k || p.testBit k ||
        finish a out k (p ||| (1 <<< k)) (b ||| a[k]?.getD 0))

variable {a out : List Nat} {S : Finset (Fin 7)} {p b : Nat}

private theorem add_bit {x : Fin 7} (hx : x ∈ S) (sub : maskSet 7 p ⊆ S) :
    maskSet 7 (p ||| (1 <<< x.val)) ⊆ S := by
  intro y hy
  simp only [mem_maskSet, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at hy
  rcases hy with h | h
  · exact sub (mem_maskSet.mpr h)
  · exact (Fin.ext h : x = y) ▸ hx

private theorem more_blocked (g : graphOK 7 a = true) (ind : (graph 7 a)ᶜ.IsClique S)
    (free : ∀ y ∈ S, b.testBit y.val = false) {x : Fin 7} (hx : x ∈ S) :
    ∀ y ∈ S, (b ||| a[x.val]?.getD 0).testBit y.val = false := by
  intro y hy
  have ne : ¬ (graph 7 a).Adj x y := by
    by_cases e : x = y
    · exact e ▸ (graph 7 a).loopless.irrefl x
    · exact (ind hx hy e).2
  have no := Bool.eq_false_iff.mpr (mt (adj_iff g x y).mpr ne)
  simp [Nat.testBit_or, free y hy, no]

private theorem finish_sound (g : graphOK 7 a = true) (ind : (graph 7 a)ᶜ.IsClique S)
    (k : Nat) (le : k ≤ 7) (sub : maskSet 7 p ⊆ S)
    (free : ∀ y ∈ S, b.testBit y.val = false)
    (done : ∀ y ∈ S, k ≤ y.val → y ∈ maskSet 7 p)
    (ok : finish a out k p b = true) :
    ∃ m ∈ out, S = maskSet 7 m := by
  induction k generalizing p b with
  | zero =>
    have eq := Finset.Subset.antisymm (fun y hy => done y hy (Nat.zero_le _)) sub
    rw [finish] at ok
    exact ⟨p, by simpa using ok, eq⟩
  | succ k ih =>
    rw [finish, Bool.and_eq_true] at ok
    let x : Fin 7 := ⟨k, le⟩
    by_cases hm : x ∈ S ∧ x ∉ maskSet 7 p
    · have fr : b.testBit k = false := free x hm.1
      have zero : p.testBit k = false := Bool.eq_false_iff.mpr (fun h => hm.2 (mem_maskSet.mpr h))
      have inc := ok.2
      simp only [fr, zero, Bool.false_or] at inc
      apply ih (by omega) (add_bit hm.1 sub) (more_blocked g ind free hm.1) _ inc
      intro y hy h
      rcases h.eq_or_lt with e | lt
      · have eq : x = y := Fin.ext e
        subst y
        simp [mem_maskSet]
      · have hit := mem_maskSet.mp (done y hy lt)
        simp [mem_maskSet, hit]
    · apply ih (by omega) sub free _ ok.1
      intro y hy h
      rcases h.eq_or_lt with e | lt
      · have eq : x = y := Fin.ext e
        subst y
        exact of_not_not fun ne => hm ⟨hy, ne⟩
      · exact done y hy lt


theorem complete_rows (g : graphOK 7 a = true) (ok : finish a out 7 0 0 = true)
    (S : Finset (Fin 7)) (ind : (graph 7 a)ᶜ.IsClique S) :
    ∃ i : Fin out.length, maskSet 7 (out.get i) = S := by
  obtain ⟨m, hm, eq⟩ := finish_sound g ind 7 le_rfl
    (by simp [maskSet]) (fun y _ => Nat.zero_testBit y.val)
    (fun y _ hy => (Nat.not_le_of_lt y.isLt hy).elim) ok
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  exact ⟨i, by rw [hi, eq]⟩

end RamseyDirect12

namespace RamseyRoot

variable {n d k : ℕ}

-- Reorder neighbourhood indices only. The root and all old vertices stay fixed.
def permuteIso (A : SimpleGraph (Fin n)) (R : Fin d → Finset (Fin n))
    (π : Equiv.Perm (Fin d)) : build A (R ∘ π) ≃g build A R := by
  refine ⟨Equiv.optionCongr (Equiv.sumCongr (Equiv.refl (Fin n)) π), ?_⟩
  rintro (_ | (x | i)) (_ | (y | j)) <;> exact Iff.rfl

theorem admissible_permute {A : SimpleGraph (Fin n)} {R : Fin d → Finset (Fin n)}
    (h : admissible A R k) (π : Equiv.Perm (Fin d)) : admissible A (R ∘ π) k := by
  refine ⟨fun i => h.1 (π i), ?_⟩
  intro S T hS misses
  rw [← Finset.card_map (s := T) π.toEmbedding]
  apply h.2 S _ hS
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  exact misses j hj

-- Tied codes need no tie-breaking assumption, including literally repeated rows.
theorem sorted_build (A : SimpleGraph (Fin n)) (R : Fin d → Finset (Fin n))
    (code : Finset (Fin n) → ℕ) :
    ∃ π : Equiv.Perm (Fin d), Monotone (fun i => code (R (π i))) ∧
      Nonempty (build A (R ∘ π) ≃g build A R) :=
  ⟨Tuple.sort (code ∘ R), Tuple.monotone_sort (code ∘ R), ⟨permuteIso A R _⟩⟩

end RamseyRoot

namespace RamseyDirect12

open SimpleGraph Finset RamseyMask RamseyRoot

variable {n d : ℕ} {A : SimpleGraph (Fin n)} {R : Fin d → Finset (Fin n)}

theorem no_pair_miss (ok : admissible A R 4) {i j : Fin d} (hij : i ≠ j)
    {S : Finset (Fin n)} (hS : Aᶜ.IsNClique 3 S) :
    ¬ (Disjoint S (R i) ∧ Disjoint S (R j)) := by
  rintro ⟨hi, hj⟩
  have bound := ok.2 S {i, j} hS.isClique (by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption)
  have count : ({i, j} : Finset (Fin d)).card = 2 := by simp [hij]
  rw [hS.card_eq, count] at bound
  omega

theorem no_triple_miss (ok : admissible A R 4) {i j k : Fin d}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {S : Finset (Fin n)} (hS : Aᶜ.IsNClique 2 S) :
    ¬ (Disjoint S (R i) ∧ Disjoint S (R j) ∧ Disjoint S (R k)) := by
  rintro ⟨hi, hj, hk⟩
  have bound := ok.2 S {i, j, k} hS.isClique (by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption)
  have count : ({i, j, k} : Finset (Fin d)).card = 3 := by simp [hij, hik, hjk]
  rw [hS.card_eq, count] at bound
  omega

theorem no_quad_miss (A : SimpleGraph (Fin 7)) (R : Fin 4 → Finset (Fin 7))
    (ok : admissible A R 4) {S : Finset (Fin 7)} (hS : Aᶜ.IsNClique 1 S)
    (h : ∀ j, Disjoint S (R j)) : False := by
  have bound := ok.2 S univ hS.isClique (fun i _ => h i)
  rw [hS.card_eq, card_univ, Fintype.card_fin] at bound
  omega

-- F and H may be partial lists. The row catalogue needs exact matches, so that
-- sorting chosen row indices only permutes the new vertices of the extension.
theorem reduce_four {m : ℕ} {J V : Type} (A : SimpleGraph (Fin 7))
    (B : J → SimpleGraph V) (C : Fin m → Finset (Fin 7))
    (cover : ∀ S : Finset (Fin 7), Aᶜ.IsClique S → ∃ u, C u = S)
    (F H : List Nat)
    (five : ∀ z ∈ F, Aᶜ.IsNClique 3 (maskSet 7 z))
    (four : ∀ z ∈ H, Aᶜ.IsNClique 2 (maskSet 7 z))
    (p : Fin m → Fin m → Prop) (q : Fin m → Fin m → Fin m → Prop)
    (pair : ∀ u v, (∀ z ∈ F, ¬ (Disjoint (maskSet 7 z) (C u) ∧
      Disjoint (maskSet 7 z) (C v))) → p u v)
    (triple : ∀ u v w, (∀ z ∈ H, ¬ (Disjoint (maskSet 7 z) (C u) ∧
      Disjoint (maskSet 7 z) (C v) ∧ Disjoint (maskSet 7 z) (C w))) → q u v w)
    (finish : ∀ f : Fin 4 → Fin m, Monotone f →
      p (f 0) (f 1) → p (f 0) (f 2) → p (f 0) (f 3) →
      p (f 1) (f 2) → p (f 1) (f 3) → p (f 2) (f 3) →
      q (f 0) (f 1) (f 2) → admissible A (C ∘ f) 4 → ∃ t, Nonempty (B t ≃g build A (C ∘ f)))
    (R : Fin 4 → Finset (Fin 7)) (ok : admissible A R 4) :
    ∃ t, Nonempty (B t ≃g build A R) := by
  choose g hg using fun i => cover (R i) (ok.1 i)
  let π := Tuple.sort g
  let f := g ∘ π
  have sorted : Monotone f := Tuple.monotone_sort g
  have rows : C ∘ f = R ∘ π := funext fun i => hg (π i)
  have perm : admissible A (C ∘ f) 4 := by
    rw [rows]
    exact admissible_permute ok π
  have hp (i j : Fin 4) (hne : i ≠ j) : p (f i) (f j) :=
    pair _ _ fun z hz => no_pair_miss perm hne (five z hz)
  have hq : q (f 0) (f 1) (f 2) :=
    triple _ _ _ fun z hz => no_triple_miss perm (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) (four z hz)
  obtain ⟨t, ⟨iso⟩⟩ := finish f sorted
    (hp 0 1 (by decide)) (hp 0 2 (by decide)) (hp 0 3 (by decide))
    (hp 1 2 (by decide)) (hp 1 3 (by decide)) (hp 2 3 (by decide)) hq perm
  rw [rows] at iso
  exact ⟨t, ⟨iso.trans (permuteIso A R π)⟩⟩

end RamseyDirect12

namespace RamseyMask

-- A row is marked if it contains at least one selected vertex below n.
def combined (cols : List Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let rest := combined cols s k
    if s.testBit k then cols[k]?.getD 0 ||| rest else rest

def avoid (n m : Nat) (cols : List Nat) (s : Nat) : Nat :=
  (2 ^ m - 1) ^^^ combined cols s n

private theorem combined_hit (cols : List Nat) (s t i n : Nat) (hi : i < n)
    (hs : s.testBit i = true) (hc : (cols[i]?.getD 0).testBit t = true) :
    (combined cols s n).testBit t = true := by
  induction n with
  | zero => exact (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    rw [combined]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
    · by_cases hb : s.testBit n = true <;> simp [hb, ih h]
    · subst n
      simp [hs, hc]

theorem avoid_sound {n : Nat} {adj rows cols : List Nat}
    (ok : checkCover n adj rows cols = true) (s : Nat) (t : Fin rows.length)
    (hit : (avoid n rows.length cols s).testBit t.val = true) :
    Disjoint (setOfMask n s) (setOfMask n (rows.get t)) := by
  rw [checkCover, Bool.and_eq_true, List.all_eq_true] at ok
  apply Finset.disjoint_left.mpr
  intro i hi hr
  have hc : cols[i.val]?.getD 0 = column i.val rows :=
    eq_of_beq (ok.1 i.val (List.mem_range.mpr i.isLt))
  have hcol : (cols[i.val]?.getD 0).testBit t.val = true := by
    rw [hc, column_bit _ _ _ t.isLt]
    exact (Finset.mem_filter.mp hr).2
  have h := combined_hit cols s t.val i.val n i.isLt (Finset.mem_filter.mp hi).2 hcol
  simp [avoid, t.isLt, h] at hit

-- Out-of-range reads return zero, so a set bit certifies a valid index as well.
theorem avoid_get_sound {n : Nat} {adj rows cols : List Nat}
    (ok : checkCover n adj rows cols = true) (six : List Nat) (idx : Nat)
    (t : Fin rows.length)
    (hit : ((six.map (avoid n rows.length cols))[idx]?.getD 0).testBit t.val = true) :
    ∃ s, six[idx]? = some s ∧ Disjoint (setOfMask n s) (setOfMask n (rows.get t)) := by
  rw [List.getElem?_map] at hit
  cases hs : six[idx]? with
  | none => simp [hs] at hit
  | some s =>
    rw [hs] at hit
    exact ⟨s, rfl, avoid_sound ok s t hit⟩

end RamseyMask

/- Reduce the degree-four branch to sorted row indices, six pair tests and one
    triple test. Only the positions are distinct. Their rows may be equal. -/
namespace RamseyRoot

open SimpleGraph Finset RamseyMask

variable {n d : ℕ} {A : SimpleGraph (Fin n)} {R : Fin d → Finset (Fin n)}

theorem no_pair_miss (ok : admissible A R 6) {i j : Fin d} (hij : i ≠ j)
    {S : Finset (Fin n)} (hS : Aᶜ.IsNClique 5 S) :
    ¬ (Disjoint S (R i) ∧ Disjoint S (R j)) := by
  rintro ⟨hi, hj⟩
  have bound := ok.2 S {i, j} hS.isClique (by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption)
  have count : ({i, j} : Finset (Fin d)).card = 2 := by simp [hij]
  rw [hS.card_eq, count] at bound
  omega

theorem no_triple_miss (ok : admissible A R 6) {i j k : Fin d}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {S : Finset (Fin n)} (hS : Aᶜ.IsNClique 4 S) :
    ¬ (Disjoint S (R i) ∧ Disjoint S (R j) ∧ Disjoint S (R k)) := by
  rintro ⟨hi, hj, hk⟩
  have bound := ok.2 S {i, j, k} hS.isClique (by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption)
  have count : ({i, j, k} : Finset (Fin d)).card = 3 := by simp [hij, hik, hjk]
  rw [hS.card_eq, count] at bound
  omega

-- F and H may be partial lists. The row catalogue needs exact matches, so that
-- sorting chosen row indices only permutes the new vertices of the extension.
theorem reduce_four {m : ℕ} {J V : Type} (A : SimpleGraph (Fin 17))
    (B : J → SimpleGraph V) (C : Fin m → Finset (Fin 17))
    (cover : ∀ S : Finset (Fin 17), Aᶜ.IsClique S → 3 ≤ S.card → ∃ u, C u = S)
    (F H : List Nat)
    (five : ∀ z ∈ F, Aᶜ.IsNClique 5 (maskSet 17 z))
    (four : ∀ z ∈ H, Aᶜ.IsNClique 4 (maskSet 17 z))
    (p : Fin m → Fin m → Prop) (q : Fin m → Fin m → Fin m → Prop)
    (pair : ∀ u v, (∀ z ∈ F, ¬ (Disjoint (maskSet 17 z) (C u) ∧
      Disjoint (maskSet 17 z) (C v))) → p u v)
    (triple : ∀ u v w, (∀ z ∈ H, ¬ (Disjoint (maskSet 17 z) (C u) ∧
      Disjoint (maskSet 17 z) (C v) ∧ Disjoint (maskSet 17 z) (C w))) → q u v w)
    (finish : ∀ f : Fin 4 → Fin m, Monotone f →
      p (f 0) (f 1) → p (f 0) (f 2) → p (f 0) (f 3) →
      p (f 1) (f 2) → p (f 1) (f 3) → p (f 2) (f 3) →
      q (f 0) (f 1) (f 2) → ∃ t, Nonempty (B t ≃g build A (C ∘ f)))
    (R : Fin 4 → Finset (Fin 17)) (ok : admissible A R 6)
    (large : ∀ i, 3 ≤ (R i).card) :
    ∃ t, Nonempty (B t ≃g build A R) := by
  choose g hg using fun i => cover (R i) (ok.1 i) (large i)
  let π := Tuple.sort g
  let f := g ∘ π
  have sorted : Monotone f := Tuple.monotone_sort g
  have rows : C ∘ f = R ∘ π := funext fun i => hg (π i)
  have perm : admissible A (C ∘ f) 6 := by
    rw [rows]
    exact admissible_permute ok π
  have hp (i j : Fin 4) (hne : i ≠ j) : p (f i) (f j) :=
    pair _ _ fun z hz => no_pair_miss perm hne (five z hz)
  have hq : q (f 0) (f 1) (f 2) :=
    triple _ _ _ fun z hz => no_triple_miss perm (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) (four z hz)
  obtain ⟨t, ⟨iso⟩⟩ := finish f sorted
    (hp 0 1 (by decide)) (hp 0 2 (by decide)) (hp 0 3 (by decide))
    (hp 1 2 (by decide)) (hp 1 3 (by decide)) (hp 2 3 (by decide)) hq
  rw [rows] at iso
  exact ⟨t, ⟨iso.trans (permuteIso A R π)⟩⟩

end RamseyRoot

/- Generated by four_iso.py. The three targets are catalogue lines 65, 149, 150. -/
namespace RamseyFour
open SimpleGraph RamseyMask RamseyRoot

private def b0 : List Nat := [2703360, 1474560, 156208, 102512, 3148044, 787596, 1198600, 1136672, 804368, 2195780, 2269472, 819408, 2760840, 1381380, 33221, 19978, 139913, 70726, 2107682, 1055009, 532690, 267793]
private def b1 : List Nat := [120, 3670084, 491522, 2499585, 1396737, 576001, 1923, 2373696, 3047488, 1380448, 575560, 1246368, 688784, 1654920, 2237488, 1053988, 2107924, 22796, 924, 13602, 43538, 82314]
private def b2 : List Nat := [2686980, 1441800, 21761, 43522, 3207168, 838656, 2789504, 1400896, 428548, 607496, 3154468, 3150120, 329812, 656536, 131764, 65912, 168577, 90434, 2101666, 1057377, 527506, 265297]

def B (t : Fin 3) : SimpleGraph (Fin 22) :=
  match t.val with
  | 0 => graph 22 b0
  | 1 => graph 22 b1
  | _ => graph 22 b2

def records : List (Nat × List Nat) := [
  (4, [1100, 8756, 34962, 69898]),
  (4, [1101, 8756, 34962, 69898]),
  (4, [4370, 8748, 17482, 34964]),
  (4, [4371, 8748, 17482, 34964]),
  (4, [8748, 17482, 34964, 69906]),
  (4, [8756, 17484, 34962, 69898])]

private def Hit (i : Fin 7) (r : List Nat) : Prop :=
  ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives i)
      (fun j : Fin 4 => maskSet 17 (r[j.val]?.getD 0)))

set_option maxHeartbeats 4000000 in
private theorem hit0 : Hit 4 [1100, 8756, 34962, 69898] := by
  refine ⟨2, ?_⟩
  exact iso_of_checkRoot (n := 17) (d := 4) (a := Ramsey17.a4)
    (r := [1100, 8756, 34962, 69898]) (b := b2)
    (p := [0, 7, 13, 11, 8, 14, 15, 5, 4, 6, 9, 12, 10, 16, 2, 21, 19, 3, 17, 18, 20, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1 : Hit 4 [1101, 8756, 34962, 69898] := by
  refine ⟨1, ?_⟩
  exact iso_of_checkRoot (n := 17) (d := 4) (a := Ramsey17.a4)
    (r := [1101, 8756, 34962, 69898]) (b := b1)
    (p := [1, 14, 10, 9, 18, 17, 7, 12, 11, 13, 8, 16, 15, 21, 2, 20, 19, 6, 3, 4, 5, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit2 : Hit 4 [4370, 8748, 17482, 34964] := by
  refine ⟨2, ?_⟩
  exact iso_of_checkRoot (n := 17) (d := 4) (a := Ramsey17.a4)
    (r := [4370, 8748, 17482, 34964]) (b := b2)
    (p := [0, 11, 8, 7, 13, 5, 4, 14, 15, 12, 10, 6, 9, 21, 19, 16, 2, 3, 18, 20, 17, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3 : Hit 4 [4371, 8748, 17482, 34964] := by
  refine ⟨1, ?_⟩
  exact iso_of_checkRoot (n := 17) (d := 4) (a := Ramsey17.a4)
    (r := [4371, 8748, 17482, 34964]) (b := b1)
    (p := [1, 9, 18, 14, 10, 12, 11, 17, 7, 16, 15, 13, 8, 20, 19, 21, 2, 6, 4, 5, 3, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit4 : Hit 4 [8748, 17482, 34964, 69906] := by
  refine ⟨0, ?_⟩
  exact iso_of_checkRoot (n := 17) (d := 4) (a := Ramsey17.a4)
    (r := [8748, 17482, 34964, 69906]) (b := b0)
    (p := [0, 11, 6, 13, 10, 4, 5, 2, 3, 7, 8, 12, 9, 19, 21, 16, 14, 20, 18, 17, 15, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit5 : Hit 4 [8756, 17484, 34962, 69898] := by
  refine ⟨0, ?_⟩
  exact iso_of_checkRoot (n := 17) (d := 4) (a := Ramsey17.a4)
    (r := [8756, 17484, 34962, 69898]) (b := b0)
    (p := [0, 13, 10, 11, 6, 2, 3, 4, 5, 12, 9, 7, 8, 16, 14, 19, 21, 17, 15, 20, 18, 1]) (by decide +kernel)

theorem record_sound (i : Fin 7) (r : List Nat) (h : (i.val, r) ∈ records) :
    ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives i)
      (fun j : Fin 4 => maskSet 17 (r[j.val]?.getD 0))) := by
  simp only [records, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩
  · have he : i = (4 : Fin 7) := Fin.ext hi
    subst i
    exact hit0
  · have he : i = (4 : Fin 7) := Fin.ext hi
    subst i
    exact hit1
  · have he : i = (4 : Fin 7) := Fin.ext hi
    subst i
    exact hit2
  · have he : i = (4 : Fin 7) := Fin.ext hi
    subst i
    exact hit3
  · have he : i = (4 : Fin 7) := Fin.ext hi
    subst i
    exact hit4
  · have he : i = (4 : Fin 7) := Fin.ext hi
    subst i
    exact hit5

end RamseyFour

namespace RamseyFour
open RamseyMask RamseyRoot SimpleGraph Finset

-- Masks in L index rows disjoint from each particular witness.
def bad (i : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => if m.testBit i then m ||| bad i ms else bad i ms

def after (n i : Nat) (L : List Nat) : Nat :=
  (2^n - 1) ^^^ ((2^i - 1) ||| bad i L)

theorem allowed {n i j : Nat} {L : List Nat} (lt : j < n) (le : i ≤ j)
    (ok : ∀ m ∈ L, ¬ (m.testBit i = true ∧ m.testBit j = true)) :
    (after n i L).testBit j = true := by
  have zero : (bad i L).testBit j = false := by
    induction L with
    | nil => exact Nat.zero_testBit j
    | cons m ms ih =>
      have rest := ih (fun u hu => ok u (List.mem_cons_of_mem _ hu))
      by_cases b : m.testBit i = true
      · have no := Bool.eq_false_iff.mpr fun h => ok m List.mem_cons_self ⟨b, h⟩
        simp [bad, b, no, rest]
      · simp [bad, b, rest]
  simp [after, lt, Nat.not_lt_of_ge le, zero]

-- Recursion takes the highest set bit and keeps the lower part.
def each (accept : Nat → Bool) : Nat → Nat → Bool
  | 0, m => m == 0
  | k+1, m => m == 0 || (accept m.log2 && each accept k (m % (1 <<< m.log2)))

theorem each_sound {accept : Nat → Bool} {k m x : Nat}
    (ok : each accept k m = true) (hit : m.testBit x = true) : accept x = true := by
  have ne : m ≠ 0 := by rintro rfl; simp at hit
  induction k generalizing m with
  | zero => simp [each, ne] at ok
  | succ k ih =>
    simp only [each, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at ok
    obtain ⟨top, rest⟩ := ok.resolve_left ne
    have le := (Nat.le_log2 ne).mpr (Nat.ge_two_pow_of_testBit hit)
    rcases le.eq_or_lt with eq | smaller
    · exact eq.symm ▸ top
    · have low : (m % (1 <<< m.log2)).testBit x = true := by
        simp [Nat.one_shiftLeft, Nat.testBit_mod_two_pow, smaller, hit]
      exact ih rest low (by rintro h; simp [h] at low)

def admits (short : List Nat) (i j k : Nat) : Bool :=
  short.all fun m => !(m.testBit i && m.testBit j && m.testBit k)

def findFour (size : Nat) (next : Nat → Nat) (short : List Nat)
    (leaf : Nat → Nat → Nat → Nat → Bool) : Bool :=
  (List.range size).all fun i =>
    each (fun j =>
      let common := next i &&& next j
      each (fun k =>
        let last := common &&& next k
        last == 0 || !admits short i j k || each (leaf i j k) size last) size common)
      size (next i)

theorem findFour_sound {size : Nat} {next : Nat → Nat} {short : List Nat}
    {leaf : Nat → Nat → Nat → Nat → Bool} (ok : findFour size next short leaf = true)
    {i j k l : Nat} (hi : i < size)
    (ij : (next i).testBit j = true) (ik : (next i).testBit k = true)
    (il : (next i).testBit l = true) (jk : (next j).testBit k = true)
    (jl : (next j).testBit l = true) (kl : (next k).testBit l = true)
    (pass : admits short i j k = true) : leaf i j k l = true := by
  have first := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  have second := each_sound first ij
  have hk : (next i &&& next j).testBit k = true := by simp [ik,jk]
  have third := each_sound second hk
  have hl : (next i &&& next j &&& next k).testBit l = true := by simp [il,jl,kl]
  have ne : next i &&& next j &&& next k ≠ 0 := by
    intro e
    simp [e] at hl
  simp [ne, pass] at third
  exact each_sound third hl

end RamseyFour

namespace RamseyFour
open RamseyMask SimpleGraph Finset

def finish (a out : List Nat) : Nat → Nat → Nat → Bool
  | 0, p, _ => smallOK 2 p || out.contains p
  | k+1, p, b =>
    finish a out k p b &&
      (b.testBit k || p.testBit k ||
        finish a out k (p ||| (1 <<< k)) (b ||| a[k]?.getD 0))

variable {a out : List Nat} {S : Finset (Fin 17)} {p b : Nat}

private theorem add_bit {x : Fin 17} (hx : x ∈ S) (sub : maskSet 17 p ⊆ S) :
    maskSet 17 (p ||| (1 <<< x.val)) ⊆ S := by
  intro y hy
  simp only [mem_maskSet, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at hy
  rcases hy with h | h
  · exact sub (mem_maskSet.mpr h)
  · exact (Fin.ext h : x = y) ▸ hx

private theorem more_blocked (g : graphOK 17 a = true) (ind : (graph 17 a)ᶜ.IsClique S)
    (free : ∀ y ∈ S, b.testBit y.val = false) {x : Fin 17} (hx : x ∈ S) :
    ∀ y ∈ S, (b ||| a[x.val]?.getD 0).testBit y.val = false := by
  intro y hy
  have ne : ¬ (graph 17 a).Adj x y := by
    by_cases e : x = y
    · exact e ▸ (graph 17 a).loopless.irrefl x
    · exact (ind hx hy e).2
  have no := Bool.eq_false_iff.mpr (mt (adj_iff g x y).mpr ne)
  simp [Nat.testBit_or, free y hy, no]

private theorem finish_sound (g : graphOK 17 a = true) (ind : (graph 17 a)ᶜ.IsClique S)
    (large : 3 ≤ S.card) (k : Nat) (le : k ≤ 17) (sub : maskSet 17 p ⊆ S)
    (free : ∀ y ∈ S, b.testBit y.val = false)
    (done : ∀ y ∈ S, k ≤ y.val → y ∈ maskSet 17 p)
    (ok : finish a out k p b = true) :
    ∃ m ∈ out, S = maskSet 17 m := by
  induction k generalizing p b with
  | zero =>
    have eq := Finset.Subset.antisymm (fun y hy => done y hy (Nat.zero_le _)) sub
    rw [finish, Bool.or_eq_true] at ok
    rcases ok with tiny | mem
    · have small : (maskSet 17 p).card ≤ 2 := small_of_check 17 2 p tiny
      rw [← eq] at small
      omega
    · exact ⟨p, by simpa using mem, eq⟩
  | succ k ih =>
    rw [finish, Bool.and_eq_true] at ok
    let x : Fin 17 := ⟨k, le⟩
    by_cases hm : x ∈ S ∧ x ∉ maskSet 17 p
    · have fr : b.testBit k = false := free x hm.1
      have zero : p.testBit k = false := Bool.eq_false_iff.mpr (fun h => hm.2 (mem_maskSet.mpr h))
      have inc := ok.2
      simp only [fr, zero, Bool.false_or] at inc
      apply ih (by omega) (add_bit hm.1 sub) (more_blocked g ind free hm.1) _ inc
      intro y hy h
      rcases h.eq_or_lt with e | lt
      · have eq : x = y := Fin.ext e
        subst y
        simp [mem_maskSet]
      · have hit := mem_maskSet.mp (done y hy lt)
        simp [mem_maskSet, hit]
    · apply ih (by omega) sub free _ ok.1
      intro y hy h
      rcases h.eq_or_lt with e | lt
      · have eq : x = y := Fin.ext e
        subst y
        exact of_not_not fun ne => hm ⟨hy, ne⟩
      · exact done y hy lt


theorem complete_rows (g : graphOK 17 a = true) (ok : finish a out 17 0 0 = true)
    (S : Finset (Fin 17)) (ind : (graph 17 a)ᶜ.IsClique S) (large : 3 ≤ S.card) :
    ∃ i : Fin out.length, maskSet 17 (out.get i) = S := by
  obtain ⟨m, hm, eq⟩ := finish_sound g ind large 17 le_rfl
    (by simp [maskSet]) (fun y _ => Nat.zero_testBit y.val)
    (fun y _ hy => (Nat.not_le_of_lt y.isLt hy).elim) ok
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  exact ⟨i, by rw [hi, eq]⟩

end RamseyFour

namespace RamseyFour
open RamseyRoot RamseyMask SimpleGraph Finset

def links (size : Nat) (L : List Nat) (i : Nat) : Nat :=
  (((List.range size).map (fun j => after size j L))[i]?).getD 0

theorem links_eq {n i : Nat} (hi : i < n) (L : List Nat) :
    links n L i = after n i L := by
  have h : i < (List.range n).length := by simpa using hi
  simp [links, List.getElem?_map, List.getElem?_eq_getElem h]

def rowAt (rs : List Nat) (j : Nat) := rs[j]?.getD 0

def accept (seed : Nat) (rs : List Nat) (u v w z : Nat) : Bool :=
  records.contains (seed, [rowAt rs u, rowAt rs v, rowAt rs w, rowAt rs z])

def test (i : Nat) (a rs cols F H : List Nat) : Bool :=
  graphOK 17 a && (checkCover 17 a rs cols &&
    (finish a rs 17 0 0 && (F.all (independentOK 17 a 5) &&
    (H.all (independentOK 17 a 4) &&
    findFour rs.length (links rs.length (F.map (avoid 17 rs.length cols)))
      (H.map (avoid 17 rs.length cols)) (accept i rs)))))

theorem avoid3 (a b c : Bool) (h : ¬ (a = true ∧ b = true ∧ c = true)) :
    (!(a && b && c)) = true := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem certified (i : Fin 7) (a rs cols F H : List Nat)
    (eq : Ramsey17.representatives i = graph 17 a)
    (ok : test i.val a rs cols F H = true) (R : Fin 4 → Finset (Fin 17))
    (valid : admissible (Ramsey17.representatives i) R 6) (large : ∀ j, 3 ≤ (R j).card) :
    ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives i) R) := by
  simp only [test, Bool.and_eq_true] at ok
  obtain ⟨gr, co, cv, sf, sh, check⟩ := ok
  let C := fun u : Fin rs.length => maskSet 17 (rs.get u)
  let D := avoid 17 rs.length cols
  let N := links rs.length (F.map D)
  let P := fun u v : Fin rs.length => u ≤ v → (N u.val).testBit v.val = true
  let Q := fun u v w : Fin rs.length => admits (H.map D) u.val v.val w.val = true
  refine reduce_four _ B C ?_ F H ?_ ?_ P Q ?_ ?_ ?_ R valid large
  · rw [eq]
    exact complete_rows gr cv
  · rw [eq]
    exact fun z hz => independent (List.all_eq_true.mp sf z hz)
  · rw [eq]
    exact fun z hz => independent (List.all_eq_true.mp sh z hz)
  · intro u v safe le
    unfold N
    rw [links_eq u.isLt]
    apply allowed v.isLt le
    intro m hm badPair
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    exact safe z hz ⟨avoid_sound co z u badPair.1, avoid_sound co z v badPair.2⟩
  · intro u v w safe
    apply List.all_eq_true.mpr
    intro m hm
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    apply avoid3
    rintro ⟨hu, hv, hw⟩
    exact safe z hz ⟨avoid_sound co z u hu, avoid_sound co z v hv, avoid_sound co z w hw⟩
  · intro f mono p01 p02 p03 p12 p13 p23 pass
    have hit := findFour_sound check (f 0).isLt (p01 (mono (by decide)))
      (p02 (mono (by decide))) (p03 (mono (by decide))) (p12 (mono (by decide)))
      (p13 (mono (by decide))) (p23 (mono (by decide))) pass
    let r := [rowAt rs (f 0).val, rowAt rs (f 1).val, rowAt rs (f 2).val, rowAt rs (f 3).val]
    have mem : (i.val, r) ∈ records := by simpa only [accept, List.contains_iff_mem] using hit
    have he : C ∘ f = fun j : Fin 4 => maskSet 17 (r[j.val]?.getD 0) := by
      have aux (u : Fin rs.length) : maskSet 17 (rs.get u) = maskSet 17 (rowAt rs u.val) := by
        simp [rowAt]
      funext j
      fin_cases j <;> exact aux _
    rw [he]
    exact record_sound i r mem

end RamseyFour

namespace RamseyDirect12
open RamseyRoot RamseyMask SimpleGraph Finset
open RamseyFour (links links_eq rowAt avoid3 after allowed admits findFour findFour_sound)

def accept (seed : Nat) (rs short cuts : List Nat) (u v w z : Nat) : Bool :=
  (!admits short u v z) || ((cuts.any fun m => m.testBit u && m.testBit v && m.testBit w && m.testBit z) ||
  records.contains (seed, [rowAt rs u, rowAt rs v, rowAt rs w, rowAt rs z]))

def test (i : Nat) (a rs cols F H K : List Nat) : Bool :=
  graphOK 7 a && (checkCover 7 a rs cols &&
    (finish a rs 7 0 0 && (F.all (independentOK 7 a 3) &&
    (H.all (independentOK 7 a 2) && (K.all (independentOK 7 a 1) &&
    findFour rs.length (links rs.length (F.map (avoid 7 rs.length cols)))
      (H.map (avoid 7 rs.length cols)) (accept i rs (H.map (avoid 7 rs.length cols)) (K.map (avoid 7 rs.length cols))))))))

theorem certified (i : Fin 9) (a rs cols F H K : List Nat)
    (eq : A7 i = graph 7 a)
    (ok : test i.val a rs cols F H K = true) (R : Fin 4 → Finset (Fin 7))
    (valid : admissible (A7 i) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 i) R) := by
  simp only [test, Bool.and_eq_true] at ok
  obtain ⟨gr, co, cv, sf, sh, sk, check⟩ := ok
  let C := fun u : Fin rs.length => maskSet 7 (rs.get u)
  let D := avoid 7 rs.length cols
  let N := links rs.length (F.map D)
  let P := fun u v : Fin rs.length => u ≤ v → (N u.val).testBit v.val = true
  let Q := fun u v w : Fin rs.length => admits (H.map D) u.val v.val w.val = true
  refine reduce_four _ RamseyDirect.A C ?_ F H ?_ ?_ P Q ?_ ?_ ?_ R valid
  · rw [eq]
    exact complete_rows gr cv
  · rw [eq]
    exact fun z hz => independent (List.all_eq_true.mp sf z hz)
  · rw [eq]
    exact fun z hz => independent (List.all_eq_true.mp sh z hz)
  · intro u v safe le
    unfold N
    rw [links_eq u.isLt]
    apply allowed v.isLt le
    intro m hm badPair
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    exact safe z hz ⟨avoid_sound co z u badPair.1, avoid_sound co z v badPair.2⟩
  · intro u v w safe
    apply List.all_eq_true.mpr
    intro m hm
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    apply avoid3
    rintro ⟨hu, hv, hw⟩
    exact safe z hz ⟨avoid_sound co z u hu, avoid_sound co z v hv, avoid_sound co z w hw⟩
  · intro f mono p01 p02 p03 p12 p13 p23 pass perm
    have hit := findFour_sound check (f 0).isLt (p01 (mono (by decide)))
      (p02 (mono (by decide))) (p03 (mono (by decide))) (p12 (mono (by decide)))
      (p13 (mono (by decide))) (p23 (mono (by decide))) pass
    let r := [rowAt rs (f 0).val, rowAt rs (f 1).val, rowAt rs (f 2).val, rowAt rs (f 3).val]
    rw [accept, Bool.or_eq_true] at hit
    have extra : admits (H.map D) (f 0).val (f 1).val (f 3).val = true := by
      apply List.all_eq_true.mpr
      intro m hm
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
      apply avoid3
      rintro ⟨hx, hy, hz'⟩
      have ind : (A7 i)ᶜ.IsNClique 2 (maskSet 7 z) := by
        rw [eq]
        exact independent (List.all_eq_true.mp sh z hz)
      exact no_triple_miss perm (i := 0) (j := 1) (k := 3)
        (by decide) (by decide) (by decide) ind
        ⟨avoid_sound co z (f 0) hx, avoid_sound co z (f 1) hy, avoid_sound co z (f 3) hz'⟩
    have left := hit.resolve_left (by rw [extra]; decide)
    rw [Bool.or_eq_true] at left
    rcases left with bad | good
    · obtain ⟨m, hm, bits⟩ := List.any_eq_true.mp bad
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
      simp only [Bool.and_eq_true] at bits
      have pair : (A7 i)ᶜ.IsNClique 1 (maskSet 7 z) := by
        rw [eq]
        exact independent (List.all_eq_true.mp sk z hz)
      exfalso
      apply no_quad_miss _ _ perm pair
      intro j
      fin_cases j
      · exact avoid_sound co z (f 0) bits.1.1.1
      · exact avoid_sound co z (f 1) bits.1.1.2
      · exact avoid_sound co z (f 2) bits.1.2
      · exact avoid_sound co z (f 3) bits.2
    have mem : (i.val, r) ∈ records := by simpa only [List.contains_iff_mem] using good
    have he : C ∘ f = fun j : Fin 4 => maskSet 7 (r[j.val]?.getD 0) := by
      have aux (u : Fin rs.length) : maskSet 7 (rs.get u) = maskSet 7 (rowAt rs u.val) := by
        simp [rowAt]
      funext j
      fin_cases j <;> exact aux _
    rw [he]
    exact record_sound i r mem

end RamseyDirect12

namespace RamseyDirect12
open SimpleGraph RamseyMask RamseyRoot

private def rs0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 17, 20, 21, 24, 28, 32, 34, 40, 42, 48, 56, 64, 65, 66, 67, 80, 81, 96, 98, 112]
private def cols0 : List Nat := [704684202, 2351434444, 183536, 11734784, 5113114624, 7532707840, 8573157376]
private def F0 : List Nat := [7, 14, 21, 28, 42, 56, 67, 81, 98, 112]
private def H0 : List Nat := []
private def K0 : List Nat := [1, 4, 8, 32, 64]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass0 : test 0 a7_0 rs0 cols0 F0 H0 K0 = true := by decide +kernel

theorem ext0 (R : Fin 4 → Finset (Fin 7)) (ok : admissible (A7 0) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 0) R) :=
  certified 0 a7_0 rs0 cols0 F0 H0 K0 rfl pass0 R ok

private def rs1 : List Nat := [2, 3, 6, 7, 10, 14, 20, 21, 24, 28, 34, 42, 56, 0, 1, 4, 5, 8, 12, 16, 17, 32, 40, 48, 64, 65, 80, 81, 96, 112]
private def cols1 : List Nat := [168902794, 3135, 361196, 4594480, 748164032, 819993600, 1056964608]
private def F1 : List Nat := [7, 14, 21, 28, 42, 56, 81, 112]
private def H1 : List Nat := [65, 96]
private def K1 : List Nat := [64, 4, 8]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass1 : test 1 a7_1 rs1 cols1 F1 H1 K1 = true := by decide +kernel

theorem ext1 (R : Fin 4 → Finset (Fin 7)) (ok : admissible (A7 1) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 1) R) :=
  certified 1 a7_1 rs1 cols1 F1 H1 K1 rfl pass1 R ok

private def rs2 : List Nat := [2, 3, 6, 7, 10, 14, 20, 21, 28, 56, 81, 0, 1, 4, 5, 8, 12, 16, 17, 24, 32, 40, 48, 64, 65, 80, 96, 112]
private def cols2 : List Nat := [17061002, 63, 90604, 2720560, 172885952, 208667136, 260047872]
private def F2 : List Nat := [7, 14, 21, 28, 56, 81, 112]
private def H2 : List Nat := [40, 65, 96]
private def K2 : List Nat := [2, 32, 64]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass2 : test 2 a7_2 rs2 cols2 F2 H2 K2 = true := by decide +kernel

theorem ext2 (R : Fin 4 → Finset (Fin 7)) (ok : admissible (A7 2) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 2) R) :=
  certified 2 a7_2 rs2 cols2 F2 H2 K2 rfl pass2 R ok

private def rs3 : List Nat := [4, 5, 6, 7, 10, 12, 14, 17, 20, 21, 28, 0, 1, 2, 3, 8, 16, 24, 32, 40, 48, 56, 64, 65, 66, 67, 96]
private def cols3 : List Nat := [41964170, 50356316, 1903, 2786416, 3344256, 71041024, 130023424]
private def F3 : List Nat := [7, 14, 21, 28, 56, 67]
private def H3 : List Nat := [65, 66, 96]
private def K3 : List Nat := [4]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass3 : test 3 a7_3 rs3 cols3 F3 H3 K3 = true := by decide +kernel

theorem ext3 (R : Fin 4 → Finset (Fin 7)) (ok : admissible (A7 3) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 3) R) :=
  certified 3 a7_3 rs3 cols3 F3 H3 K3 rfl pass3 R ok

private def rs4 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24, 28, 32, 33, 40, 48, 56, 64, 65, 66, 67, 80, 96, 97, 112]
private def cols4 : List Nat := [155320490, 25168588, 44272, 1363712, 303624192, 471793664, 534773760]
private def F4 : List Nat := [7, 14, 28, 56, 67, 97, 112]
private def H4 : List Nat := []
private def K4 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass4 : test 4 a7_4 rs4 cols4 F4 H4 K4 = true := by decide +kernel

theorem ext4 (R : Fin 4 → Finset (Fin 7)) (ok : admissible (A7 4) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 4) R) :=
  certified 4 a7_4 rs4 cols4 F4 H4 K4 rfl pass4 R ok

private def rs5 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24, 28, 32, 33, 40, 48, 56, 64, 65, 80, 96, 97, 112]
private def cols5 : List Nat := [37879978, 2764, 44272, 1363712, 77131776, 119472128, 132120576]
private def F5 : List Nat := [7, 14, 28, 56, 97, 112]
private def H5 : List Nat := []
private def K5 : List Nat := [2, 64]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass5 : test 5 a7_5 rs5 cols5 F5 H5 K5 = true := by decide +kernel

theorem ext5 (R : Fin 4 → Finset (Fin 7)) (ok : admissible (A7 5) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 5) R) :=
  certified 5 a7_5 rs5 cols5 F5 H5 K5 rfl pass5 R ok

private def rs6 : List Nat := [10, 14, 20, 28, 40, 56, 0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 16, 24, 32, 48, 64, 65, 80, 96, 112]
private def cols6 : List Nat := [2108032, 13059, 48142, 180283, 21692460, 25952304, 32505856]
private def F6 : List Nat := [7, 14, 28, 56, 112]
private def H6 : List Nat := [65, 96]
private def K6 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass6 : test 6 a7_6 rs6 cols6 F6 H6 K6 = true := by decide +kernel

theorem ext6 (R : Fin 4 → Finset (Fin 7)) (ok : admissible (A7 6) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 6) R) :=
  certified 6 a7_6 rs6 cols6 F6 H6 K6 rfl pass6 R ok

private def rs7 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24, 28, 32, 33, 48, 64, 65, 80, 96, 97, 112]
private def cols7 : List Nat := [9568426, 2764, 44272, 52992, 19197952, 29818880, 33030144]
private def F7 : List Nat := [7, 14, 28, 97, 112]
private def H7 : List Nat := []
private def K7 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass7 : test 7 a7_7 rs7 cols7 F7 H7 K7 = true := by decide +kernel

theorem ext7 (R : Fin 4 → Finset (Fin 7)) (ok : admissible (A7 7) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 7) R) :=
  certified 7 a7_7 rs7 cols7 F7 H7 K7 rfl pass7 R ok

private def rs8 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 24, 32, 40, 48, 56, 64, 65, 80, 96, 112]
private def cols8 : List Nat := [524458, 2764, 3312, 175872, 5451776, 6537216, 8126464]
private def F8 : List Nat := [7, 14, 56, 112]
private def H8 : List Nat := []
private def K8 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass8 : test 8 a7_8 rs8 cols8 F8 H8 K8 = true := by decide +kernel

theorem ext8 (R : Fin 4 → Finset (Fin 7)) (ok : admissible (A7 8) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 8) R) :=
  certified 8 a7_8 rs8 cols8 F8 H8 K8 rfl pass8 R ok

theorem extensions (i : Fin 9) (R : Fin 4 → Finset (Fin 7)) (ok : admissible (A7 i) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 i) R) := by
  fin_cases i
  · exact ext0 R ok
  · exact ext1 R ok
  · exact ext2 R ok
  · exact ext3 R ok
  · exact ext4 R ok
  · exact ext5 R ok
  · exact ext6 R ok
  · exact ext7 R ok
  · exact ext8 R ok


end RamseyDirect12

namespace RamseyDirect
open SimpleGraph Finset RamseyRoot
open scoped Classical

theorem degree_four (G : SimpleGraph (Fin 17)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6) : ∃ v, G.degree v = 4 := by
  by_contra! never
  have odd (v : Fin 17) : Odd (G.degree v) := by
    have hi := RamseySmall.degree_lt G tri small v
    obtain ⟨ht, hs⟩ := RamseySmall.peel G tri small v
    have low := RamseySmall.r35_card _ ht hs
    rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl, Fintype.card_fin] at low
    have missed := never v
    rw [Nat.odd_iff]
    omega
  have par := G.even_card_odd_degree_vertices
  simp only [odd, filter_true, card_univ, Fintype.card_fin] at par
  obtain ⟨k, hk⟩ := par
  omega

theorem direct {I J : Type} (A : I → SimpleGraph (Fin 12)) (B : J → SimpleGraph (Fin 17))
    (base : ∀ H : SimpleGraph (Fin 12), H.CliqueFree 3 → Hᶜ.CliqueFree 5 →
      ∃ i, Nonempty (A i ≃g H))
    (extend : ∀ i (R : Fin 4 → Finset (Fin 12)), admissible (A i) R 5 →
      ∃ j, Nonempty (B j ≃g build (A i) R))
    (G : SimpleGraph (Fin 17)) (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6) :
    ∃ j, Nonempty (B j ≃g G) := by
  obtain ⟨v, dv⟩ := degree_four G tri small
  obtain ⟨i, R, ok, ⟨iso⟩⟩ := reconstruct A base G v (Fintype.card_fin _) dv tri small
  obtain ⟨j, ⟨e⟩⟩ := extend i R ok
  exact ⟨j, ⟨e.trans iso⟩⟩

end RamseyDirect

namespace RamseyDirect
open RamseyMask SimpleGraph Finset

def finish (a out : List Nat) : Nat → Nat → Nat → Bool
  | 0, p, _ => out.contains p
  | k+1, p, b =>
    finish a out k p b &&
      (b.testBit k || p.testBit k ||
        finish a out k (p ||| (1 <<< k)) (b ||| a[k]?.getD 0))

variable {a out : List Nat} {S : Finset (Fin 12)} {p b : Nat}

private theorem add_bit {x : Fin 12} (hx : x ∈ S) (sub : maskSet 12 p ⊆ S) :
    maskSet 12 (p ||| (1 <<< x.val)) ⊆ S := by
  intro y hy
  simp only [mem_maskSet, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at hy
  rcases hy with h | h
  · exact sub (mem_maskSet.mpr h)
  · exact (Fin.ext h : x = y) ▸ hx

private theorem more_blocked (g : graphOK 12 a = true) (ind : (graph 12 a)ᶜ.IsClique S)
    (free : ∀ y ∈ S, b.testBit y.val = false) {x : Fin 12} (hx : x ∈ S) :
    ∀ y ∈ S, (b ||| a[x.val]?.getD 0).testBit y.val = false := by
  intro y hy
  have ne : ¬ (graph 12 a).Adj x y := by
    by_cases e : x = y
    · exact e ▸ (graph 12 a).loopless.irrefl x
    · exact (ind hx hy e).2
  have no := Bool.eq_false_iff.mpr (mt (adj_iff g x y).mpr ne)
  simp [Nat.testBit_or, free y hy, no]

private theorem finish_sound (g : graphOK 12 a = true) (ind : (graph 12 a)ᶜ.IsClique S)
    (k : Nat) (le : k ≤ 12) (sub : maskSet 12 p ⊆ S)
    (free : ∀ y ∈ S, b.testBit y.val = false)
    (done : ∀ y ∈ S, k ≤ y.val → y ∈ maskSet 12 p)
    (ok : finish a out k p b = true) :
    ∃ m ∈ out, S = maskSet 12 m := by
  induction k generalizing p b with
  | zero =>
    have eq := Finset.Subset.antisymm (fun y hy => done y hy (Nat.zero_le _)) sub
    rw [finish] at ok
    exact ⟨p, by simpa using ok, eq⟩
  | succ k ih =>
    rw [finish, Bool.and_eq_true] at ok
    let x : Fin 12 := ⟨k, le⟩
    by_cases hm : x ∈ S ∧ x ∉ maskSet 12 p
    · have fr : b.testBit k = false := free x hm.1
      have zero : p.testBit k = false := Bool.eq_false_iff.mpr (fun h => hm.2 (mem_maskSet.mpr h))
      have inc := ok.2
      simp only [fr, zero, Bool.false_or] at inc
      apply ih (by omega) (add_bit hm.1 sub) (more_blocked g ind free hm.1) _ inc
      intro y hy h
      rcases h.eq_or_lt with e | lt
      · have eq : x = y := Fin.ext e
        subst y
        simp [mem_maskSet]
      · have hit := mem_maskSet.mp (done y hy lt)
        simp [mem_maskSet, hit]
    · apply ih (by omega) sub free _ ok.1
      intro y hy h
      rcases h.eq_or_lt with e | lt
      · have eq : x = y := Fin.ext e
        subst y
        exact of_not_not fun ne => hm ⟨hy, ne⟩
      · exact done y hy lt


theorem complete_rows (g : graphOK 12 a = true) (ok : finish a out 12 0 0 = true)
    (S : Finset (Fin 12)) (ind : (graph 12 a)ᶜ.IsClique S) :
    ∃ i : Fin out.length, maskSet 12 (out.get i) = S := by
  obtain ⟨m, hm, eq⟩ := finish_sound g ind 12 le_rfl
    (by simp [maskSet]) (fun y _ => Nat.zero_testBit y.val)
    (fun y _ hy => (Nat.not_le_of_lt y.isLt hy).elim) ok
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  exact ⟨i, by rw [hi, eq]⟩

end RamseyDirect

namespace RamseyDirect

open SimpleGraph Finset RamseyMask RamseyRoot

variable {n d : ℕ} {A : SimpleGraph (Fin n)} {R : Fin d → Finset (Fin n)}

theorem no_pair_miss (ok : admissible A R 5) {i j : Fin d} (hij : i ≠ j)
    {S : Finset (Fin n)} (hS : Aᶜ.IsNClique 4 S) :
    ¬ (Disjoint S (R i) ∧ Disjoint S (R j)) := by
  rintro ⟨hi, hj⟩
  have bound := ok.2 S {i, j} hS.isClique (by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption)
  have count : ({i, j} : Finset (Fin d)).card = 2 := by simp [hij]
  rw [hS.card_eq, count] at bound
  omega

theorem no_triple_miss (ok : admissible A R 5) {i j k : Fin d}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {S : Finset (Fin n)} (hS : Aᶜ.IsNClique 3 S) :
    ¬ (Disjoint S (R i) ∧ Disjoint S (R j) ∧ Disjoint S (R k)) := by
  rintro ⟨hi, hj, hk⟩
  have bound := ok.2 S {i, j, k} hS.isClique (by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption)
  have count : ({i, j, k} : Finset (Fin d)).card = 3 := by simp [hij, hik, hjk]
  rw [hS.card_eq, count] at bound
  omega

theorem no_quad_miss (A : SimpleGraph (Fin 12)) (R : Fin 4 → Finset (Fin 12))
    (ok : admissible A R 5) {S : Finset (Fin 12)} (hS : Aᶜ.IsNClique 2 S)
    (h : ∀ j, Disjoint S (R j)) : False := by
  have bound := ok.2 S univ hS.isClique (fun i _ => h i)
  rw [hS.card_eq, card_univ, Fintype.card_fin] at bound
  omega

-- F and H may be partial lists. The row catalogue needs exact matches, so that
-- sorting chosen row indices only permutes the new vertices of the extension.
theorem reduce_four {m : ℕ} {J V : Type} (A : SimpleGraph (Fin 12))
    (B : J → SimpleGraph V) (C : Fin m → Finset (Fin 12))
    (cover : ∀ S : Finset (Fin 12), Aᶜ.IsClique S → ∃ u, C u = S)
    (F H : List Nat)
    (five : ∀ z ∈ F, Aᶜ.IsNClique 4 (maskSet 12 z))
    (four : ∀ z ∈ H, Aᶜ.IsNClique 3 (maskSet 12 z))
    (p : Fin m → Fin m → Prop) (q : Fin m → Fin m → Fin m → Prop)
    (pair : ∀ u v, (∀ z ∈ F, ¬ (Disjoint (maskSet 12 z) (C u) ∧
      Disjoint (maskSet 12 z) (C v))) → p u v)
    (triple : ∀ u v w, (∀ z ∈ H, ¬ (Disjoint (maskSet 12 z) (C u) ∧
      Disjoint (maskSet 12 z) (C v) ∧ Disjoint (maskSet 12 z) (C w))) → q u v w)
    (finish : ∀ f : Fin 4 → Fin m, Monotone f →
      p (f 0) (f 1) → p (f 0) (f 2) → p (f 0) (f 3) →
      p (f 1) (f 2) → p (f 1) (f 3) → p (f 2) (f 3) →
      q (f 0) (f 1) (f 2) → admissible A (C ∘ f) 5 → ∃ t, Nonempty (B t ≃g build A (C ∘ f)))
    (R : Fin 4 → Finset (Fin 12)) (ok : admissible A R 5) :
    ∃ t, Nonempty (B t ≃g build A R) := by
  choose g hg using fun i => cover (R i) (ok.1 i)
  let π := Tuple.sort g
  let f := g ∘ π
  have sorted : Monotone f := Tuple.monotone_sort g
  have rows : C ∘ f = R ∘ π := funext fun i => hg (π i)
  have perm : admissible A (C ∘ f) 5 := by
    rw [rows]
    exact admissible_permute ok π
  have hp (i j : Fin 4) (hne : i ≠ j) : p (f i) (f j) :=
    pair _ _ fun z hz => no_pair_miss perm hne (five z hz)
  have hq : q (f 0) (f 1) (f 2) :=
    triple _ _ _ fun z hz => no_triple_miss perm (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) (four z hz)
  obtain ⟨t, ⟨iso⟩⟩ := finish f sorted
    (hp 0 1 (by decide)) (hp 0 2 (by decide)) (hp 0 3 (by decide))
    (hp 1 2 (by decide)) (hp 1 3 (by decide)) (hp 2 3 (by decide)) hq perm
  rw [rows] at iso
  exact ⟨t, ⟨iso.trans (permuteIso A R π)⟩⟩

end RamseyDirect

namespace RamseyDirect
open RamseyRoot RamseyMask SimpleGraph Finset
open RamseyFour (links links_eq rowAt avoid3 after allowed admits findFour findFour_sound)

def accept (seed : Nat) (rs cuts : List Nat) (u v w z : Nat) : Bool :=
  (cuts.any fun m => m.testBit u && m.testBit v && m.testBit w && m.testBit z) ||
  records.contains (seed, [rowAt rs u, rowAt rs v, rowAt rs w, rowAt rs z])

def test (i : Nat) (a rs cols F H K : List Nat) : Bool :=
  graphOK 12 a && (checkCover 12 a rs cols &&
    (finish a rs 12 0 0 && (F.all (independentOK 12 a 4) &&
    (H.all (independentOK 12 a 3) && (K.all (independentOK 12 a 2) &&
    findFour rs.length (links rs.length (F.map (avoid 12 rs.length cols)))
      (H.map (avoid 12 rs.length cols)) (accept i rs (K.map (avoid 12 rs.length cols))))))))

theorem certified (i : Fin 12) (a rs cols F H K : List Nat)
    (eq : A i = graph 12 a)
    (ok : test i.val a rs cols F H K = true) (R : Fin 4 → Finset (Fin 12))
    (valid : admissible (A i) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A i) R) := by
  simp only [test, Bool.and_eq_true] at ok
  obtain ⟨gr, co, cv, sf, sh, sk, check⟩ := ok
  let C := fun u : Fin rs.length => maskSet 12 (rs.get u)
  let D := avoid 12 rs.length cols
  let N := links rs.length (F.map D)
  let P := fun u v : Fin rs.length => u ≤ v → (N u.val).testBit v.val = true
  let Q := fun u v w : Fin rs.length => admits (H.map D) u.val v.val w.val = true
  refine reduce_four _ Ramsey17.representatives C ?_ F H ?_ ?_ P Q ?_ ?_ ?_ R valid
  · rw [eq]
    exact complete_rows gr cv
  · rw [eq]
    exact fun z hz => independent (List.all_eq_true.mp sf z hz)
  · rw [eq]
    exact fun z hz => independent (List.all_eq_true.mp sh z hz)
  · intro u v safe le
    unfold N
    rw [links_eq u.isLt]
    apply allowed v.isLt le
    intro m hm badPair
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    exact safe z hz ⟨avoid_sound co z u badPair.1, avoid_sound co z v badPair.2⟩
  · intro u v w safe
    apply List.all_eq_true.mpr
    intro m hm
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    apply avoid3
    rintro ⟨hu, hv, hw⟩
    exact safe z hz ⟨avoid_sound co z u hu, avoid_sound co z v hv, avoid_sound co z w hw⟩
  · intro f mono p01 p02 p03 p12 p13 p23 pass perm
    have hit := findFour_sound check (f 0).isLt (p01 (mono (by decide)))
      (p02 (mono (by decide))) (p03 (mono (by decide))) (p12 (mono (by decide)))
      (p13 (mono (by decide))) (p23 (mono (by decide))) pass
    let r := [rowAt rs (f 0).val, rowAt rs (f 1).val, rowAt rs (f 2).val, rowAt rs (f 3).val]
    rw [accept, Bool.or_eq_true] at hit
    rcases hit with bad | good
    · obtain ⟨m, hm, bits⟩ := List.any_eq_true.mp bad
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
      simp only [Bool.and_eq_true] at bits
      have pair : (A i)ᶜ.IsNClique 2 (maskSet 12 z) := by
        rw [eq]
        exact independent (List.all_eq_true.mp sk z hz)
      exfalso
      apply no_quad_miss _ _ perm pair
      intro j
      fin_cases j
      · exact avoid_sound co z (f 0) bits.1.1.1
      · exact avoid_sound co z (f 1) bits.1.1.2
      · exact avoid_sound co z (f 2) bits.1.2
      · exact avoid_sound co z (f 3) bits.2
    have mem : (i.val, r) ∈ records := by simpa only [List.contains_iff_mem] using good
    have he : C ∘ f = fun j : Fin 4 => maskSet 12 (r[j.val]?.getD 0) := by
      have aux (u : Fin rs.length) : maskSet 12 (rs.get u) = maskSet 12 (rowAt rs u.val) := by
        simp [rowAt]
      funext j
      fin_cases j <;> exact aux _
    rw [he]
    exact record_sound i r mem

end RamseyDirect

namespace RamseyDirect
open SimpleGraph RamseyMask RamseyRoot

private def rs0 : List Nat := [3168, 96, 112, 224, 240, 1120, 1136, 2144, 2272, 3072, 3076, 3080, 3084, 3104, 3112, 3136, 3140, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 128, 129, 130, 144, 145, 146, 160, 161, 176, 177, 192, 194, 208, 210, 256, 257, 258, 260, 262, 264, 265, 268, 320, 322, 324, 326, 384, 385, 386, 448, 450, 512, 513, 514, 516, 518, 520, 521, 524, 528, 529, 530, 544, 545, 552, 553, 560, 561, 1024, 1026, 1028, 1030, 1032, 1036, 1040, 1042, 1056, 1064, 1072, 1088, 1090, 1092, 1094, 1104, 1106, 1536, 1538, 1540, 1542, 1544, 1548, 1552, 1554, 1568, 1576, 1584, 2048, 2049, 2052, 2056, 2057, 2060, 2080, 2081, 2088, 2089, 2112, 2116, 2176, 2177, 2208, 2209, 2240, 2304, 2305, 2308, 2312, 2313, 2316, 2368, 2372, 2432, 2433, 2496]
private def cols0 : List Nat := [5774646431149652584103190629615870698323968, 5624608424610606732091665349607424, 1785974995340007607970342104689977095951360, 609854479480576775946541093449610414807040, 49357620340603280481356843210244180, 4163214775509277788427917445001556025855, 13246767191313414203458873554817526374957567, 19523700802088844341213405515676140114542872, 22289856162789153110707251450437581236338688, 83036185226832587353743680667123712, 83076749427072232235142872542871137, 22300745115453873404978476216160420238589825]
private def F0 : List Nat := [177, 210, 240, 326, 450, 553, 561, 1094, 1106, 1136, 1542, 1548, 1554, 1576, 1584, 2089, 2209, 2272, 2313, 2316, 2372, 2433, 2496, 3084, 3112, 3140, 3168]
private def H0 : List Nat := [385, 521, 262, 530]
private def K0 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass0 : test 0 a0 rs0 cols0 F0 H0 K0 = true := by decide +kernel

theorem ext0 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 0) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 0) R) :=
  certified 0 a0 rs0 cols0 F0 H0 K0 rfl pass0 R ok

private def rs1 : List Nat := [1545, 1548, 2569, 2572, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 130, 132, 134, 136, 140, 160, 168, 192, 194, 196, 198, 224, 256, 257, 258, 264, 265, 272, 273, 274, 288, 289, 296, 297, 304, 305, 384, 386, 392, 416, 424, 512, 513, 514, 516, 518, 520, 521, 524, 528, 529, 530, 576, 578, 580, 582, 592, 594, 1024, 1025, 1026, 1028, 1030, 1032, 1033, 1036, 1040, 1041, 1042, 1152, 1154, 1156, 1158, 1160, 1164, 1280, 1281, 1282, 1288, 1289, 1296, 1297, 1298, 1408, 1410, 1416, 1536, 1537, 1538, 1540, 1542, 1544, 1552, 1553, 1554, 2048, 2049, 2052, 2056, 2057, 2060, 2064, 2065, 2080, 2081, 2088, 2089, 2096, 2097, 2112, 2116, 2128, 2144, 2160, 2176, 2180, 2184, 2188, 2208, 2216, 2240, 2244, 2272, 2560, 2561, 2564, 2568, 2576, 2577, 2624, 2628, 2640]
private def cols1 : List Nat := [379113121070780009429772243655329695460041765, 22417298176191619448141729922826560, 1474855919594463173465177765713196307808520586, 90161345874046137019468507370573935382236687, 3389727399906604863274933108821358162694664192, 6637537215335859388989603662423842038448128, 5005144598001965829513455008131602453918384128, 11128594527853398937830223731200834974777344, 81090024333351855365603400351744, 5697840398266031457892542262157265194486595599, 41538374867976389573340313340084227, 5708990770782301149364865256769736574897225740]
private def F1 : List Nat := [198, 297, 305, 424, 582, 594, 1158, 1164, 1289, 1297, 1298, 1410, 1416, 1542, 1545, 1548, 1553, 1554, 2089, 2097, 2160, 2188, 2216, 2244, 2272, 2569, 2572, 2577, 2628, 2640]
private def H1 : List Nat := [82, 416]
private def K1 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass1 : test 1 a1 rs1 cols1 F1 H1 K1 = true := by decide +kernel

theorem ext1 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 1) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 1) R) :=
  certified 1 a1 rs1 cols1 F1 H1 K1 rfl pass1 R ok

private def rs2 : List Nat := [1545, 1548, 2188, 2216, 2244, 2272, 2569, 2572, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 130, 132, 134, 136, 140, 160, 168, 192, 194, 196, 198, 224, 256, 257, 258, 264, 265, 272, 273, 274, 288, 289, 296, 297, 304, 305, 384, 386, 392, 416, 424, 512, 513, 514, 516, 518, 520, 521, 524, 528, 529, 530, 576, 578, 580, 582, 592, 594, 1024, 1025, 1026, 1028, 1030, 1032, 1033, 1036, 1152, 1154, 1156, 1158, 1160, 1164, 1280, 1281, 1282, 1288, 1289, 1408, 1410, 1416, 1536, 1537, 1538, 1540, 1542, 1544, 2048, 2049, 2052, 2056, 2057, 2060, 2064, 2065, 2080, 2081, 2088, 2089, 2096, 2097, 2112, 2116, 2128, 2144, 2160, 2176, 2180, 2184, 2208, 2240, 2560, 2561, 2564, 2568, 2576, 2577, 2624, 2628, 2640]
private def cols2 : List Nat := [740468576874744419944478752819639689036353, 411048186450411199676457096057856, 2876109147729141773102392908151214894520470, 176950891836171667582889430192373161320655, 6620975283738628550577838065658114838298624, 5975876762050035535636095651312135831592, 9768124357184526978285810434824154445250608, 21097506766923283360435156876045085311036, 20203181441174299504132382261248, 11128594529060163318971924783127593698197699, 1298074209798003628674107383480323, 11150372597967237356134152229191556670685436]
private def F2 : List Nat := [198, 297, 305, 424, 582, 594, 1158, 1164, 1289, 1410, 1416, 1542, 1545, 1548, 2089, 2097, 2160, 2188, 2216, 2244, 2272, 2569, 2572, 2577, 2628, 2640]
private def H2 : List Nat := [82, 1282, 416, 529]
private def K2 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass2 : test 2 a2 rs2 cols2 F2 H2 K2 = true := by decide +kernel

theorem ext2 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 2) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 2) R) :=
  certified 2 a2 rs2 cols2 F2 H2 K2 rfl pass2 R ok

private def rs3 : List Nat := [0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 130, 132, 134, 136, 140, 160, 168, 192, 194, 196, 198, 224, 256, 257, 258, 260, 262, 264, 265, 268, 272, 273, 274, 384, 386, 388, 390, 392, 396, 512, 513, 514, 516, 518, 520, 521, 524, 528, 529, 530, 576, 578, 580, 582, 592, 594, 768, 769, 770, 772, 774, 776, 777, 780, 784, 785, 786, 1024, 1025, 1028, 1032, 1033, 1036, 1040, 1041, 1056, 1057, 1064, 1065, 1072, 1073, 1088, 1092, 1104, 1120, 1136, 1152, 1156, 1160, 1164, 1184, 1192, 1216, 1220, 1248, 1536, 1537, 1540, 1544, 1545, 1548, 1552, 1553, 1600, 1604, 1616, 2048, 2049, 2050, 2056, 2057, 2064, 2065, 2066, 2080, 2081, 2088, 2089, 2096, 2097, 2112, 2114, 2128, 2130, 2144, 2160, 2176, 2178, 2184, 2208, 2216, 2240, 2242, 2272, 2304, 2305, 2306, 2312, 2313, 2320, 2321, 2322, 2432, 2434, 2440]
private def cols3 : List Nat := [117034368405692173357968478277057823903339074114, 919516348223105618060278484096459819888896377876, 1423389399631408136603646305829912728, 1495867102143143715713987377485380473542362030304, 319707382635075663631201411384121658605815564032, 851695458426897669772311173536171373002618880, 1254329809785990318733632604156212246027829248, 2559049537835489025159548225794308742827149885440, 2921576026969099876526321046147343006861375832064, 5314315834720067484321851229335453696, 5316911983129992085058311207723728896, 2923003274656488924424230001940950811070743707648]
private def F3 : List Nat := [198, 390, 396, 582, 594, 774, 777, 780, 785, 786, 1065, 1073, 1136, 1164, 1192, 1220, 1248, 1545, 1548, 1553, 1604, 1616, 2089, 2097, 2130, 2160, 2216, 2242, 2272, 2313, 2321, 2322, 2434, 2440]
private def H3 : List Nat := []
private def K3 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass3 : test 3 a3 rs3 cols3 F3 H3 K3 = true := by decide +kernel

theorem ext3 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 3) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 3) R) :=
  certified 3 a3 rs3 cols3 F3 H3 K3 rfl pass3 R ok

private def rs4 : List Nat := [768, 769, 1065, 1192, 1569, 1696, 1792, 1793, 2176, 2184, 2208, 2216, 2308, 2316, 2320, 2321, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 130, 132, 134, 136, 140, 160, 168, 192, 194, 196, 198, 224, 256, 257, 258, 260, 262, 264, 265, 268, 272, 273, 274, 512, 513, 514, 528, 529, 530, 544, 545, 560, 561, 576, 578, 592, 594, 608, 624, 640, 642, 672, 704, 706, 736, 770, 784, 785, 786, 1024, 1025, 1026, 1028, 1030, 1032, 1033, 1036, 1056, 1057, 1064, 1152, 1154, 1156, 1158, 1160, 1164, 1184, 1280, 1281, 1282, 1284, 1286, 1288, 1289, 1292, 1536, 1537, 1538, 1568, 1664, 1666, 1794, 2048, 2049, 2052, 2056, 2057, 2060, 2064, 2065, 2080, 2081, 2088, 2089, 2096, 2097, 2112, 2116, 2128, 2144, 2160, 2180, 2188, 2240, 2244, 2272, 2304, 2305, 2312, 2313]
private def cols4 : List Nat := [3568351006967213606563462430684364430628782230, 16628381446435979190959251591187922944, 123351762613575204514736073105840223406272512, 4304110348664774100638557770345606389629463052, 7234403120739153901319118421422109085450240, 187111746993107225986099286070944540854848572, 323012356234966994703461183877049518932361216, 345661558553236600060539464474307765752303400, 5352178858446677984934834609861034578517487811, 21101494435561419524025209484329615603, 21267647930082773887890152414687265020, 5708990749556191591674489911337067581045538560]
private def F4 : List Nat := [198, 561, 594, 624, 706, 736, 785, 786, 1065, 1158, 1164, 1192, 1286, 1289, 1292, 1569, 1666, 1696, 1793, 1794, 2089, 2097, 2160, 2188, 2216, 2244, 2272, 2313, 2316, 2321]
private def H4 : List Nat := [70, 82, 2128]
private def K4 : List Nat := [12, 17]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass4 : test 4 a4 rs4 cols4 F4 H4 K4 = true := by decide +kernel

theorem ext4 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 4) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 4) R) :=
  certified 4 a4 rs4 cols4 F4 H4 K4 rfl pass4 R ok

private def rs5 : List Nat := [1298, 1793, 2089, 2160, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 130, 132, 134, 136, 140, 160, 168, 192, 194, 196, 198, 224, 256, 257, 258, 260, 262, 264, 265, 268, 272, 273, 274, 512, 513, 516, 520, 521, 524, 544, 545, 552, 553, 640, 644, 648, 652, 672, 680, 768, 769, 772, 776, 777, 780, 1024, 1025, 1026, 1040, 1041, 1042, 1056, 1057, 1072, 1073, 1088, 1090, 1104, 1106, 1120, 1136, 1152, 1154, 1184, 1216, 1218, 1248, 1280, 1281, 1282, 1296, 1297, 1536, 1537, 1568, 1569, 1664, 1696, 1792, 2048, 2049, 2050, 2052, 2054, 2056, 2057, 2060, 2064, 2065, 2066, 2080, 2081, 2088, 2096, 2097, 2112, 2114, 2116, 2118, 2128, 2130, 2144, 2304, 2305, 2306, 2308, 2310, 2312, 2313, 2316, 2320, 2321, 2322]
private def cols5 : List Nat := [3146955630585769330465107911289122573329446, 5685863817069109838778229899190422802022721, 828077238555744063021190257087269304273280, 1219577465340938631724869623784747550772740, 9758650783108873090083074042689242304901129, 2763465226434370601048822202179015114764, 5401982575010984586333377580445372252168, 243544895689351075444723665600512, 11144928081724007255123944903374627871391747, 643966504953719458816083135299586, 649037107279074521703354879442947, 11150372598616274463451005682757868711837708]
private def F5 : List Nat := [198, 553, 652, 680, 777, 780, 1073, 1106, 1136, 1218, 1248, 1297, 1298, 1569, 1696, 1793, 2089, 2097, 2118, 2130, 2160, 2310, 2313, 2316, 2321, 2322]
private def H5 : List Nat := [262, 1664, 2060]
private def K5 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass5 : test 5 a5 rs5 cols5 F5 H5 K5 = true := by decide +kernel

theorem ext5 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 5) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 5) R) :=
  certified 5 a5 rs5 cols5 F5 H5 K5 rfl pass5 R ok

private def rs6 : List Nat := [2306, 2312, 2313, 2322, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 130, 132, 134, 136, 140, 160, 168, 192, 194, 196, 198, 224, 256, 257, 258, 260, 262, 264, 265, 268, 272, 273, 274, 512, 513, 516, 520, 521, 524, 544, 545, 552, 553, 640, 644, 648, 652, 672, 680, 768, 769, 772, 776, 777, 780, 1024, 1025, 1026, 1028, 1030, 1040, 1041, 1042, 1088, 1090, 1092, 1094, 1104, 1106, 1280, 1281, 1282, 1284, 1286, 1296, 1297, 1298, 1536, 1537, 1540, 1792, 1793, 1796, 2048, 2049, 2050, 2056, 2057, 2064, 2065, 2066, 2080, 2081, 2088, 2089, 2096, 2097, 2112, 2114, 2128, 2130, 2144, 2160, 2176, 2178, 2184, 2208, 2216, 2240, 2242, 2272, 2304, 2305, 2320, 2321]
private def cols6 : List Nat := [27222699226380968434019345640050805515300, 703495255500219920009016833517530661193, 5719399966414712408037713250688, 212707876495653025920242067141787258374, 32674544865280511949030545258381066137608, 1624480168200211044210119709653039284224, 2392444238913984755355825509987279437824, 2711625111401228381304838845691263451136, 40833884039544007209400089742738410438671, 9982748514576229392544444710912, 10141204764046903349016463933440, 43556142955738918521486114539292705423375]
private def F6 : List Nat := [198, 553, 652, 680, 777, 780, 1094, 1106, 1286, 1297, 1298, 1793, 1796, 2089, 2097, 2130, 2160, 2216, 2242, 2272, 2313, 2321, 2322]
private def H6 : List Nat := [224, 1540]
private def K6 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass6 : test 6 a6 rs6 cols6 F6 H6 K6 = true := by decide +kernel

theorem ext6 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 6) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 6) R) :=
  certified 6 a6 rs6 cols6 F6 H6 K6 rfl pass6 R ok

private def rs7 : List Nat := [0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 130, 132, 134, 136, 140, 160, 168, 192, 194, 196, 198, 224, 256, 257, 258, 260, 262, 264, 265, 268, 272, 273, 274, 512, 513, 516, 520, 521, 524, 544, 545, 552, 553, 640, 644, 648, 652, 672, 680, 768, 769, 772, 776, 777, 780, 1024, 1025, 1026, 1028, 1030, 1040, 1041, 1042, 1088, 1090, 1092, 1094, 1104, 1106, 1280, 1281, 1282, 1284, 1286, 1296, 1297, 1298, 1536, 1537, 1540, 1792, 1793, 1796, 2048, 2049, 2050, 2056, 2057, 2064, 2065, 2066, 2080, 2081, 2088, 2089, 2096, 2097, 2112, 2114, 2128, 2130, 2144, 2160, 2176, 2178, 2184, 2208, 2216, 2240, 2242, 2272]
private def cols7 : List Nat := [6867044118209809336065344334287426, 43968453468763745000563552094845666324, 357462497900919525502357078168, 13294242280978314120015129196361703648, 464852554401216034161434058207364864, 101530010512513190263132481853314955264, 149527764932124047209739094374204964864, 169476569462576773831552427855703965696, 564461974612196053182889066496, 623921782161014337034027794432, 633825297752931459313528995840, 170141182826643931617572602967532503040]
private def F7 : List Nat := [198, 553, 652, 680, 777, 780, 1094, 1106, 1286, 1297, 1298, 1793, 1796, 2089, 2097, 2130, 2160, 2216, 2242, 2272]
private def H7 : List Nat := []
private def K7 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass7 : test 7 a7 rs7 cols7 F7 H7 K7 = true := by decide +kernel

theorem ext7 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 7) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 7) R) :=
  certified 7 a7 rs7 cols7 F7 H7 K7 rfl pass7 R ok

private def rs8 : List Nat := [0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 130, 132, 134, 136, 140, 160, 168, 192, 194, 196, 198, 224, 256, 257, 258, 260, 262, 264, 265, 268, 272, 273, 274, 512, 513, 514, 516, 518, 520, 521, 524, 640, 642, 644, 646, 648, 652, 768, 769, 770, 772, 774, 776, 777, 780, 1024, 1025, 1026, 1040, 1041, 1042, 1056, 1057, 1072, 1073, 1088, 1090, 1104, 1106, 1120, 1136, 1152, 1154, 1184, 1216, 1218, 1248, 1280, 1281, 1282, 1296, 1297, 1298, 1536, 1537, 1538, 1664, 1666, 1792, 1793, 1794, 2048, 2049, 2052, 2056, 2057, 2060, 2064, 2065, 2080, 2081, 2088, 2089, 2096, 2097, 2112, 2116, 2128, 2144, 2160, 2176, 2180, 2184, 2188, 2208, 2216, 2240, 2244, 2272, 2304, 2305, 2308, 2312, 2313, 2316, 2320, 2321]
private def cols8 : List Nat := [6359198641362107624698234922843139181990466, 94165480776996466458458313720852, 1579766211183773922145297691555189596094616, 2442887619672435150985040074636331405304032, 8362834643565144608762272599304512416614144, 25927879747411389792032011267069194663936, 38194037230892590596946261175562049290240, 43471072389371444688003310544157281353728, 11106816456442032236452260671631167382880256, 161625451531460431369314527870976, 162259276826852180150143187681280, 11150372599103052293938645772932602742702080]
private def F8 : List Nat := [198, 646, 652, 774, 777, 780, 1073, 1106, 1136, 1218, 1248, 1297, 1298, 1666, 1793, 1794, 2089, 2097, 2160, 2188, 2216, 2244, 2272, 2313, 2316, 2321]
private def H8 : List Nat := []
private def K8 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass8 : test 8 a8 rs8 cols8 F8 H8 K8 = true := by decide +kernel

theorem ext8 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 8) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 8) R) :=
  certified 8 a8 rs8 cols8 F8 H8 K8 rfl pass8 R ok

private def rs9 : List Nat := [2188, 2216, 2244, 2272, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 130, 132, 134, 136, 140, 160, 168, 192, 194, 196, 198, 224, 256, 257, 258, 260, 262, 264, 265, 268, 272, 273, 274, 512, 513, 514, 516, 518, 520, 521, 524, 640, 642, 644, 646, 648, 652, 768, 769, 770, 772, 774, 776, 777, 780, 1024, 1025, 1026, 1040, 1041, 1042, 1056, 1057, 1072, 1073, 1088, 1090, 1104, 1106, 1120, 1136, 1152, 1154, 1184, 1216, 1218, 1248, 1536, 1537, 1538, 1664, 1666, 2048, 2049, 2052, 2056, 2057, 2060, 2064, 2065, 2080, 2081, 2088, 2089, 2096, 2097, 2112, 2116, 2128, 2144, 2160, 2176, 2180, 2184, 2208, 2240, 2304, 2305, 2308, 2312, 2313, 2316, 2320, 2321]
private def cols9 : List Nat := [12420361652356156583723944279872590128160, 3214080561263393160243017957696, 3068024550312745404545201137033754446213, 4774602821703727904246010929697247333891, 16335278428319474081688713986853190529024, 23343268692782811973029870254925250570, 45110675248037061288978639574316089356, 82412139697597029899950270842752991247, 21693000891209827083421498136943917006848, 4912146113663311786557631889408, 5070602363133985743029651111936, 21778071477869459260743057269646352711695]
private def F9 : List Nat := [198, 646, 652, 774, 777, 780, 1073, 1106, 1136, 1218, 1248, 1666, 2089, 2097, 2160, 2188, 2216, 2244, 2272, 2313, 2316, 2321]
private def H9 : List Nat := [273, 1538]
private def K9 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass9 : test 9 a9 rs9 cols9 F9 H9 K9 = true := by decide +kernel

theorem ext9 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 9) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 9) R) :=
  certified 9 a9 rs9 cols9 F9 H9 K9 rfl pass9 R ok

private def rs10 : List Nat := [0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 130, 132, 134, 136, 140, 160, 168, 192, 194, 196, 198, 224, 256, 257, 258, 260, 262, 264, 265, 268, 272, 273, 274, 512, 513, 514, 516, 518, 520, 521, 524, 640, 642, 644, 646, 648, 652, 768, 769, 770, 772, 774, 776, 777, 780, 1024, 1025, 1026, 1040, 1041, 1042, 1056, 1057, 1072, 1073, 1088, 1090, 1104, 1106, 1120, 1136, 1152, 1154, 1184, 1216, 1218, 1248, 1536, 1537, 1538, 1664, 1666, 2048, 2049, 2052, 2056, 2057, 2060, 2064, 2065, 2080, 2081, 2088, 2089, 2096, 2097, 2112, 2116, 2128, 2144, 2160, 2304, 2305, 2308, 2312, 2313, 2316, 2320, 2321]
private def cols10 : List Nat := [24261864656943631387417673138431939138, 200880035078962072515188622356, 5991921983604594545768034390431498392, 9305587273263791658797647495103013088, 32009272905989720665112171329748043520, 129726297514009875410559830652483584, 160961211432484584753550852834066432, 247433265361244639569085726720, 42369142365644195800769282119479328768, 307009132103956986659851993088, 316912647695874108939353194496, 42535295548204657875864475554795225088]
private def F10 : List Nat := [198, 646, 652, 774, 777, 780, 1073, 1106, 1136, 1218, 1248, 1666, 2089, 2097, 2160, 2313, 2316, 2321]
private def H10 : List Nat := [2116]
private def K10 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass10 : test 10 a10 rs10 cols10 F10 H10 K10 = true := by decide +kernel

theorem ext10 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 10) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 10) R) :=
  certified 10 a10 rs10 cols10 F10 H10 K10 rfl pass10 R ok

private def rs11 : List Nat := [0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 129, 130, 132, 134, 136, 137, 140, 256, 257, 258, 272, 273, 274, 288, 289, 304, 305, 320, 322, 336, 338, 352, 368, 384, 385, 386, 512, 513, 514, 516, 518, 520, 521, 524, 528, 529, 530, 640, 641, 642, 644, 646, 648, 649, 652, 1024, 1025, 1026, 1028, 1030, 1032, 1033, 1036, 1040, 1041, 1042, 1056, 1057, 1064, 1065, 1072, 1073, 1088, 1090, 1092, 1094, 1104, 1106, 1120, 1136, 1536, 1537, 1538, 1540, 1542, 1544, 1545, 1548, 1552, 1553, 1554, 2048, 2049, 2050, 2052, 2054, 2056, 2057, 2060, 2080, 2081, 2088, 2089, 2112, 2114, 2116, 2118, 2144, 2176, 2177, 2178, 2180, 2182, 2184, 2185, 2188, 2304, 2305, 2306, 2336, 2337, 2368, 2370, 2400, 2432, 2433, 2434]
private def cols11 : List Nat := [2886998562391762077243653100263574048166466, 5945845517269179670375611086711325363274772, 3240682529180097821159242382707846021272, 4764487961216734538339626492300676325600, 142031572932296055204368445703936, 827577973251371372420417940960308050917376, 1219592606078657037926269045591570328190976, 9761999274579950081185676240899658162896896, 11144928081394576555352445147108863499042816, 162180048669060277791819661574144, 162259276826852180150143187681280, 11150372599103052293938645772932602742702080]
private def F11 : List Nat := [305, 338, 368, 646, 649, 652, 1065, 1073, 1094, 1106, 1136, 1542, 1545, 1548, 1553, 1554, 2089, 2118, 2182, 2185, 2188, 2337, 2370, 2400, 2433, 2434]
private def H11 : List Nat := []
private def K11 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass11 : test 11 a11 rs11 cols11 F11 H11 K11 = true := by decide +kernel

theorem ext11 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 11) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 11) R) :=
  certified 11 a11 rs11 cols11 F11 H11 K11 rfl pass11 R ok


theorem extensions (i : Fin 12) (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A i) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A i) R) := by
  fin_cases i
  · exact ext0 R ok
  · exact ext1 R ok
  · exact ext2 R ok
  · exact ext3 R ok
  · exact ext4 R ok
  · exact ext5 R ok
  · exact ext6 R ok
  · exact ext7 R ok
  · exact ext8 R ok
  · exact ext9 R ok
  · exact ext10 R ok
  · exact ext11 R ok


end RamseyDirect

namespace RamseyDirect12
open RamseyGrow RamseyMask SimpleGraph

theorem cover7 : Covers 3 A7 := by
  intro G tri small
  obtain ⟨⟨a, ha⟩, iso⟩ := RamseyTiny.base7 G tri small
  change Nonempty (graph 7 a ≃g G) at iso
  simp only [RamseyTiny.v7, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, iso⟩
  · exact ⟨1, iso⟩
  · exact ⟨2, iso⟩
  · exact ⟨3, iso⟩
  · exact ⟨4, iso⟩
  · exact ⟨5, iso⟩
  · exact ⟨6, iso⟩
  · exact ⟨7, iso⟩
  · exact ⟨8, iso⟩

theorem cover8 : Covers 3 (fun i : Fin 3 => graph 8 (v8[i.val]?.getD [])) := by
  intro G tri small
  obtain ⟨⟨a, ha⟩, iso⟩ := RamseyTiny.base8 G tri small
  change Nonempty (graph 8 a ≃g G) at iso
  simp only [RamseyTiny.v8, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨0, iso⟩
  · exact ⟨1, iso⟩
  · exact ⟨2, iso⟩

theorem cover12 : Covers 4 RamseyDirect.A :=
  direct (h8 cover8) A7 RamseyDirect.A cover7 extensions

theorem cover17 : Covers 5 Ramsey17.representatives :=
  RamseyDirect.direct RamseyDirect.A Ramsey17.representatives cover12 RamseyDirect.extensions

end RamseyDirect12

namespace RamseyRoot
open SimpleGraph Finset RamseyMask

theorem reduce_wide {m : ℕ} {J V : Type} (A : SimpleGraph (Fin 17))
    (B : J → SimpleGraph V) (C : Fin m → Finset (Fin 17))
    (cover : ∀ S : Finset (Fin 17), Aᶜ.IsClique S → 3 ≤ S.card → ∃ u, S ⊆ C u)
    (F H : List Nat)
    (five : ∀ z ∈ F, Aᶜ.IsNClique 5 (maskSet 17 z))
    (four : ∀ z ∈ H, Aᶜ.IsNClique 4 (maskSet 17 z))
    (p : Fin m → Fin m → Prop) (q : Fin m → Fin m → Fin m → Prop)
    (pair : ∀ u v, (∀ z ∈ F, ¬ (Disjoint (maskSet 17 z) (C u) ∧
      Disjoint (maskSet 17 z) (C v))) → p u v)
    (triple : ∀ u v w, (∀ z ∈ H, ¬ (Disjoint (maskSet 17 z) (C u) ∧
      Disjoint (maskSet 17 z) (C v) ∧ Disjoint (maskSet 17 z) (C w))) → q u v w)
    (finish : ∀ f : Fin 4 → Fin m, Monotone f →
      p (f 0) (f 1) → p (f 0) (f 2) → p (f 0) (f 3) →
      p (f 1) (f 2) → p (f 1) (f 3) → p (f 2) (f 3) →
      q (f 0) (f 1) (f 2) → ∀ R : Fin 4 → Finset (Fin 17), admissible A R 6 →
      (∀ j, R j ⊆ C (f j)) → ∃ t, Nonempty (B t ≃g build A R))
    (R : Fin 4 → Finset (Fin 17)) (ok : admissible A R 6)
    (large : ∀ i, 3 ≤ (R i).card) :
    ∃ t, Nonempty (B t ≃g build A R) := by
  choose g hg using fun i => cover (R i) (ok.1 i) (large i)
  let π := Tuple.sort g
  let f := g ∘ π
  have sorted : Monotone f := Tuple.monotone_sort g
  have rows (j) : (R ∘ π) j ⊆ C (f j) := hg (π j)
  have perm := admissible_permute ok π
  have hp (i j : Fin 4) (hne : i ≠ j) : p (f i) (f j) :=
    pair _ _ fun z hz h => no_pair_miss perm hne (five z hz)
      ⟨Finset.disjoint_of_subset_right (rows _) h.1, Finset.disjoint_of_subset_right (rows _) h.2⟩
  have hq : q (f 0) (f 1) (f 2) :=
    triple _ _ _ fun z hz h => no_triple_miss perm (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) (four z hz)
      ⟨Finset.disjoint_of_subset_right (rows _) h.1, Finset.disjoint_of_subset_right (rows _) h.2.1,
        Finset.disjoint_of_subset_right (rows _) h.2.2⟩
  obtain ⟨t, ⟨iso⟩⟩ := finish f sorted
    (hp 0 1 (by decide)) (hp 0 2 (by decide)) (hp 0 3 (by decide))
    (hp 1 2 (by decide)) (hp 1 3 (by decide)) (hp 2 3 (by decide)) hq (R ∘ π) perm rows
  exact ⟨t, ⟨iso.trans (permuteIso A R π)⟩⟩

end RamseyRoot

namespace RamseyFour
open RamseyRoot RamseyMask SimpleGraph Finset

def full : List (List Nat) := [
  [1101,8756,34962,69898], [4371,8748,17482,34964],
  [8748,17482,34964,69906], [8756,17484,34962,69898]]

def wideAccept (seed : Nat) (rs : List Nat) (u v w z : Nat) : Bool :=
  seed == 4 && full.contains [rowAt rs u, rowAt rs v, rowAt rs w, rowAt rs z]

def Close : Prop :=
  ∀ r ∈ full, ∀ R : Fin 4 → Finset (Fin 17), admissible (Ramsey17.representatives 4) R 6 →
    (∀ j, R j ⊆ maskSet 17 (r[j.val]?.getD 0)) →
    ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives 4) R)

def wideTest (i : Nat) (a rs cols F H : List Nat) : Bool :=
  graphOK 17 a && (checkCover 17 a rs cols &&
    (true && (F.all (independentOK 17 a 5) &&
    (H.all (independentOK 17 a 4) &&
    findFour rs.length (links rs.length (F.map (avoid 17 rs.length cols)))
      (H.map (avoid 17 rs.length cols)) (wideAccept i rs)))))

theorem wide (close : Close) (i : Fin 7) (a rs cols F H : List Nat)
    (eq : Ramsey17.representatives i = graph 17 a)
    (ok : wideTest i.val a rs cols F H = true) (R : Fin 4 → Finset (Fin 17))
    (valid : admissible (Ramsey17.representatives i) R 6) (large : ∀ j, 3 ≤ (R j).card) :
    ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives i) R) := by
  simp only [wideTest, Bool.and_eq_true] at ok
  obtain ⟨gr, co, _, sf, sh, check⟩ := ok
  let C := fun u : Fin rs.length => maskSet 17 (rs.get u)
  let D := avoid 17 rs.length cols
  let N := links rs.length (F.map D)
  let P := fun u v : Fin rs.length => u ≤ v → (N u.val).testBit v.val = true
  let Q := fun u v w : Fin rs.length => admits (H.map D) u.val v.val w.val = true
  refine reduce_wide _ B C ?_ F H ?_ ?_ P Q ?_ ?_ ?_ R valid large
  · rw [eq]
    intro S ind _
    obtain ⟨r, hr, sub⟩ := cover_of_check _ a rs cols (adj_iff gr) co S ind
    obtain ⟨u, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨u, sub⟩
  · rw [eq]
    exact fun z hz => independent (List.all_eq_true.mp sf z hz)
  · rw [eq]
    exact fun z hz => independent (List.all_eq_true.mp sh z hz)
  · intro u v safe le
    unfold N
    rw [links_eq u.isLt]
    apply allowed v.isLt le
    intro m hm badPair
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    exact safe z hz ⟨avoid_sound co z u badPair.1, avoid_sound co z v badPair.2⟩
  · intro u v w safe
    apply List.all_eq_true.mpr
    intro m hm
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    apply avoid3
    rintro ⟨hu, hv, hw⟩
    exact safe z hz ⟨avoid_sound co z u hu, avoid_sound co z v hv, avoid_sound co z w hw⟩
  · intro f mono p01 p02 p03 p12 p13 p23 pass U ok sub
    have hit := findFour_sound check (f 0).isLt (p01 (mono (by decide)))
      (p02 (mono (by decide))) (p03 (mono (by decide))) (p12 (mono (by decide)))
      (p13 (mono (by decide))) (p23 (mono (by decide))) pass
    let r := [rowAt rs (f 0).val, rowAt rs (f 1).val, rowAt rs (f 2).val, rowAt rs (f 3).val]
    have mem : i.val = 4 ∧ r ∈ full := by
      simpa only [wideAccept, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] using hit
    have he : C ∘ f = fun j : Fin 4 => maskSet 17 (r[j.val]?.getD 0) := by
      have aux (u : Fin rs.length) : maskSet 17 (rs.get u) = maskSet 17 (rowAt rs u.val) := by
        simp [rowAt]
      funext j
      fin_cases j <;> exact aux _
    have id : i = 4 := Fin.ext mem.1
    subst i
    apply close r mem.2 U ok
    intro j
    exact (sub j).trans (le_of_eq (congrFun he j))

end RamseyFour

namespace RamseyFour
open RamseyRoot RamseyMask SimpleGraph Finset

def masks (r : List Nat) (i : Fin 4) := maskSet 17 (r[i.val]?.getD 0)

-- Each witness is an independent five-set S which avoids one entire row j
-- and intersects the upper bound of row i in at most the point x.
abbrev Reason := Fin 4 × Fin 4 × Nat

def claim (u l : List Nat) (k : Fin 4) (t : Fin 17) (ws : List Reason) : Bool :=
  decide (∀ (i : Fin 4) (x : Fin 17),
    (x ∈ masks u i → x ∉ masks l i → i = k ∧ x = t) ∧
    (x ∈ masks l i → (ws.any fun w => decide (w.1 = i ∧ i ≠ w.2.1 ∧
      independentOK 17 Ramsey17.a4 5 w.2.2 = true ∧
      ∀ y : Fin 17, y ∈ maskSet 17 w.2.2 →
        y ∉ masks u w.2.1 ∧ (y ∈ masks u i → y = x))) = true))

theorem forced (u l : List Nat) (k : Fin 4) (t : Fin 17) (ws : List Reason)
    (c : claim u l k t ws = true)
    (R : Fin 4 → Finset (Fin 17)) (ok : admissible (Ramsey17.representatives 4) R 6)
    (sub : ∀ j, R j ⊆ masks u j) : R = masks u ∨ R = masks l := by
  unfold claim at c
  have h := of_decide_eq_true c
  have low (i) : masks l i ⊆ R i := by
    intro x hx
    obtain ⟨w, _, witness⟩ := List.any_eq_true.mp ((h i x).2 hx)
    obtain ⟨_, ne, ind, hit⟩ := of_decide_eq_true witness
    have good : (Ramsey17.representatives 4)ᶜ.IsNClique 5 (maskSet 17 w.2.2) :=
      independent ind
    by_contra absent
    apply no_pair_miss ok ne good
    constructor
    · exact disjoint_left.mpr fun y hy hy' =>
        absent ((hit y hy).2 (sub i hy') ▸ hy')
    · exact disjoint_left.mpr fun y hy hy' => (hit y hy).1 (sub _ hy')
  by_cases present : t ∈ R k
  · left
    funext i
    refine Subset.antisymm (sub i) ?_
    intro x hx
    by_cases yes : x ∈ masks l i
    · exact low _ yes
    obtain ⟨rfl, rfl⟩ := (h i x).1 hx yes
    exact present
  · right
    funext i
    refine Subset.antisymm ?_ (low i)
    intro x hx
    by_contra no
    obtain ⟨rfl, rfl⟩ := (h i x).1 (sub i hx) no
    exact present hx

end RamseyFour

namespace RamseyFour
open RamseyRoot RamseyMask SimpleGraph Finset


private def why0 : List Reason := [(0, 3, 8756), (0, 2, 12840), (0, 1, 17794), (0, 1, 71746), (1, 2, 1101), (1, 2, 1801), (1, 2, 4201), (1, 0, 34962), (1, 2, 78088), (2, 3, 565), (2, 1, 1099), (2, 3, 1669), (2, 3, 2149), (2, 3, 50244), (3, 2, 109), (3, 1, 3139), (3, 0, 9104), (3, 0, 12848), (3, 0, 100400)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem tight0 : claim [1101, 8756, 34962, 69898] [1100, 8756, 34962, 69898] 0 0 why0 = true := by decide +kernel

private theorem sub0_0 :
    ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives 4) (masks [1101, 8756, 34962, 69898])) := by
  exact record_sound 4 [1101, 8756, 34962, 69898] (by decide +kernel)

private theorem sub0_1 :
    ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives 4) (masks [1100, 8756, 34962, 69898])) := by
  exact record_sound 4 [1100, 8756, 34962, 69898] (by decide +kernel)

private def why1 : List Reason := [(0, 2, 8756), (0, 3, 12840), (0, 3, 17482), (0, 3, 18184), (1, 2, 913), (1, 3, 1099), (1, 2, 2197), (1, 2, 6193), (1, 2, 78096), (2, 1, 403), (2, 3, 4649), (2, 0, 25220), (2, 0, 34916), (2, 0, 35972), (3, 1, 1411), (3, 1, 3139), (3, 1, 4371), (3, 0, 8748), (3, 1, 50242)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem tight1 : claim [4371, 8748, 17482, 34964] [4370, 8748, 17482, 34964] 0 0 why1 = true := by decide +kernel

private theorem sub1_0 :
    ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives 4) (masks [4371, 8748, 17482, 34964])) := by
  exact record_sound 4 [4371, 8748, 17482, 34964] (by decide +kernel)

private theorem sub1_1 :
    ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives 4) (masks [4370, 8748, 17482, 34964])) := by
  exact record_sound 4 [4370, 8748, 17482, 34964] (by decide +kernel)

private def why2 : List Reason := [(0, 1, 913), (0, 2, 1099), (0, 1, 2197), (0, 1, 6193), (0, 1, 78096), (1, 0, 403), (1, 3, 557), (1, 3, 1669), (1, 3, 2149), (1, 3, 25220), (2, 3, 109), (2, 0, 1411), (2, 0, 3139), (2, 0, 4371), (2, 0, 50242), (3, 1, 565), (3, 2, 1099), (3, 2, 1801), (3, 2, 4201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem tight2 : claim [8748, 17482, 34964, 69906] [8748, 17482, 34964, 4370] 3 16 why2 = true := by decide +kernel

private theorem sub2_0 :
    ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives 4) (masks [8748, 17482, 34964, 69906])) := by
  exact record_sound 4 [8748, 17482, 34964, 69906] (by decide +kernel)

private theorem sub2_1 :
    ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives 4) (masks [8748, 17482, 34964, 4370])) := by
  obtain ⟨t, ⟨e⟩⟩ := record_sound 4 [4370, 8748, 17482, 34964] (by decide +kernel)
  let f : Fin 4 → Fin 4 := fun i => [1, 2, 3, 0][i.val]?.getD 0
  have inj : Function.Injective f := by
    show ∀ ⦃i j : Fin 4⦄, f i = f j → i = j
    unfold f
    decide +kernel
  let π := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have eq : masks [8748, 17482, 34964, 4370] = masks [4370, 8748, 17482, 34964] ∘ π := by
    funext i
    fin_cases i <;> rfl
  rw [eq]
  exact ⟨t, ⟨e.trans (permuteIso _ _ π).symm⟩⟩

private def why3 : List Reason := [(0, 1, 403), (0, 2, 1101), (0, 2, 1801), (0, 2, 4201), (0, 2, 78088), (1, 3, 565), (1, 0, 1411), (1, 0, 4363), (1, 0, 6211), (2, 3, 565), (2, 0, 1099), (2, 3, 1669), (2, 3, 2149), (2, 3, 50244), (3, 2, 109), (3, 1, 913), (3, 1, 2195), (3, 1, 4657), (3, 1, 100400)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem tight3 : claim [8756, 17484, 34962, 69898] [8756, 1100, 34962, 69898] 1 14 why3 = true := by decide +kernel

private theorem sub3_0 :
    ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives 4) (masks [8756, 17484, 34962, 69898])) := by
  exact record_sound 4 [8756, 17484, 34962, 69898] (by decide +kernel)

private theorem sub3_1 :
    ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives 4) (masks [8756, 1100, 34962, 69898])) := by
  obtain ⟨t, ⟨e⟩⟩ := record_sound 4 [1100, 8756, 34962, 69898] (by decide +kernel)
  let f : Fin 4 → Fin 4 := fun i => [1, 0, 2, 3][i.val]?.getD 0
  have inj : Function.Injective f := by
    show ∀ ⦃i j : Fin 4⦄, f i = f j → i = j
    unfold f
    decide +kernel
  let π := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have eq : masks [8756, 1100, 34962, 69898] = masks [1100, 8756, 34962, 69898] ∘ π := by
    funext i
    fin_cases i <;> rfl
  rw [eq]
  exact ⟨t, ⟨e.trans (permuteIso _ _ π).symm⟩⟩

theorem close_wide : Close := by
  intro r hr R ok sub
  simp only [full, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rcases forced _ _ _ _ _ tight0 R ok sub with rfl | rfl
    · exact sub0_0
    · exact sub0_1
  · rcases forced _ _ _ _ _ tight1 R ok sub with rfl | rfl
    · exact sub1_0
    · exact sub1_1
  · rcases forced _ _ _ _ _ tight2 R ok sub with rfl | rfl
    · exact sub2_0
    · exact sub2_1
  · rcases forced _ _ _ _ _ tight3 R ok sub with rfl | rfl
    · exact sub3_0
    · exact sub3_1

end RamseyFour

namespace RamseyFour
open SimpleGraph RamseyRoot
private def r0 : List Nat := [31, 47, 87, 103, 173, 229, 339, 355, 481, 542, 598, 1051, 1299, 1562, 2077, 2189, 2588, 3097, 3608, 4139, 4265, 4387, 4513, 5131, 5379, 6281, 7177, 8277, 8389, 8529, 8641, 8788, 9489, 10261, 10373, 10772, 11281, 11792, 16430, 16556, 16910, 17930, 18572, 18956, 19976, 20522, 20648, 21514, 22664, 23560, 33106, 33122, 33362, 34066, 34322, 37154, 38146, 41296, 41552, 42256, 42512, 50690, 53282, 54274, 65764, 66016, 70048, 73924, 74176, 74308, 75908, 76292, 82084, 84100, 84484, 86176, 88192, 98656, 102688, 106816, 107072, 115200, 118816]
private def c0 : List Nat := [100931394047, 16284069847965908687, 37354656764442806699583, 1125625140079123, 2194379174658408005, 5331685536441338431013306, 1965593255000989008659948, 129256336081292912263472, 1058216761579658478096832, 3648622173369908502799872, 13358400183978047488, 107433838360762073464832, 5251359260162502323339264, 1817965683680319612387328, 7399964420683423574654976, 9520309275083378553520128, 9671388110172959688097792]
private def F0 : List Nat := [31, 47, 87, 103, 173, 229, 339, 355, 481, 542, 598, 1051, 1299, 1562, 2077, 2189, 2588, 3097, 3608, 4139, 4265, 4387, 4513, 5131, 5379, 6281, 7177, 8277, 8389, 8529, 8641, 8788, 9489, 10261, 10373, 10772, 11281, 11792, 16430, 16556, 16910, 17930, 18572, 18956, 19976, 20522, 20648, 21514, 22664, 23560, 33106, 33122, 33362, 34066, 34322, 37154, 38146, 41296, 41552, 42256, 42512, 50690, 53282, 54274, 65764, 66016, 70048, 73924, 74176, 74308, 75908, 76292, 82084, 84100, 84484, 86176, 88192, 98656, 102688, 106816, 107072, 118816]
private def H0 : List Nat := [75904, 115200]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 35000000 in
private theorem pass0 : wideTest 0 Ramsey17.a0 r0 c0 F0 H0 = true := by decide +kernel

theorem wide0 (close : Close) (R : Fin 4 → Finset (Fin 17))
    (h : admissible (Ramsey17.representatives 0) R 6) (large : ∀ j, 3 ≤ (R j).card) :
    ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives 0) R) :=
  wide close 0 Ramsey17.a0 r0 c0 F0 H0 rfl pass0 R h large

end RamseyFour

namespace RamseyFour
open SimpleGraph RamseyRoot
private def r1 : List Nat := [47, 55, 79, 87, 181, 213, 299, 331, 590, 598, 842, 1070, 1078, 1204, 1550, 1558, 2099, 2225, 2339, 3122, 3248, 4141, 4261, 4393, 5164, 5284, 6305, 6433, 7328, 8275, 8401, 8515, 8786, 9026, 10259, 10385, 10499, 16461, 16581, 16713, 16972, 17224, 20493, 20613, 20745, 24769, 24897, 25408, 33066, 33546, 33834, 34314, 35106, 35874, 37160, 37928, 39200, 39968, 41730, 43266, 49928, 53512, 58112, 65748, 66132, 66708, 67092, 68752, 70788, 72832, 73936, 74320, 75920, 82116, 82500, 86148, 90304, 90688, 99840, 105472, 108544, 118784, 123392]
private def c1 : List Nat := [137425748164863, 882424153457418191, 66546629260613232163647, 3517055809989135813, 8550065878221824176698, 285134151944714323, 258577235303791494956972, 129763621230800991821872, 9030793204605387968, 5310399399503982451803904, 907838255372426263721984, 1818849771812215819534336, 3060981500704841873227776, 6279572307219485112139776, 7546349710357562837172224, 9369184325103937982038016, 9671397333544996542873600]
private def F1 : List Nat := [47, 55, 79, 87, 181, 213, 299, 331, 590, 598, 842, 1070, 1078, 1204, 1550, 1558, 2099, 2225, 2339, 3122, 3248, 4141, 4261, 4393, 5164, 5284, 6305, 6433, 7328, 8275, 8401, 8515, 8786, 9026, 10259, 10385, 10499, 16461, 16581, 16713, 16972, 17224, 20493, 20613, 20745, 24769, 24897, 25408, 33066, 33546, 33834, 34314, 35106, 35874, 37160, 37928, 39200, 39968, 41730, 43266, 49928, 53512, 58112, 65748, 66132, 66708, 67092, 68752, 70788, 72832, 73936, 74320, 75920, 82116, 82500, 86148, 90304, 90688, 105472, 123392]
private def H1 : List Nat := [99840, 86144, 43264]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 35000000 in
private theorem pass1 : wideTest 1 Ramsey17.a1 r1 c1 F1 H1 = true := by decide +kernel

theorem wide1 (close : Close) (R : Fin 4 → Finset (Fin 17))
    (h : admissible (Ramsey17.representatives 1) R 6) (large : ∀ j, 3 ≤ (R j).card) :
    ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives 1) R) :=
  wide close 1 Ramsey17.a1 r1 c1 F1 H1 rfl pass1 R h large

end RamseyFour

namespace RamseyFour
open SimpleGraph RamseyRoot
private def r2 : List Nat := [103, 107, 229, 233, 358, 362, 484, 488, 838, 842, 916, 920, 964, 968, 1189, 1193, 1428, 1432, 1444, 1448, 2123, 2249, 2634, 2712, 2760, 4135, 4390, 5157, 5396, 5412, 8263, 8774, 10307, 10818, 12295, 16427, 17449, 18443, 20515, 21537, 26627, 28675, 32965, 33428, 33476, 33925, 33940, 35009, 35472, 35520, 37893, 37908, 41029, 41492, 41540, 43073, 43536, 43584, 45061, 45076, 54273, 54288, 59393, 59408, 61441, 61456, 65834, 66314, 66328, 66840, 66856, 68106, 68120, 69922, 70928, 70944, 76290, 76304, 81962, 82968, 82984, 83978, 83992, 86050, 87056, 87072, 92162, 92176, 94210, 94224]
private def c2 : List Nat := [24541424975761948687, 399335337068597036501173043, 899730386450732373, 9378546048003061107567274, 798671165941885463813098496, 49916668102530090643800319, 203387677036262399, 1121501888642252, 68400527025315890806768, 234200106825020321316608, 59900270818398042080657408, 239601083512844670731288576, 996221048160283219992772608, 1160795530744933263899361280, 1237637880464535771523579904, 73786971896791695360, 1237939965498403980060917760]
private def F2 : List Nat := [103, 107, 229, 233, 358, 362, 484, 488, 838, 842, 916, 920, 964, 968, 1189, 1193, 1428, 1432, 1444, 1448, 2123, 2249, 2634, 2712, 2760, 4135, 4390, 5157, 5396, 5412, 8263, 8774, 10307, 10818, 12295, 16427, 17449, 18443, 20515, 21537, 26627, 28675, 32965, 33428, 33476, 33925, 33940, 35009, 35472, 35520, 37893, 37908, 41029, 41492, 41540, 43073, 43536, 43584, 45061, 45076, 54273, 54288, 59393, 59408, 61441, 61456, 65834, 66314, 66328, 66840, 66856, 68106, 68120, 69922, 70928, 70944, 76290, 76304, 81962, 82968, 82984, 83978, 83992, 86050, 87056, 87072, 92162, 92176, 94210, 94224]
private def H2 : List Nat := []

set_option maxRecDepth 14000 in
set_option maxHeartbeats 35000000 in
private theorem pass2 : wideTest 2 Ramsey17.a2 r2 c2 F2 H2 = true := by decide +kernel

theorem wide2 (close : Close) (R : Fin 4 → Finset (Fin 17))
    (h : admissible (Ramsey17.representatives 2) R 6) (large : ∀ j, 3 ≤ (R j).card) :
    ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives 2) R) :=
  wide close 2 Ramsey17.a2 r2 c2 F2 H2 rfl pass2 R h large

end RamseyFour

namespace RamseyFour
open SimpleGraph RamseyRoot
private def r3 : List Nat := [458, 460, 690, 692, 1178, 1180, 1418, 1420, 1682, 1684, 1922, 1924, 2077, 2125, 2380, 3100, 3340, 4123, 4147, 4658, 5146, 5650, 6169, 7192, 8267, 8522, 9482, 10313, 10568, 11528, 12299, 13322, 14345, 15368, 16437, 16948, 17940, 18453, 19476, 20529, 21040, 22032, 22545, 23568, 30721, 31744, 32867, 32994, 33218, 33442, 33666, 36899, 37410, 41027, 41282, 45059, 53281, 53792, 61441, 65637, 65764, 65988, 66212, 66436, 67653, 67908, 75841, 76096, 81957, 82468, 83973, 92161, 98401, 98528, 98752, 98976, 99200, 106561, 106816, 114721, 115232, 122881]
private def c3 : List Nat := [3182082783588558819438592, 71987228636480853, 2139245852330580638378, 17176981747, 17575022859068, 1866226769221261804175372, 486684511636124650725379, 141688290419720784449535, 396874800638607661026499, 1322866896382953827864332, 46534438785008, 3818476089654728847360, 547257189836652544, 2873781717088628283277312, 4235668091702402233663488, 4830981488366030612856832, 4835702701997764395401216]
private def F3 : List Nat := [458, 460, 690, 692, 1178, 1180, 1418, 1420, 1682, 1684, 1922, 1924, 2077, 2125, 2380, 3100, 3340, 4123, 4147, 4658, 5146, 5650, 6169, 7192, 8267, 8522, 9482, 10313, 10568, 11528, 12299, 13322, 14345, 15368, 16437, 16948, 17940, 18453, 19476, 20529, 21040, 22032, 22545, 23568, 30721, 31744, 32867, 32994, 33218, 33442, 33666, 36899, 37410, 41027, 41282, 45059, 53281, 53792, 61441, 65637, 65764, 65988, 66212, 66436, 67653, 67908, 75841, 76096, 81957, 82468, 83973, 92161, 98401, 98528, 98752, 98976, 99200, 106561, 106816, 114721, 115232, 122881]
private def H3 : List Nat := []

set_option maxRecDepth 14000 in
set_option maxHeartbeats 35000000 in
private theorem pass3 : wideTest 3 Ramsey17.a3 r3 c3 F3 H3 = true := by decide +kernel

theorem wide3 (close : Close) (R : Fin 4 → Finset (Fin 17))
    (h : admissible (Ramsey17.representatives 3) R 6) (large : ∀ j, 3 ≤ (R j).card) :
    ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives 3) R) :=
  wide close 3 Ramsey17.a3 r3 c3 F3 H3 rfl pass3 R h large

end RamseyFour

namespace RamseyFour
open SimpleGraph RamseyRoot
private def r4 : List Nat := [109, 403, 557, 565, 661, 913, 1099, 1101, 1291, 1411, 1549, 1669, 1801, 1921, 2101, 2149, 2195, 2197, 3139, 3141, 3203, 3205, 4171, 4201, 4363, 4371, 4649, 4657, 4873, 4881, 6163, 6193, 6211, 6241, 8748, 8756, 8852, 9104, 12840, 12848, 13064, 13072, 17482, 17484, 17674, 17794, 17932, 18052, 18184, 18304, 25100, 25220, 25352, 25472, 34868, 34916, 34962, 34964, 35906, 35908, 35970, 35972, 41012, 41108, 50242, 50244, 50306, 50308, 57476, 69706, 69736, 69898, 69906, 71698, 71728, 71746, 71776, 77864, 77872, 78088, 78096, 81994, 82186, 90376, 100370, 100400, 100418, 100448, 106544, 114754, 122880]
private def c4 : List Nat := [17179869183, 722992631386898629473403714, 496534463839159897245, 17684672188549984134632901, 369057677071993872224305210, 503462120729049434010206221, 853616792571913498585235649, 529419141473700620850, 16327582128933235526218530, 17948411638594620, 281025738249783230400, 290283872295668727314104320, 2417261343423039988039680, 1559363500575275920828399616, 1873835592269751506253643776, 2456537855734722443199119360, 2475879488274950191092596736]
private def F4 : List Nat := [109, 403, 557, 565, 661, 913, 1099, 1101, 1291, 1411, 1549, 1669, 1801, 1921, 2101, 2149, 2195, 2197, 3139, 3141, 3203, 3205, 4171, 4201, 4363, 4371, 4649, 4657, 4873, 4881, 6163, 6193, 6211, 6241, 8748, 8756, 8852, 9104, 12840, 12848, 13064, 13072, 17482, 17484, 17674, 17794, 17932, 18052, 18184, 18304, 25100, 25220, 25352, 25472, 34868, 34916, 34962, 34964, 35906, 35908, 35970, 35972, 41012, 41108, 50242, 50244, 50306, 50308, 57476, 69706, 69736, 69898, 69906, 71698, 71728, 71746, 71776, 77864, 77872, 78088, 78096, 81994, 82186, 90376, 100370, 100400, 100418, 100448, 106544, 114754]
private def H4 : List Nat := [122880]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 35000000 in
private theorem pass4 : wideTest 4 Ramsey17.a4 r4 c4 F4 H4 = true := by decide +kernel

theorem wide4 (close : Close) (R : Fin 4 → Finset (Fin 17))
    (h : admissible (Ramsey17.representatives 4) R 6) (large : ∀ j, 3 ≤ (R j).card) :
    ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives 4) R) :=
  wide close 4 Ramsey17.a4 r4 c4 F4 H4 rfl pass4 R h large

end RamseyFour

namespace RamseyFour
open SimpleGraph RamseyRoot
private def r5 : List Nat := [30, 124, 398, 596, 1076, 1558, 2186, 2753, 4362, 5409, 6170, 8300, 8396, 8492, 8588, 10433, 10440, 12577, 12584, 16504, 18520, 19009, 19024, 20536, 21537, 21552, 22552, 24673, 24680, 26689, 26696, 28705, 28712, 30721, 30728, 33158, 33414, 33473, 33476, 34054, 34081, 34084, 34310, 41057, 41060, 41153, 41156, 41249, 41252, 41345, 41348, 67090, 68114, 68225, 68226, 70674, 70913, 70914, 71698, 83457, 83472, 84481, 84496, 87041, 87056, 88065, 88080, 98689, 98690, 98945, 98946, 99585, 99586, 99841, 99842]
private def c5 : List Nat := [12592866947777863778944, 25088065089455068808549, 1502860596508735, 22894443847, 98329342464308544571, 451906183768594, 132355733428362, 2213638105361283141828, 7526489869800587027204, 30113767021454834008232, 35447402581515147674160, 117917749070896661696, 138891012540444575488, 2243037946705920, 146997491871732203520, 37631360162132939243520, 37778929611157348024320]
private def F5 : List Nat := [124, 398, 1558, 2753, 5409, 6170, 8300, 8396, 8492, 8588, 10433, 10440, 12577, 12584, 16504, 18520, 19009, 19024, 20536, 21537, 21552, 22552, 24673, 24680, 26689, 26696, 28705, 28712, 30721, 30728, 33158, 33414, 33473, 33476, 34054, 34081, 34084, 34310, 41057, 41060, 41153, 41156, 41249, 41252, 41345, 41348, 67090, 68114, 68225, 68226, 70674, 70913, 70914, 71698, 83457, 83472, 84481, 84496, 87041, 87056, 88065, 88080, 98689, 98690, 98945, 98946, 99585, 99586, 99841, 99842]
private def H5 : List Nat := []

set_option maxRecDepth 14000 in
set_option maxHeartbeats 35000000 in
private theorem pass5 : wideTest 5 Ramsey17.a5 r5 c5 F5 H5 = true := by decide +kernel

theorem wide5 (close : Close) (R : Fin 4 → Finset (Fin 17))
    (h : admissible (Ramsey17.representatives 5) R 6) (large : ∀ j, 3 ≤ (R j).card) :
    ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives 5) R) :=
  wide close 5 Ramsey17.a5 r5 c5 F5 H5 rfl pass5 R h large

end RamseyFour

namespace RamseyFour
open SimpleGraph RamseyRoot
private def r6 : List Nat := [30, 124, 244, 662, 692, 3098, 4366, 6410, 7178, 8300, 8524, 10561, 10568, 12556, 14593, 14600, 15361, 15368, 16504, 16609, 16624, 17057, 17072, 17464, 17953, 17968, 18520, 19480, 24673, 24680, 25633, 25640, 26689, 26696, 27649, 27656, 32993, 32996, 33158, 33217, 33220, 33414, 33441, 33444, 37126, 37382, 41057, 41060, 41281, 41284, 45313, 45316, 66194, 67090, 68626, 71169, 71170, 71937, 71938, 72705, 72706, 82561, 82576, 83457, 83472, 84993, 85008, 98689, 98690, 98945, 98946, 102657, 102658, 102913, 102914]
private def c6 : List Nat := [12592966760836366944256, 25089116730167637574121, 3020770758370911, 45844183011, 96876931584615514175, 224510623875606, 1057400347696646, 2220531338995889078300, 7526708169278706744512, 30139795621199724150808, 140215070853506990368, 112860206726530718112, 35420021866210812748224, 4433299334495744, 145268109649181933568, 37631362413898393190400, 37778927359357534339072]
private def F6 : List Nat := [124, 244, 662, 692, 3098, 4366, 6410, 7178, 8300, 8524, 10561, 10568, 12556, 14593, 14600, 15361, 15368, 16504, 16609, 16624, 17057, 17072, 17464, 17953, 17968, 18520, 19480, 24673, 24680, 25633, 25640, 26689, 26696, 27649, 27656, 32993, 32996, 33158, 33217, 33220, 33414, 33441, 33444, 37126, 37382, 41057, 41060, 41281, 41284, 45313, 45316, 66194, 67090, 68626, 71169, 71170, 71937, 71938, 72705, 72706, 82561, 82576, 83457, 83472, 84993, 85008, 98689, 98690, 98945, 98946, 102657, 102658, 102913, 102914]
private def H6 : List Nat := []

set_option maxRecDepth 14000 in
set_option maxHeartbeats 35000000 in
private theorem pass6 : wideTest 6 Ramsey17.a6 r6 c6 F6 H6 = true := by decide +kernel

theorem wide6 (close : Close) (R : Fin 4 → Finset (Fin 17))
    (h : admissible (Ramsey17.representatives 6) R 6) (large : ∀ j, 3 ≤ (R j).card) :
    ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives 6) R) :=
  wide close 6 Ramsey17.a6 r6 c6 F6 H6 rfl pass6 R h large

end RamseyFour

/- Relabel a rooted extension while fixing its root and the labelled neighbours. -/
namespace RamseyRoot

open SimpleGraph Finset
open scoped Classical

variable {n d : ℕ} {A B : SimpleGraph (Fin n)}

def relabel (e : A ≃g B) (R : Fin d → Finset (Fin n)) :
    build A R ≃g build B (fun i => (R i).map e.toEquiv.toEmbedding) := by
  refine ⟨Equiv.optionCongr (Equiv.sumCongr e.toEquiv (Equiv.refl (Fin d))), ?_⟩
  rintro (_ | (x | i)) (_ | (y | j))
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact e.map_adj_iff
  · exact Finset.mem_map' e.toEquiv.toEmbedding
  · exact Iff.rfl
  · exact Finset.mem_map' e.toEquiv.toEmbedding
  · exact Iff.rfl

-- First keep the entire core as the representative. After deriving its edge count,
-- the restricted catalogue suffices, and relabel preserves each row's size.
theorem reconstruct_regular {I V : Type} [Fintype V]
    (catalogue : I → SimpleGraph (Fin 15))
    (cover : ∀ H : SimpleGraph (Fin 15), H.CliqueFree 3 → Hᶜ.CliqueFree 6 →
      H.edgeFinset.card = 30 → ∃ i, Nonempty (catalogue i ≃g H))
    (G : SimpleGraph V) [DecidableRel G.Adj] (card : Fintype.card V = 22)
    (reg : G.IsRegularOfDegree 6) (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 7) :
    ∃ (i : I) (S : Fin 6 → Finset (Fin 15)), admissible (catalogue i) S 6 ∧
      (∀ j, (S j).card = 5) ∧ Nonempty (build (catalogue i) S ≃g G) := by
  let Core := {H : SimpleGraph (Fin 15) // H.CliqueFree 3 ∧ Hᶜ.CliqueFree 6}
  let core : Core → SimpleGraph (Fin 15) := Subtype.val
  have all (H : SimpleGraph (Fin 15)) (ht : H.CliqueFree 3) (hs : Hᶜ.CliqueFree 6) :
      ∃ i, Nonempty (core i ≃g H) := ⟨⟨H, ht, hs⟩, ⟨SimpleGraph.Iso.refl⟩⟩
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨H, R, _, ⟨f⟩⟩ := reconstruct (k := 6) (d := 6) core all G v card (reg v) tri small
  obtain ⟨sizes, _, edges⟩ := regular_core G (core H) R f reg
  obtain ⟨i, ⟨e⟩⟩ := cover (core H) H.property.1 H.property.2 edges
  let S := fun j => (R j).map e.symm.toEquiv.toEmbedding
  let u : build (catalogue i) S ≃g G := (relabel e.symm R).symm.trans f
  let c : (build (catalogue i) S)ᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv u.toEmbedding
  refine ⟨i, S, necessary _ _ (CliqueFree.comap u.toEmbedding.isContained tri)
    (CliqueFree.comap c.isContained small), ?_, ⟨u⟩⟩
  intro j
  exact (Finset.card_map _).trans (sizes j)

end RamseyRoot

namespace RamseyRoot
open SimpleGraph Finset
open scoped Classical

variable {V I J : Type} [Fintype V] {n d k : ℕ}

-- Each leaf is a labelled extension of a known smaller representative.
-- Sorting affects row order only. In particular, no distinctness is assumed.
def leafCover (d k : ℕ) (A : I → SimpleGraph (Fin n)) (B : J → SimpleGraph V)
    (code : Finset (Fin n) → ℕ) : Prop :=
  ∀ i (R : Fin d → Finset (Fin n)), admissible (A i) R k →
    Monotone (fun j => code (R j)) →
    (∀ j, d ≤ (R j).card + 1) →
    (∀ x, d ≤ (A i).degree x + (hits R x).card) →
    ∃ t, Nonempty (B t ≃g build (A i) R)

theorem map_leaf (A : I → SimpleGraph (Fin n)) (B : J → SimpleGraph V)
    (code : Finset (Fin n) → ℕ) (leaves : leafCover d k A B code)
    (G : SimpleGraph V) [DecidableRel G.Adj] (lower : ∀ w, d ≤ G.degree w)
    (i : I) (R : Fin d → Finset (Fin n)) (valid : admissible (A i) R k)
    (iso : build (A i) R ≃g G) : ∃ t, Nonempty (B t ≃g G) := by
  obtain ⟨π, hs, ⟨e⟩⟩ := sorted_build (A i) R code
  let f : build (A i) (R ∘ π) ≃g G := e.trans iso
  have hd (x : Nodes n d) : d ≤ (build (A i) (R ∘ π)).degree x := by
    rw [← f.degree_eq]
    exact lower _
  have hr (j : Fin d) : d ≤ ((R ∘ π) j).card + 1 := by
    rw [← row_degree (A i)]
    exact hd _
  have hx (x : Fin n) : d ≤ (A i).degree x + (hits (R ∘ π) x).card := by
    rw [← old_degree]
    exact hd _
  obtain ⟨t, ⟨w⟩⟩ := leaves i (R ∘ π) (admissible_permute valid π) hs hr hx
  exact ⟨t, ⟨w.trans f⟩⟩

theorem minimum_branch (A : I → SimpleGraph (Fin n)) (B : J → SimpleGraph V)
    (code : Finset (Fin n) → ℕ)
    (cover : ∀ H : SimpleGraph (Fin n), H.CliqueFree 3 → Hᶜ.CliqueFree k →
      ∃ i, Nonempty (A i ≃g H))
    (leaves : leafCover d k A B code) (G : SimpleGraph V) [DecidableRel G.Adj]
    (card : Fintype.card V = n + d + 1)
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree (k+1)) (v : V)
    (deg : G.degree v = d) (least : ∀ w, G.degree v ≤ G.degree w) :
    ∃ t, Nonempty (B t ≃g G) := by
  obtain ⟨i, R, valid, ⟨iso⟩⟩ := reconstruct A cover G v card deg tri small
  exact map_leaf A B code leaves G (deg ▸ least) i R valid iso

theorem regular_branch (A : I → SimpleGraph (Fin 15)) (B : J → SimpleGraph V)
    (code : Finset (Fin 15) → ℕ)
    (cover : ∀ H : SimpleGraph (Fin 15), H.CliqueFree 3 → Hᶜ.CliqueFree 6 →
      H.edgeFinset.card = 30 → ∃ i, Nonempty (A i ≃g H))
    (leaves : ∀ i (R : Fin 6 → Finset (Fin 15)), admissible (A i) R 6 →
      Monotone (fun j => code (R j)) → (∀ j, (R j).card = 5) →
      (∀ x, (A i).degree x + (hits R x).card = 6) →
      ∃ t, Nonempty (B t ≃g build (A i) R))
    (G : SimpleGraph V) [DecidableRel G.Adj] (card : Fintype.card V = 22)
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 7) (reg : G.IsRegularOfDegree 6) :
    ∃ t, Nonempty (B t ≃g G) := by
  obtain ⟨i, R, h, _, ⟨iso⟩⟩ := reconstruct_regular A cover G card reg tri small
  obtain ⟨π, hs, ⟨e⟩⟩ := sorted_build (A i) R code
  let f : build (A i) (R ∘ π) ≃g G := e.trans iso
  obtain ⟨hr, hx, _⟩ := regular_core G (A i) (R ∘ π) f reg
  obtain ⟨t, ⟨w⟩⟩ := leaves i (R ∘ π) (admissible_permute h π) hs hr hx
  exact ⟨t, ⟨w.trans f⟩⟩

end RamseyRoot

namespace RamseyFour
open RamseyRoot SimpleGraph

theorem all_four (i : Fin 7) (R : Fin 4 → Finset (Fin 17))
    (ok : admissible (Ramsey17.representatives i) R 6) (large : ∀ j, 3 ≤ (R j).card) :
    ∃ t, Nonempty (B t ≃g build (Ramsey17.representatives i) R) := by
  fin_cases i
  · exact wide0 close_wide R ok large
  · exact wide1 close_wide R ok large
  · exact wide2 close_wide R ok large
  · exact wide3 close_wide R ok large
  · exact wide4 close_wide R ok large
  · exact wide5 close_wide R ok large
  · exact wide6 close_wide R ok large

theorem covered (h17 : ∀ H : SimpleGraph (Fin 17), H.CliqueFree 3 → Hᶜ.CliqueFree 6 →
      ∃ i, Nonempty (Ramsey17.representatives i ≃g H))
    (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 7) (v : Fin 22)
    (deg : G.degree v = 4) (least : ∀ w, G.degree v ≤ G.degree w) :
    ∃ t, Nonempty (B t ≃g G) := by
  refine minimum_branch _ _ (fun _ => 0) h17 ?_ G (Fintype.card_fin _) tri small v deg least
  intro i R ok _ large _
  exact all_four i R ok (fun j => by have h := large j; omega)

noncomputable def relabel : (Fin 16 ⊕ Fin 6) ≃ Fin 22 :=
  Fintype.equivOfCardEq (by simp)

theorem degree4 (h17 : ∀ H : SimpleGraph (Fin 17), H.CliqueFree 3 → Hᶜ.CliqueFree 6 →
      ∃ i, Nonempty (Ramsey17.representatives i ≃g H)) :
  ∃ A : Fin 3 → SimpleGraph (Fin 16 ⊕ Fin 6),
    ∀ (G : SimpleGraph (Fin 16 ⊕ Fin 6)) [DecidableRel G.Adj],
      G.CliqueFree 3 → Gᶜ.CliqueFree 7 →
      ∀ v, G.degree v = 4 → (∀ w, G.degree v ≤ G.degree w) →
      ∃ i, Nonempty (A i ≃g G) := by
  refine ⟨fun i => (B i).comap relabel, ?_⟩
  intro G dec tri small v deg least
  refine minimum_branch _ _ (fun _ => 0) h17 ?_ G (by simp) tri small v deg least
  intro i R ok _ large _
  obtain ⟨t, ⟨e⟩⟩ := all_four i R ok (fun j => by have h := large j; omega)
  exact ⟨t, ⟨(SimpleGraph.Iso.comap relabel (B t)).trans e⟩⟩

end RamseyFour

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  RamseyFour.degree4 RamseyDirect12.cover17
