import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3
import Mathlib

/-!
# Burr's conjecture for antidirected trees (`opg-oriented-trees-in-n-chromatic-digraphs.R2.H2.R3.H1`)

Every digraph `D` with chromatic number at least `2k - 2` contains an induced subdigraph
`D'` with minimum undirected degree at least `2k - 3`, hence strictly more than `(k - 2)|V(D')|`
loopless arcs. We prove the conjecture of Addario-Berry, Havet, Linhares Sales, Reed and
Thomassé (settled via the jumping-edge argument of Riordan and Scott, arXiv:2609.15893,
simplifying the proof of the Erdős–Sós conjecture): every loopless digraph with more than
`(k - 2)|V|` arcs contains every antidirected tree on `k` vertices.
-/

namespace OMA.P_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3_H1

open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open SimpleGraph Finset

/-- Inductive representation of a rooted tree, built by single-edge extension (`step`)
and joining two rooted subtrees at their common root (`merge`). -/
inductive RTree : Type
  | single : RTree
  | step : RTree → RTree
  | merge : RTree → RTree → RTree

/-- Number of vertices of an `RTree`. -/
def RTree.size : RTree → ℕ
  | .single => 1
  | .step A => A.size + 1
  | .merge A B => A.size + B.size - 1

lemma RTree.size_pos (t : RTree) : 1 ≤ t.size := by
  induction t with
  | single => decide
  | step A _ => simp [RTree.size]
  | merge A B ihA ihB => simp [RTree.size]; omega

/-- Directed adjacency oriented by `dir`: `true` means outgoing (`u → v`),
`false` means incoming (`v → u`). -/
def dirAdj {V : Type} (D : Digraph V) (dir : Bool) (u v : V) : Prop :=
  if dir then D.Adj u v else D.Adj v u

lemma dirAdj_not {V : Type} (D : Digraph V) (dir : Bool) (u v : V) :
    dirAdj D (!dir) v u ↔ dirAdj D dir u v := by
  cases dir <;> simp [dirAdj]

/-- `HasEmb D t dir r S` holds when `D` contains an embedding of the antidirected rooted
tree `(t, dir)` rooted at `r` with all vertices contained in `S`. -/
def HasEmb {V : Type} [DecidableEq V] (D : Digraph V) :
    RTree → Bool → V → Finset V → Prop
  | .single, _, r, S => r ∈ S
  | .step A, dir, r, S =>
      r ∈ S ∧ ∃ s ∈ S.erase r, dirAdj D dir r s ∧ HasEmb D A (!dir) s (S.erase r)
  | .merge A B, dir, r, S =>
      r ∈ S ∧ ∃ SA SB : Finset V,
        SA ⊆ S.erase r ∧ SB ⊆ S.erase r ∧ Disjoint SA SB ∧
        HasEmb D A dir r (insert r SA) ∧ HasEmb D B dir r (insert r SB)

lemma HasEmb.mono {V : Type} [DecidableEq V] {D : Digraph V} {t : RTree} {dir : Bool}
    {r : V} {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) (h : HasEmb D t dir r S₁) :
    HasEmb D t dir r S₂ := by
  induction t generalizing dir r S₁ S₂ with
  | single => exact hsub h
  | step A ih =>
      rcases h with ⟨hr, s, hs, hadj, hA⟩
      exact ⟨hsub hr, s, Finset.erase_subset_erase r hsub hs, hadj,
        ih (Finset.erase_subset_erase r hsub) hA⟩
  | merge A B _ _ =>
      rcases h with ⟨hr, SA, SB, hSA, hSB, hdisj, hA, hB⟩
      exact ⟨hsub hr, SA, SB, hSA.trans (Finset.erase_subset_erase r hsub),
        hSB.trans (Finset.erase_subset_erase r hsub), hdisj, hA, hB⟩

lemma HasEmb.mem_root {V : Type} [DecidableEq V] {D : Digraph V} {t : RTree} {dir : Bool}
    {r : V} {S : Finset V} (h : HasEmb D t dir r S) : r ∈ S := by
  cases t with
  | single => exact h
  | step A => exact h.1
  | merge A B => exact h.1

/-- Vertices strictly before position `i` in the ordering `π`. -/
def prefixLT {n : ℕ} {V : Type} [Fintype V] (π : Fin n ≃ V) (i : Fin n) : Finset V :=
  Finset.univ.filter (fun v => π.symm v < i)

/-- Vertices in positions `1, ..., i` in the ordering `π`. -/
def prefixMidLE {n : ℕ} (hn : 0 < n) {V : Type} [Fintype V] [DecidableEq V]
    (π : Fin n ≃ V) (i : Fin n) : Finset V :=
  (Finset.univ.filter (fun v => π.symm v ≤ i)).erase (π ⟨0, hn⟩)

/-- `{π 0} ∪ {π j | k ≤ j}`. -/
def suffixSet {n : ℕ} (hn : 0 < n) {V : Type} [Fintype V] [DecidableEq V]
    (π : Fin n ≃ V) (k : ℕ) : Finset V :=
  insert (π ⟨0, hn⟩) (Finset.univ.filter (fun v => k ≤ (π.symm v).1))

/-- `{π j | j ≤ r}`. -/
def prefSet {n : ℕ} {V : Type} [Fintype V] (π : Fin n ≃ V) (r : ℕ) : Finset V :=
  Finset.univ.filter (fun v => (π.symm v).1 ≤ r)

/-- An arc between `π 0` and `v` is `(t, dir)`-jumping in `π`. -/
def IsJumping {n : ℕ} (hn : 0 < n) {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) (t : RTree) (dir : Bool) (π : Fin n ≃ V) (v : V) : Prop :=
  dirAdj D dir (π ⟨0, hn⟩) v ∧ HasEmb D t dir (π ⟨0, hn⟩) (prefixLT π (π.symm v))

/-- An arc between `π 0` and `v` is `(A, dir)`-spanning in `π`. -/
def IsSpanning {n : ℕ} (hn : 0 < n) {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) (A : RTree) (dir : Bool) (π : Fin n ≃ V) (v : V) : Prop :=
  dirAdj D (!dir) (π ⟨0, hn⟩) v ∧ HasEmb D A dir v (prefixMidLE hn π (π.symm v))

/-- Permutation of `Fin n` fixing `0` and reversing `1, ..., n - 1`. -/
def revTailFin (n : ℕ) : Equiv.Perm (Fin n) where
  toFun j := if h : j.1 = 0 then j else ⟨n - j.1, by omega⟩
  invFun j := if h : j.1 = 0 then j else ⟨n - j.1, by omega⟩
  left_inv j := by
    ext
    by_cases h : j.1 = 0
    · simp [h]
    · have h1 : n - j.1 ≠ 0 := by omega
      simp [h, h1]; omega
  right_inv j := by
    ext
    by_cases h : j.1 = 0
    · simp [h]
    · have h1 : n - j.1 ≠ 0 := by omega
      simp [h, h1]; omega

/-- Permutation of `Fin n` fixing `0`, moving `n-1, ..., k` to positions `1, ..., n-k`
in reversed order, followed by `1, ..., k-1`. -/
def rotRev (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) : Equiv.Perm (Fin n) where
  toFun j :=
    if h0 : j.1 = 0 then j
    else if h1 : j.1 ≤ n - k then ⟨n - j.1, by omega⟩
    else ⟨j.1 - (n - k), by omega⟩
  invFun x :=
    if h0 : x.1 = 0 then x
    else if h1 : x.1 < k then ⟨x.1 + (n - k), by omega⟩
    else ⟨n - x.1, by omega⟩
  left_inv j := by
    ext
    by_cases h0 : j.1 = 0
    · simp [h0]
    · by_cases h1 : j.1 ≤ n - k
      · simp [h0, h1, show n - j.1 ≠ 0 by omega, show ¬ (n - j.1 < k) by omega]; omega
      · simp [h0, h1, show j.1 - (n - k) ≠ 0 by omega, show j.1 - (n - k) < k by omega]; omega
  right_inv x := by
    ext
    by_cases h0 : x.1 = 0
    · simp [h0]
    · by_cases h1 : x.1 < k
      · simp [h0, h1, show ¬ (x.1 + (n - k) ≤ n - k) by omega]
      · simp [h0, h1, show n - x.1 ≠ 0 by omega, show n - x.1 ≤ n - k by omega]; omega

lemma revTailFin_zero {n : ℕ} (hn : 0 < n) : revTailFin n ⟨0, hn⟩ = ⟨0, hn⟩ := by
  ext; simp [revTailFin]

lemma rotRev_zero {n k : ℕ} (hn : 0 < n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    rotRev n k hk1 hkn ⟨0, hn⟩ = ⟨0, hn⟩ := by
  ext; simp [rotRev]

lemma prefSet_rotRev_eq_suffixSet {n k r : ℕ} (hn : 0 < n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hr : r ≤ n - k) {V : Type} [Fintype V] [DecidableEq V] (π : Fin n ≃ V) :
    prefSet ((rotRev n k hk1 hkn).trans π) r = suffixSet hn π (n - r) := by
  ext x
  set j := π.symm x
  have hsym : (((rotRev n k hk1 hkn).trans π).symm x) = (rotRev n k hk1 hkn).symm j := rfl
  simp only [prefSet, suffixSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, hsym]
  by_cases h0 : j.1 = 0
  · have hx0 : x = π ⟨0, hn⟩ := by
      have hj : j = ⟨0, hn⟩ := Fin.ext h0
      rw [← π.apply_symm_apply x]; exact congrArg π hj
    have hinv0 : ((rotRev n k hk1 hkn).symm j).1 = 0 := by simp [rotRev, h0]
    simp [hinv0, hx0]
  · have hx0 : x ≠ π ⟨0, hn⟩ := by
      intro hx
      have : j = ⟨0, hn⟩ := by dsimp only [j]; rw [hx, Equiv.symm_apply_apply]
      exact h0 (congrArg Fin.val this)
    by_cases hlt : j.1 < k
    · have hinv : ((rotRev n k hk1 hkn).symm j).1 = j.1 + (n - k) := by simp [rotRev, h0, hlt]
      simp only [hx0, false_or, hinv]
      have hj : j.1 < n := j.2
      constructor <;> intro h <;> omega
    · have hinv : ((rotRev n k hk1 hkn).symm j).1 = n - j.1 := by simp [rotRev, h0, hlt]
      simp only [hx0, false_or, hinv]
      have hj : j.1 < n := j.2
      constructor <;> intro h <;> omega

lemma prefixLT_revTail_eq_suffixSet {n : ℕ} (hn : 0 < n) {V : Type} [Fintype V] [DecidableEq V]
    (π : Fin n ≃ V) {v : V} (hv : v ≠ π ⟨0, hn⟩) :
    prefixLT ((revTailFin n).trans π) (((revTailFin n).trans π).symm v) =
      suffixSet hn π ((π.symm v).1 + 1) := by
  set i := π.symm v
  have hi0 : i.1 ≠ 0 := by
    intro h
    apply hv
    rw [← π.apply_symm_apply v]
    exact congrArg π (Fin.ext h)
  have hrev_i : ((revTailFin n).symm i).1 = n - i.1 := by simp [revTailFin, hi0]
  ext x
  set j := π.symm x
  simp only [prefixLT, suffixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  change (revTailFin n).symm j < (revTailFin n).symm i ↔ x = π ⟨0, hn⟩ ∨ i.1 + 1 ≤ j.1
  rw [Fin.lt_def, hrev_i]
  by_cases hj0 : j.1 = 0
  · have hx0 : x = π ⟨0, hn⟩ := by
      rw [← π.apply_symm_apply x]; exact congrArg π (Fin.ext hj0)
    have hrev_j : ((revTailFin n).symm j).1 = 0 := by simp [revTailFin, hj0]
    have hi : i.1 < n := i.2
    simp [hrev_j, hx0]
  · have hx0 : x ≠ π ⟨0, hn⟩ := by
      intro hx
      have : j = ⟨0, hn⟩ := by dsimp only [j]; rw [hx, Equiv.symm_apply_apply]
      exact hj0 (congrArg Fin.val this)
    have hrev_j : ((revTailFin n).symm j).1 = n - j.1 := by simp [revTailFin, hj0]
    have hi : i.1 < n := i.2
    have hj : j.1 < n := j.2
    simp only [hrev_j, hx0, false_or]
    omega

lemma ncard_setOf_eq_card_filter {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    ({a : α | P a} : Set α).ncard = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext a; simp

lemma sum_equiv_first {V : Type} [Fintype V] [DecidableEq V]
    (hn : 0 < Fintype.card V) (f : V → ℕ) :
    ∑ π : Fin (Fintype.card V) ≃ V, f (π ⟨0, hn⟩) =
      (Fintype.card V - 1).factorial * ∑ u : V, f u := by
  classical
  set n := Fintype.card V
  let z0 : Fin n := ⟨0, hn⟩
  let S (u : V) : Finset (Fin n ≃ V) := Finset.univ.filter (fun π => π z0 = u)
  have hcard_eq : ∀ u₁ u₂ : V, (S u₁).card = (S u₂).card := by
    intro u₁ u₂
    refine Finset.card_bij (fun π _ => π.trans (Equiv.swap u₁ u₂)) ?_ ?_ ?_
    · intro π hπ
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      simp [hπ]
    · intro π₁ _ π₂ _ h
      ext i
      exact (Equiv.swap u₁ u₂).injective (congrArg (fun e : Fin n ≃ V => e i) h)
    · intro π' hπ'
      refine ⟨π'.trans (Equiv.swap u₁ u₂), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hπ' ⊢
        simp [hπ']
      · ext i; simp
  have hsum_card : ∑ u : V, (S u).card = n.factorial := by
    have hpart : ∑ u : V, (S u).card = (Finset.univ : Finset (Fin n ≃ V)).card := by
      simp only [S, Finset.card_filter]
      rw [Finset.sum_comm]
      simp
    rw [hpart, Finset.card_univ, Fintype.card_equiv (Fintype.equivFin V).symm, Fintype.card_fin]
  obtain ⟨u₀⟩ := Fintype.card_pos_iff.mp hn
  have hS : ∀ u : V, (S u).card = (n - 1).factorial := by
    have hmul : n * (S u₀).card = n * (n - 1).factorial := by
      calc n * (S u₀).card
          = ∑ _u : V, (S u₀).card := by simp [n]
        _ = ∑ u : V, (S u).card := Finset.sum_congr rfl (fun u _ => (hcard_eq u u₀).symm)
        _ = n.factorial := hsum_card
        _ = n * (n - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    have h0 : (S u₀).card = (n - 1).factorial := Nat.eq_of_mul_eq_mul_left hn hmul
    intro u
    rw [hcard_eq u u₀, h0]
  have hfib : ∑ π : Fin n ≃ V, f (π z0) = ∑ u : V, ∑ π ∈ S u, f (π z0) := by
    symm
    rw [← Finset.sum_biUnion]
    · congr 1; ext π; simp [S]
    · intro u₁ _ u₂ _ hne
      change Disjoint (S u₁) (S u₂)
      rw [Finset.disjoint_left]
      intro π h1 h2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [hfib]
  calc ∑ u : V, ∑ π ∈ S u, f (π z0)
      = ∑ u : V, (S u).card * f u := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        calc ∑ π ∈ S u, f (π z0)
            = ∑ _π ∈ S u, f u :=
              Finset.sum_congr rfl (fun π hπ => by rw [(Finset.mem_filter.mp hπ).2])
          _ = (S u).card * f u := by simp
    _ = ∑ u : V, (n - 1).factorial * f u := Finset.sum_congr rfl (fun u _ => by rw [hS u])
    _ = (n - 1).factorial * ∑ u : V, f u := (Finset.mul_sum _ _ _).symm

lemma sum_dirAdj_eq {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) (dir : Bool) :
    ∑ u : V, ({v : V | dirAdj D dir u v} : Set V).ncard =
      ∑ u : V, ({v : V | D.Adj u v} : Set V).ncard := by
  classical
  simp only [ncard_setOf_eq_card_filter, Finset.card_filter]
  cases dir
  · simp only [dirAdj, Bool.false_eq_true, ↓reduceIte]
    exact Finset.sum_comm
  · simp [dirAdj]

/-- Case 1 bijection: swapping `π 0` and `v` turns `(A, dir)`-jumping arcs into
`(A, dir)`-spanning arcs. -/
lemma sum_jumping_eq_sum_spanning {n : ℕ} (hn : 0 < n) {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hloop : ∀ v, ¬ D.Adj v v) (A : RTree) (dir : Bool) :
    ∑ π : Fin n ≃ V, ({v : V | IsJumping hn D A dir π v} : Set V).ncard =
      ∑ π : Fin n ≃ V, ({v : V | IsSpanning hn D A dir π v} : Set V).ncard := by
  classical
  simp only [ncard_setOf_eq_card_filter, Finset.card_filter]
  let z0 : Fin n := ⟨0, hn⟩
  let swapPair : Equiv.Perm ((Fin n ≃ V) × V) :=
    { toFun := fun p => (p.1.trans (Equiv.swap (p.1 z0) p.2), p.1 z0)
      invFun := fun p => (p.1.trans (Equiv.swap (p.1 z0) p.2), p.1 z0)
      left_inv := fun ⟨π, v⟩ => by
        refine Prod.ext ?_ (by simp)
        ext i; simp [Equiv.swap_comm]
      right_inv := fun ⟨π, v⟩ => by
        refine Prod.ext ?_ (by simp)
        ext i; simp [Equiv.swap_comm] }
  have hiff : ∀ p : (Fin n ≃ V) × V,
      IsJumping hn D A dir p.1 p.2 ↔ IsSpanning hn D A dir (swapPair p).1 (swapPair p).2 := by
    rintro ⟨π, v⟩
    set u := π z0
    set π' := π.trans (Equiv.swap u v)
    change IsJumping hn D A dir π v ↔ IsSpanning hn D A dir π' u
    have hπ'0 : π' ⟨0, hn⟩ = v := by simp [π', u, z0]
    have hdir : dirAdj D dir u v ↔ dirAdj D (!dir) v u := (dirAdj_not D dir u v).symm
    have hne_of_adj : dirAdj D dir u v → u ≠ v := by
      intro hadj huv
      rw [huv] at hadj
      cases dir <;> exact hloop v hadj
    have hset_of_ne : u ≠ v → prefixLT π (π.symm v) = prefixMidLE hn π' (π'.symm u) := by
      intro huv
      have hπ'u : π'.symm u = π.symm v := by simp [π']
      ext x
      simp only [prefixLT, prefixMidLE, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_univ, true_and, hπ'0, hπ'u]
      have hπ'x : π'.symm x = π.symm (Equiv.swap u v x) := rfl
      rw [hπ'x]
      by_cases hxu : x = u
      · rw [hxu]
        have h0lt : π.symm u < π.symm v := by
          have hu0 : π.symm u = z0 := by simp [u]
          rw [hu0, Fin.lt_def]
          change 0 < (π.symm v).1
          have hv0 : π.symm v ≠ z0 := fun h =>
            huv (by dsimp only [u]; rw [← h, Equiv.apply_symm_apply])
          have : (π.symm v).1 ≠ 0 := fun h => hv0 (Fin.ext h)
          omega
        simp [huv, h0lt]
      · by_cases hxv : x = v
        · rw [hxv]; simp
        · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
          have hne : π.symm x ≠ π.symm v := fun h => hxv (π.symm.injective h)
          simp [hxv, lt_iff_le_and_ne, hne]
    unfold IsJumping IsSpanning
    rw [hπ'0]
    constructor
    · rintro ⟨hadj, hemb⟩
      refine ⟨hdir.mp hadj, ?_⟩
      rwa [← hset_of_ne (hne_of_adj hadj)]
    · rintro ⟨hadj', hemb'⟩
      have hadj : dirAdj D dir u v := hdir.mpr hadj'
      refine ⟨hadj, ?_⟩
      rwa [hset_of_ne (hne_of_adj hadj)]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv swapPair _ _ (fun p => ?_)
  simp [hiff p]

/-- Case 2 bijection on orderings sending doubly-jumping arcs to `merge A B`-jumping arcs. -/
lemma exists_merge_perm {n : ℕ} (hn : 0 < n) {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hloop : ∀ v, ¬ D.Adj v v) (A B : RTree) (dir : Bool) :
    ∃ e : Equiv.Perm (Fin n ≃ V),
      ∀ (π : Fin n ≃ V) (v : V),
        IsJumping hn D A dir π v →
        IsJumping hn D B dir ((revTailFin n).trans π) v →
        IsJumping hn D (.merge A B) dir (e π) v := by
  classical
  let z0 : Fin n := ⟨0, hn⟩
  let sufSet (π : Fin n ≃ V) : Finset ℕ :=
    (Finset.Icc 1 n).filter (fun k => HasEmb D B dir (π z0) (suffixSet hn π k))
  let prefIdxSet (π' : Fin n ≃ V) : Finset ℕ :=
    (Finset.Icc 0 (n - 1)).filter (fun r => HasEmb D B dir (π' z0) (prefSet π' r))
  let maxK (π : Fin n ≃ V) : ℕ :=
    if h : (sufSet π).Nonempty then (sufSet π).max' h else 1
  let minR (π' : Fin n ≃ V) : ℕ :=
    if h : (prefIdxSet π').Nonempty then (prefIdxSet π').min' h else n - 1
  have hmaxK_bounds : ∀ π, 1 ≤ maxK π ∧ maxK π ≤ n := by
    intro π
    dsimp only [maxK]
    split_ifs with h
    · have hm := (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
      exact Finset.mem_Icc.mp hm
    · exact ⟨le_refl 1, hn⟩
  have hminR_le : ∀ π', minR π' ≤ n - 1 := by
    intro π'
    dsimp only [minR]
    split_ifs with h
    · have hm := (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
      exact (Finset.mem_Icc.mp hm).2
    · exact le_refl _
  let psi (π : Fin n ≃ V) : Fin n ≃ V :=
    (rotRev n (maxK π) (hmaxK_bounds π).1 (hmaxK_bounds π).2).trans π
  let psiInv (π' : Fin n ≃ V) : Fin n ≃ V :=
    (rotRev n (n - minR π') (by have := hminR_le π'; omega) (by omega)).symm.trans π'
  have hpsi_zero : ∀ π, psi π z0 = π z0 := by
    intro π
    simp [psi, z0, rotRev_zero]
  have hpsiInv_zero : ∀ π', psiInv π' z0 = π' z0 := by
    intro π'
    change π' ((rotRev n (n - minR π') _ _).symm z0) = π' z0
    have h0 : (rotRev n (n - minR π') (by have := hminR_le π'; omega) (by omega)).symm z0 = z0 :=
      (Equiv.symm_apply_eq _).mpr (rotRev_zero hn _ _).symm
    rw [h0]
  have hleft : ∀ π, psiInv (psi π) = π := by
    intro π
    set k := maxK π
    have hk1 : 1 ≤ k := (hmaxK_bounds π).1
    have hkn : k ≤ n := (hmaxK_bounds π).2
    set π' := psi π
    have hminR_eq : minR π' = n - k := by
      dsimp only [minR]
      by_cases hne : (sufSet π).Nonempty
      · have hk_mem : k ∈ sufSet π := by
          dsimp only [k, maxK]; rw [dif_pos hne]; exact Finset.max'_mem _ hne
        have hk_emb : HasEmb D B dir (π z0) (suffixSet hn π k) :=
          (Finset.mem_filter.mp hk_mem).2
        have hnk_mem : n - k ∈ prefIdxSet π' := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, ?_⟩
          rw [hpsi_zero, prefSet_rotRev_eq_suffixSet hn hk1 hkn (le_refl _)]
          rwa [Nat.sub_sub_self hkn]
        have hne' : (prefIdxSet π').Nonempty := ⟨n - k, hnk_mem⟩
        rw [dif_pos hne']
        apply le_antisymm
        · exact Finset.min'_le _ _ hnk_mem
        · by_contra hlt
          push Not at hlt
          set r := (prefIdxSet π').min' hne'
          have hr_mem : r ∈ prefIdxSet π' := Finset.min'_mem _ hne'
          have hr_emb : HasEmb D B dir (π' z0) (prefSet π' r) :=
            (Finset.mem_filter.mp hr_mem).2
          rw [hpsi_zero, prefSet_rotRev_eq_suffixSet hn hk1 hkn (le_of_lt hlt)] at hr_emb
          have hnr_mem : n - r ∈ sufSet π :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hr_emb⟩
          have hle : n - r ≤ k := by
            dsimp only [k, maxK]; rw [dif_pos hne]; exact Finset.le_max' _ _ hnr_mem
          omega
      · have hk_eq : k = 1 := by dsimp only [k, maxK]; rw [dif_neg hne]
        have hne' : ¬ (prefIdxSet π').Nonempty := by
          rintro ⟨r, hr⟩
          have hr_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
          have hr_emb := (Finset.mem_filter.mp hr).2
          rw [hpsi_zero, prefSet_rotRev_eq_suffixSet hn hk1 hkn (by omega)] at hr_emb
          exact hne ⟨n - r, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hr_emb⟩⟩
        rw [dif_neg hne', hk_eq]
    have hknr : n - minR π' = k := by rw [hminR_eq]; omega
    ext i
    simp only [psiInv, π', psi, Equiv.trans_apply]
    have heq : rotRev n (n - minR π') (by have := hminR_le π'; omega) (by omega) =
        rotRev n k hk1 hkn := by
      congr 1
    rw [heq, Equiv.apply_symm_apply]
  have hright : ∀ π', psi (psiInv π') = π' := by
    intro π'
    set r₀ := minR π'
    have hr₀ : r₀ ≤ n - 1 := hminR_le π'
    set k₀ := n - r₀
    have hk₀1 : 1 ≤ k₀ := by omega
    have hk₀n : k₀ ≤ n := by omega
    set π := psiInv π'
    have hπ'_eq : π' = (rotRev n k₀ hk₀1 hk₀n).trans π := by
      ext i; simp [π, psiInv, k₀, r₀]
    have hmaxK_eq : maxK π = k₀ := by
      dsimp only [maxK]
      by_cases hne' : (prefIdxSet π').Nonempty
      · have hr_mem : r₀ ∈ prefIdxSet π' := by
          dsimp only [r₀, minR]; rw [dif_pos hne']; exact Finset.min'_mem _ hne'
        have hr_emb : HasEmb D B dir (π' z0) (prefSet π' r₀) :=
          (Finset.mem_filter.mp hr_mem).2
        have hk₀_mem : k₀ ∈ sufSet π := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk₀1, hk₀n⟩, ?_⟩
          rw [hpsiInv_zero]
          have hset := prefSet_rotRev_eq_suffixSet hn hk₀1 hk₀n (show r₀ ≤ n - k₀ by omega) π
          rw [← hπ'_eq, show n - r₀ = k₀ from rfl] at hset
          rwa [← hset]
        have hne : (sufSet π).Nonempty := ⟨k₀, hk₀_mem⟩
        rw [dif_pos hne]
        apply le_antisymm
        · by_contra hgt
          push Not at hgt
          set k := (sufSet π).max' hne
          have hk_mem : k ∈ sufSet π := Finset.max'_mem _ hne
          have hk_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1
          have hk_emb := (Finset.mem_filter.mp hk_mem).2
          rw [hpsiInv_zero] at hk_emb
          have hset := prefSet_rotRev_eq_suffixSet hn hk₀1 hk₀n (show n - k ≤ n - k₀ by omega) π
          rw [← hπ'_eq, Nat.sub_sub_self hk_icc.2] at hset
          rw [← hset] at hk_emb
          have hnk_mem : n - k ∈ prefIdxSet π' :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hk_emb⟩
          have hle : r₀ ≤ n - k := by
            dsimp only [r₀, minR]; rw [dif_pos hne']; exact Finset.min'_le _ _ hnk_mem
          omega
        · exact Finset.le_max' _ _ hk₀_mem
      · have hr_eq : r₀ = n - 1 := by dsimp only [r₀, minR]; rw [dif_neg hne']
        have hk₀_eq : k₀ = 1 := by omega
        have hne : ¬ (sufSet π).Nonempty := by
          rintro ⟨k, hk⟩
          have hk_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
          have hk_emb := (Finset.mem_filter.mp hk).2
          rw [hpsiInv_zero] at hk_emb
          have hset := prefSet_rotRev_eq_suffixSet hn hk₀1 hk₀n (show n - k ≤ n - k₀ by omega) π
          rw [← hπ'_eq, Nat.sub_sub_self hk_icc.2] at hset
          rw [← hset] at hk_emb
          exact hne' ⟨n - k, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hk_emb⟩⟩
        rw [dif_neg hne, hk₀_eq]
    ext i
    simp only [psi, π, psiInv, Equiv.trans_apply]
    have heq : rotRev n (maxK (psiInv π')) (hmaxK_bounds _).1 (hmaxK_bounds _).2 =
        rotRev n k₀ hk₀1 hk₀n := by
      congr 1
    rw [heq]
    simp [k₀, r₀]
  refine ⟨⟨psi, psiInv, hleft, hright⟩, ?_⟩
  intro π v hA hB
  rcases hA with ⟨hadj, hembA⟩
  have hv0 : v ≠ π z0 := by
    intro hv
    rw [hv] at hadj
    cases dir <;> exact hloop (π z0) hadj
  set i := π.symm v
  have hi0 : i.1 ≠ 0 := by
    intro h
    apply hv0
    rw [← π.apply_symm_apply v]
    exact congrArg π (Fin.ext h)
  have hembB_suf : HasEmb D B dir (π z0) (suffixSet hn π (i.1 + 1)) := by
    have h1 := hB.2
    have hrev0 : ((revTailFin n).trans π) z0 = π z0 := by simp [z0, revTailFin_zero]
    rw [hrev0, prefixLT_revTail_eq_suffixSet hn π hv0] at h1
    exact h1
  have hi1_mem : i.1 + 1 ∈ sufSet π :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, i.2⟩, hembB_suf⟩
  have hne : (sufSet π).Nonempty := ⟨i.1 + 1, hi1_mem⟩
  set k := maxK π
  have hk1 : 1 ≤ k := (hmaxK_bounds π).1
  have hkn : k ≤ n := (hmaxK_bounds π).2
  have hik : i.1 + 1 ≤ k := by
    dsimp only [k, maxK]; rw [dif_pos hne]; exact Finset.le_max' _ _ hi1_mem
  have hk_embB : HasEmb D B dir (π z0) (suffixSet hn π k) := by
    have hm : k ∈ sufSet π := by
      dsimp only [k, maxK]; rw [dif_pos hne]; exact Finset.max'_mem _ hne
    exact (Finset.mem_filter.mp hm).2
  set π' := psi π
  have hπ'0 : π' z0 = π z0 := hpsi_zero π
  have hπ'v : (π'.symm v).1 = i.1 + (n - k) := by
    change ((rotRev n k hk1 hkn).symm i).1 = i.1 + (n - k)
    simp [rotRev, hi0, show i.1 < k by omega]
  change IsJumping hn D (.merge A B) dir π' v
  unfold IsJumping
  rw [show π' ⟨0, hn⟩ = π z0 from hπ'0]
  refine ⟨hadj, ?_⟩
  set SA := (prefixLT π i).erase (π z0)
  set SB := (suffixSet hn π k).erase (π z0)
  have hr_mem : π z0 ∈ prefixLT π' (π'.symm v) := by
    simp only [prefixLT, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fin.lt_def, hπ'v]
    have h0' : (π'.symm (π z0)).1 = 0 := by rw [← hπ'0, Equiv.symm_apply_apply]
    omega
  refine ⟨hr_mem, SA, SB, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hx0, hxlt⟩
    refine Finset.mem_erase.mpr ⟨hx0, ?_⟩
    simp only [prefixLT, Finset.mem_filter, Finset.mem_univ, true_and] at hxlt ⊢
    set j := π.symm x
    have hj0 : j.1 ≠ 0 := by
      intro h; apply hx0; rw [← π.apply_symm_apply x]; exact congrArg π (Fin.ext h)
    have hji : j.1 < i.1 := hxlt
    have hπ'x : (π'.symm x).1 = j.1 + (n - k) := by
      change ((rotRev n k hk1 hkn).symm j).1 = j.1 + (n - k)
      simp [rotRev, hj0, show j.1 < k by omega]
    rw [Fin.lt_def, hπ'x, hπ'v]; omega
  · intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hx0, hxsuf⟩
    refine Finset.mem_erase.mpr ⟨hx0, ?_⟩
    simp only [suffixSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hxsuf
    have hjk : k ≤ (π.symm x).1 := hxsuf.resolve_left hx0
    set j := π.symm x
    have hj0 : j.1 ≠ 0 := by omega
    have hπ'x : (π'.symm x).1 = n - j.1 := by
      change ((rotRev n k hk1 hkn).symm j).1 = n - j.1
      simp [rotRev, hj0, show ¬ (j.1 < k) by omega]
    simp only [prefixLT, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fin.lt_def, hπ'x, hπ'v]; omega
  · rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_erase.mp hxA with ⟨hx0, hxlt⟩
    rcases Finset.mem_erase.mp hxB with ⟨_, hxsuf⟩
    simp only [prefixLT, Finset.mem_filter, Finset.mem_univ, true_and] at hxlt
    simp only [suffixSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hxsuf
    have hjk : k ≤ (π.symm x).1 := hxsuf.resolve_left hx0
    have hji : (π.symm x).1 < i.1 := hxlt
    omega
  · have hA_eq : insert (π z0) SA = prefixLT π i :=
      Finset.insert_erase (HasEmb.mem_root hembA)
    rwa [hA_eq]
  · have hB_eq : insert (π z0) SB = suffixSet hn π k :=
      Finset.insert_erase (Finset.mem_insert_self _ _)
    rwa [hB_eq]

/-- Riordan–Scott Theorem 2 (jumping-edge bound for antidirected rooted trees in loopless
digraphs), stated in pure `ℕ` as a sum over all orderings `Fin |V| ≃ V`. -/
theorem jumping_sum_ge {V : Type} [Fintype V] [DecidableEq V]
    (hn : 0 < Fintype.card V) (D : Digraph V) (hloop : ∀ v, ¬ D.Adj v v)
    (t : RTree) (dir : Bool) :
    (Fintype.card V - 1).factorial *
        (∑ u : V, ({v : V | D.Adj u v} : Set V).ncard) ≤
      (∑ π : Fin (Fintype.card V) ≃ V,
        ({v : V | IsJumping hn D t dir π v} : Set V).ncard) +
      (t.size - 1) * (Fintype.card V).factorial := by
  classical
  let z0 : Fin (Fintype.card V) := ⟨0, hn⟩
  induction t generalizing dir with
  | single =>
      simp only [RTree.size, Nat.sub_self, zero_mul, add_zero]
      have heq : ∀ π : Fin (Fintype.card V) ≃ V,
          ({v : V | IsJumping hn D .single dir π v} : Set V).ncard =
          ({v : V | dirAdj D dir (π z0) v} : Set V).ncard := by
        intro π
        congr 1; ext v
        simp only [Set.mem_ofPred_eq, IsJumping, HasEmb, prefixLT, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.1
        · intro hadj
          refine ⟨hadj, ?_⟩
          have hv0 : v ≠ π z0 := by
            intro hv; rw [hv] at hadj; cases dir <;> exact hloop (π z0) hadj
          rw [Equiv.symm_apply_apply, Fin.lt_def]
          change 0 < (π.symm v).1
          have : (π.symm v).1 ≠ 0 := fun h =>
            hv0 (by rw [← π.apply_symm_apply v]; exact congrArg π (Fin.ext h))
          omega
      simp_rw [heq]
      rw [sum_equiv_first hn (fun u => ({v : V | dirAdj D dir u v} : Set V).ncard)]
      rw [sum_dirAdj_eq]
  | step A ih =>
      have hih := ih (!dir)
      rw [sum_jumping_eq_sum_spanning hn D hloop A (!dir)] at hih
      have hstep_pt : ∀ π : Fin (Fintype.card V) ≃ V,
          ({v : V | IsSpanning hn D A (!dir) π v} : Set V).ncard ≤
          ({v : V | IsJumping hn D (.step A) dir π v} : Set V).ncard + 1 := by
        intro π
        simp only [ncard_setOf_eq_card_filter]
        set Sp := Finset.univ.filter (fun v => IsSpanning hn D A (!dir) π v)
        set Jp := Finset.univ.filter (fun v => IsJumping hn D (.step A) dir π v)
        rcases Sp.eq_empty_or_nonempty with hSp | hSp
        · simp [hSp]
        · obtain ⟨s₀, hs₀, hmin⟩ := Finset.exists_min_image Sp (fun v => (π.symm v).1) hSp
          have hsub : Sp.erase s₀ ⊆ Jp := by
            intro v hv
            rcases Finset.mem_erase.mp hv with ⟨hvs, hvSp⟩
            have hs_sp : IsSpanning hn D A (!dir) π s₀ := (Finset.mem_filter.mp hs₀).2
            have hv_sp : IsSpanning hn D A (!dir) π v := (Finset.mem_filter.mp hvSp).2
            have hle : (π.symm s₀).1 ≤ (π.symm v).1 := hmin v hvSp
            have hne_idx : (π.symm s₀).1 ≠ (π.symm v).1 :=
              fun h => hvs (π.symm.injective (Fin.ext h)).symm
            have hlt : π.symm s₀ < π.symm v := by rw [Fin.lt_def]; omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
            have hadj_v : dirAdj D dir (π z0) v := by simpa using hv_sp.1
            have hadj_s : dirAdj D dir (π z0) s₀ := by simpa using hs_sp.1
            have hv0 : v ≠ π z0 := by
              intro h; rw [h] at hadj_v; cases dir <;> exact hloop (π z0) hadj_v
            have hs0 : s₀ ≠ π z0 := by
              intro h; rw [h] at hadj_s; cases dir <;> exact hloop (π z0) hadj_s
            refine ⟨hadj_v, ?_, s₀, ?_, hadj_s, ?_⟩
            · simp only [prefixLT, Finset.mem_filter, Finset.mem_univ, true_and,
                Equiv.symm_apply_apply, Fin.lt_def]
              have : (π.symm v).1 ≠ 0 := fun h =>
                hv0 (by rw [← π.apply_symm_apply v]; exact congrArg π (Fin.ext h))
              omega
            · exact Finset.mem_erase.mpr ⟨hs0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
            · apply HasEmb.mono _ hs_sp.2
              intro x hx
              rcases Finset.mem_erase.mp hx with ⟨hx0, hxle⟩
              refine Finset.mem_erase.mpr ⟨hx0, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxle
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hxle hlt⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hs₀] at hcard
          have hpos : 1 ≤ Sp.card := Finset.card_pos.mpr hSp
          omega
      have hsum_step :
          ∑ π : Fin (Fintype.card V) ≃ V, ({v : V | IsSpanning hn D A (!dir) π v} : Set V).ncard ≤
          (∑ π : Fin (Fintype.card V) ≃ V,
            ({v : V | IsJumping hn D (.step A) dir π v} : Set V).ncard) +
            (Fintype.card V).factorial := by
        calc ∑ π : Fin (Fintype.card V) ≃ V,
                ({v : V | IsSpanning hn D A (!dir) π v} : Set V).ncard
            ≤ ∑ π : Fin (Fintype.card V) ≃ V,
                (({v : V | IsJumping hn D (.step A) dir π v} : Set V).ncard + 1) :=
              Finset.sum_le_sum (fun π _ => hstep_pt π)
          _ = (∑ π : Fin (Fintype.card V) ≃ V,
                ({v : V | IsJumping hn D (.step A) dir π v} : Set V).ncard) +
              (Finset.univ : Finset (Fin (Fintype.card V) ≃ V)).card := by
              rw [Finset.sum_add_distrib]; simp
          _ = (∑ π : Fin (Fintype.card V) ≃ V,
                ({v : V | IsJumping hn D (.step A) dir π v} : Set V).ncard) +
              (Fintype.card V).factorial := by
              rw [Finset.card_univ, Fintype.card_equiv (Fintype.equivFin V).symm, Fintype.card_fin]
      have hApos := A.size_pos
      have hsz : (RTree.step A).size - 1 = (A.size - 1) + 1 := by simp [RTree.size]; omega
      rw [hsz, add_mul, one_mul]
      omega
  | merge A B ihA ihB =>
      have hA := ihA dir
      have hB := ihB dir
      have hrev_inv : ∀ i : Fin (Fintype.card V),
          revTailFin (Fintype.card V) (revTailFin (Fintype.card V) i) = i :=
        (revTailFin (Fintype.card V)).left_inv
      let revPerm : Equiv.Perm (Fin (Fintype.card V) ≃ V) :=
        { toFun := fun π => (revTailFin (Fintype.card V)).trans π
          invFun := fun π => (revTailFin (Fintype.card V)).trans π
          left_inv := fun π => by ext i; exact congrArg π (hrev_inv i)
          right_inv := fun π => by ext i; exact congrArg π (hrev_inv i) }
      have hB_rev :
          ∑ π : Fin (Fintype.card V) ≃ V,
            ({v : V | IsJumping hn D B dir ((revTailFin (Fintype.card V)).trans π) v} : Set V).ncard =
          ∑ π : Fin (Fintype.card V) ≃ V,
            ({v : V | IsJumping hn D B dir π v} : Set V).ncard :=
        Fintype.sum_equiv revPerm _ _ (fun _ => rfl)
      obtain ⟨e, he⟩ := exists_merge_perm hn D hloop A B dir
      have hpt : ∀ π : Fin (Fintype.card V) ≃ V,
          ({v : V | IsJumping hn D A dir π v} : Set V).ncard +
            ({v : V | IsJumping hn D B dir ((revTailFin (Fintype.card V)).trans π) v} : Set V).ncard ≤
          ({v : V | dirAdj D dir (π z0) v} : Set V).ncard +
            ({v : V | IsJumping hn D (.merge A B) dir (e π) v} : Set V).ncard := by
        intro π
        simp only [ncard_setOf_eq_card_filter]
        set L := Finset.univ.filter (fun v => IsJumping hn D A dir π v)
        set R := Finset.univ.filter (fun v =>
          IsJumping hn D B dir ((revTailFin (Fintype.card V)).trans π) v)
        set N := Finset.univ.filter (fun v => dirAdj D dir (π z0) v)
        set J := Finset.univ.filter (fun v => IsJumping hn D (.merge A B) dir (e π) v)
        have hU : L ∪ R ⊆ N := by
          intro v hv
          rcases Finset.mem_union.mp hv with hL | hR
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hL).2.1⟩
          · have h1 := (Finset.mem_filter.mp hR).2.1
            have h0 : ((revTailFin (Fintype.card V)).trans π) z0 = π z0 := by
              simp [z0, revTailFin_zero]
            rw [h0] at h1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        have hI : L ∩ R ⊆ J := by
          intro v hv
          rcases Finset.mem_inter.mp hv with ⟨hL, hR⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            he π v (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hR).2⟩
        have hinc := Finset.card_union_add_card_inter L R
        have h1 := Finset.card_le_card hU
        have h2 := Finset.card_le_card hI
        omega
      have hsum_pt :
          (∑ π : Fin (Fintype.card V) ≃ V, ({v : V | IsJumping hn D A dir π v} : Set V).ncard) +
            (∑ π : Fin (Fintype.card V) ≃ V,
              ({v : V | IsJumping hn D B dir ((revTailFin (Fintype.card V)).trans π) v} : Set V).ncard) ≤
          (∑ π : Fin (Fintype.card V) ≃ V, ({v : V | dirAdj D dir (π z0) v} : Set V).ncard) +
            (∑ π : Fin (Fintype.card V) ≃ V,
              ({v : V | IsJumping hn D (.merge A B) dir (e π) v} : Set V).ncard) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun π _ => hpt π)
      have hN_sum :
          ∑ π : Fin (Fintype.card V) ≃ V, ({v : V | dirAdj D dir (π z0) v} : Set V).ncard =
          (Fintype.card V - 1).factorial * (∑ u : V, ({v : V | D.Adj u v} : Set V).ncard) := by
        rw [sum_equiv_first hn (fun u => ({v : V | dirAdj D dir u v} : Set V).ncard),
          sum_dirAdj_eq]
      have hJ_sum :
          ∑ π : Fin (Fintype.card V) ≃ V,
            ({v : V | IsJumping hn D (.merge A B) dir (e π) v} : Set V).ncard =
          ∑ π : Fin (Fintype.card V) ≃ V,
            ({v : V | IsJumping hn D (.merge A B) dir π v} : Set V).ncard :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [hB_rev, hN_sum, hJ_sum] at hsum_pt
      have hApos := A.size_pos
      have hBpos := B.size_pos
      have hsz : (RTree.merge A B).size - 1 = (A.size - 1) + (B.size - 1) := by
        simp [RTree.size]; omega
      rw [hsz, add_mul]
      omega

/-! ### Converting an antidirected `IsOrientedTree` into an `RTree` -/

private def liftWalk {α : Type} {G : SimpleGraph α} {S : Set α} :
    ∀ {a b : α} (w : G.Walk a b) (ha : a ∈ S) (hb : b ∈ S),
      (∀ z ∈ w.support, z ∈ S) → (G.induce S).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons h q, ha, hb, hw =>
      let hc := hw _ (by simp)
      .cons (show (G.induce S).Adj ⟨_, ha⟩ ⟨_, hc⟩ from h)
        (liftWalk q hc hb (fun z hz => hw z (by simp [hz])))

private def unliftWalk {α : Type} {G : SimpleGraph α} {S : Set α} :
    ∀ {a b : S}, (G.induce S).Walk a b → G.Walk a.1 b.1
  | _, _, .nil => .nil
  | _, _, .cons h q => .cons (show G.Adj _ _ from h) (unliftWalk q)

private lemma unliftWalk_support {α : Type} {G : SimpleGraph α} {S : Set α}
    {a b : S} (w : (G.induce S).Walk a b) :
    (unliftWalk w).support = w.support.map Subtype.val := by
  induction w with
  | nil => rfl
  | cons _ q ih =>
      change _ :: (unliftWalk q).support = _ :: q.support.map Subtype.val
      rw [ih]

private lemma unliftWalk_isPath {α : Type} {G : SimpleGraph α} {S : Set α}
    {a b : S} {w : (G.induce S).Walk a b} (hw : w.IsPath) :
    (unliftWalk w).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, unliftWalk_support]
  exact hw.support_nodup.map Subtype.val_injective

private lemma end_mem_support_tail_of_ne {α : Type} {G : SimpleGraph α}
    {u v : α} (w : G.Walk u v) (huv : u ≠ v) : v ∈ w.support.tail := by
  cases w with
  | nil => exact absurd rfl huv
  | cons _ q => exact SimpleGraph.Walk.end_mem_support q

private lemma internal_vertex_two_neighbors {α : Type} {G : SimpleGraph α}
    {a b x : α} {p : G.Walk a b} (hp : p.IsPath)
    (hx : x ∈ p.support) (hxa : x ≠ a) (hxb : x ≠ b) :
    ∃ y₁ y₂ : α, y₁ ≠ y₂ ∧ G.Adj x y₁ ∧ G.Adj x y₂ := by
  induction p with
  | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact absurd hx hxa
  | @cons a c b h q ih =>
      have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      have haq : a ∉ q.support := hnd.1
      have hq : q.IsPath := by rw [SimpleGraph.Walk.isPath_def]; exact hnd.2
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hxq
      · exact absurd rfl hxa
      · by_cases hxc : x = c
        · subst hxc
          cases q with
          | nil => exact absurd rfl hxb
          | @cons _ d _ h' q' =>
              have hda : a ≠ d := fun heq => haq (by simp [heq])
              exact ⟨a, d, hda, h.symm, h'⟩
        · exact ih hq hxq hxc hxb

private lemma tree_to_rtree {k : ℕ} {T : Digraph (Fin k)}
    (hT : IsOrientedTree T) (hanti : ∀ a b c, T.Adj a b → ¬ T.Adj b c) :
    ∀ (W : Finset (Fin k)) (r : Fin k) (hr : r ∈ W) (dir : Bool),
      ((SimpleGraph.fromRel T.Adj).induce (W : Set (Fin k))).Connected →
      (∀ x ∈ W, (SimpleGraph.fromRel T.Adj).Adj r x → dirAdj T dir r x) →
      ∃ t : RTree, t.size = W.card ∧
        ∀ {V : Type} [DecidableEq V] (D : Digraph V) (v : V) (S : Finset V),
          HasEmb D t dir v S →
          ∃ f : ↥W → V, Function.Injective f ∧ f ⟨r, hr⟩ = v ∧
            (∀ x, f x ∈ S) ∧ (∀ a b : ↥W, T.Adj a.1 b.1 → D.Adj (f a) (f b)) := by
  classical
  set G := SimpleGraph.fromRel T.Adj
  intro W
  induction W using Finset.strongInduction with
  | H W ih =>
    intro r hr dir hconn hdir
    set N := W.filter (fun x => G.Adj r x)
    by_cases hN0 : N.card = 0
    · have hW_eq : W = {r} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hxr
          obtain ⟨w⟩ := hconn ⟨r, hr⟩ ⟨x, hx⟩
          cases w with
          | nil => exact hxr rfl
          | @cons _ y _ hadj _ =>
              have hyN : y.1 ∈ N := Finset.mem_filter.mpr ⟨y.2, hadj⟩
              have hpos := Finset.card_pos.mpr ⟨y.1, hyN⟩
              omega
        · rintro rfl; exact hr
      refine ⟨.single, by rw [hW_eq]; simp [RTree.size], ?_⟩
      intro V _ D v S hemb
      refine ⟨fun _ => v, ?_, rfl, fun _ => hemb, ?_⟩
      · intro a b _
        apply Subtype.ext
        have ha : a.1 = r := by simpa [hW_eq] using a.2
        have hb : b.1 = r := by simpa [hW_eq] using b.2
        rw [ha, hb]
      · intro a b hab
        have ha : a.1 = r := by simpa [hW_eq] using a.2
        have hb : b.1 = r := by simpa [hW_eq] using b.2
        rw [ha, hb] at hab
        exact absurd hab (hT.1 r r hab)
    · by_cases hN1 : N.card = 1
      · obtain ⟨s, hsN⟩ := Finset.card_eq_one.mp hN1
        have hs_mem : s ∈ N := by rw [hsN]; exact Finset.mem_singleton_self s
        have hsW : s ∈ W := (Finset.mem_filter.mp hs_mem).1
        have hrs : G.Adj r s := (Finset.mem_filter.mp hs_mem).2
        have hsr : s ≠ r := hrs.ne.symm
        have hdir_rs : dirAdj T dir r s := hdir s hsW hrs
        set W' := W.erase r
        have hsW' : s ∈ W' := Finset.mem_erase.mpr ⟨hsr, hsW⟩
        have hconn' : (G.induce (W' : Set (Fin k))).Connected := by
          have : Nonempty (W' : Set (Fin k)) := ⟨⟨s, hsW'⟩⟩
          refine ⟨fun a b => ?_⟩
          obtain ⟨w⟩ := hconn ⟨a.1, (Finset.mem_erase.mp a.2).2⟩
            ⟨b.1, (Finset.mem_erase.mp b.2).2⟩
          set p := w.toPath
          have hr_not : (⟨r, hr⟩ : (W : Set (Fin k))) ∉ p.1.support := by
            intro hmem
            have hra : (⟨r, hr⟩ : (W : Set (Fin k))) ≠ ⟨a.1, (Finset.mem_erase.mp a.2).2⟩ :=
              fun h => (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val h).symm
            have hrb : (⟨r, hr⟩ : (W : Set (Fin k))) ≠ ⟨b.1, (Finset.mem_erase.mp b.2).2⟩ :=
              fun h => (Finset.mem_erase.mp b.2).1 (congrArg Subtype.val h).symm
            obtain ⟨y₁, y₂, hyne, hy1, hy2⟩ :=
              internal_vertex_two_neighbors p.2 hmem hra hrb
            have h1 : y₁.1 ∈ N := Finset.mem_filter.mpr ⟨y₁.2, hy1⟩
            have h2 : y₂.1 ∈ N := Finset.mem_filter.mpr ⟨y₂.2, hy2⟩
            rw [hsN, Finset.mem_singleton] at h1 h2
            exact hyne (Subtype.ext (h1.trans h2.symm))
          have hsub : ∀ z ∈ (unliftWalk p.1).support, z ∈ (W' : Set (Fin k)) := by
            intro z hz
            rw [unliftWalk_support, List.mem_map] at hz
            rcases hz with ⟨u, hu, rfl⟩
            have hur : u.1 ≠ r := fun h =>
              hr_not ((show u = ⟨r, hr⟩ from Subtype.ext h) ▸ hu)
            exact Finset.mem_erase.mpr ⟨hur, u.2⟩
          exact ⟨liftWalk (unliftWalk p.1) a.2 b.2 hsub⟩
        have hdir' : ∀ x ∈ W', G.Adj s x → dirAdj T (!dir) s x := by
          intro x _ hsx
          rcases hsx.2 with h1 | h2
          · cases dir
            · exact h1
            · exact absurd h1 (hanti r s x hdir_rs)
          · cases dir
            · exact absurd hdir_rs (hanti x s r h2)
            · exact h2
        obtain ⟨A, hAsize, hAemb⟩ := ih W' (Finset.erase_ssubset hr) s hsW' (!dir) hconn' hdir'
        refine ⟨.step A, ?_, ?_⟩
        · simp only [RTree.size, hAsize]
          have := Finset.card_erase_add_one hr
          omega
        · intro V _ D v S hemb
          rcases hemb with ⟨hvS, vs, hvs, hadj_vs, hA⟩
          obtain ⟨fA, hfA_inj, hfA_s, hfA_mem, hfA_adj⟩ := hAemb D vs (S.erase v) hA
          let f : ↥W → V := fun x =>
            if hx : x.1 = r then v else fA ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
          have hf_r : f ⟨r, hr⟩ = v := by simp [f]
          have hf_ne : ∀ x : ↥W, x.1 ≠ r → f x ∈ S.erase v := by
            intro x hx
            simp only [f, dif_neg hx]
            exact hfA_mem _
          refine ⟨f, ?_, hf_r, ?_, ?_⟩
          · intro a b hab
            by_cases ha : a.1 = r <;> by_cases hb : b.1 = r
            · exact Subtype.ext (ha.trans hb.symm)
            · have hm := hf_ne b hb
              have hfa : f a = v := by simp [f, ha]
              rw [hfa] at hab
              rw [← hab] at hm
              exact absurd rfl (Finset.mem_erase.mp hm).1
            · have hm := hf_ne a ha
              have hfb : f b = v := by simp [f, hb]
              rw [hfb] at hab
              rw [hab] at hm
              exact absurd rfl (Finset.mem_erase.mp hm).1
            · simp only [f, dif_neg ha, dif_neg hb] at hab
              exact Subtype.ext (congrArg (fun z : ↥W' => z.1) (hfA_inj hab))
          · intro x
            by_cases hx : x.1 = r
            · simp [f, hx, hvS]
            · exact (Finset.mem_erase.mp (hf_ne x hx)).2
          · intro a b hab
            have hne : a.1 ≠ b.1 := fun h => hT.1 a.1 a.1 (h ▸ hab) (h ▸ hab)
            by_cases ha : a.1 = r
            · have hb : b.1 ≠ r := fun h => hne (ha.trans h.symm)
              have hrb : G.Adj r b.1 := ⟨by rwa [← ha], Or.inl (ha ▸ hab)⟩
              have hb_eq : b.1 = s := by
                have : b.1 ∈ N := Finset.mem_filter.mpr ⟨b.2, hrb⟩
                rwa [hsN, Finset.mem_singleton] at this
              have hdir_true : dir = true := by
                cases h : dir
                · rw [h] at hdir_rs
                  exact absurd (ha ▸ hb_eq ▸ hab) (hT.1 s r hdir_rs)
                · rfl
              simp only [f, dif_pos ha, dif_neg hb]
              have hfs : fA ⟨b.1, Finset.mem_erase.mpr ⟨hb, b.2⟩⟩ = vs := by
                have : (⟨b.1, Finset.mem_erase.mpr ⟨hb, b.2⟩⟩ : ↥W') = ⟨s, hsW'⟩ :=
                  Subtype.ext hb_eq
                rw [this, hfA_s]
              rw [hfs]
              simpa [dirAdj, hdir_true] using hadj_vs
            · by_cases hb : b.1 = r
              · have har : G.Adj r a.1 := ⟨Ne.symm ha, Or.inr (hb ▸ hab)⟩
                have ha_eq : a.1 = s := by
                  have : a.1 ∈ N := Finset.mem_filter.mpr ⟨a.2, har⟩
                  rwa [hsN, Finset.mem_singleton] at this
                have hdir_false : dir = false := by
                  cases h : dir
                  · rfl
                  · rw [h] at hdir_rs
                    exact absurd (ha_eq ▸ hb ▸ hab) (hT.1 r s hdir_rs)
                simp only [f, dif_neg ha, dif_pos hb]
                have hfs : fA ⟨a.1, Finset.mem_erase.mpr ⟨ha, a.2⟩⟩ = vs := by
                  have : (⟨a.1, Finset.mem_erase.mpr ⟨ha, a.2⟩⟩ : ↥W') = ⟨s, hsW'⟩ :=
                    Subtype.ext ha_eq
                  rw [this, hfA_s]
                rw [hfs]
                simpa [dirAdj, hdir_false] using hadj_vs
              · simp only [f, dif_neg ha, dif_neg hb]
                exact hfA_adj ⟨a.1, Finset.mem_erase.mpr ⟨ha, a.2⟩⟩
                  ⟨b.1, Finset.mem_erase.mpr ⟨hb, b.2⟩⟩ hab
      · have hN2 : 2 ≤ N.card := by omega
        obtain ⟨c, hcN, c', hc'N, hcc'⟩ := Finset.one_lt_card.mp (by omega : 1 < N.card)
        have hcW : c ∈ W := (Finset.mem_filter.mp hcN).1
        have hrc : G.Adj r c := (Finset.mem_filter.mp hcN).2
        have hc'W : c' ∈ W := (Finset.mem_filter.mp hc'N).1
        have hrc' : G.Adj r c' := (Finset.mem_filter.mp hc'N).2
        set W' := W.erase r
        have hcW' : c ∈ W' := Finset.mem_erase.mpr ⟨hrc.ne.symm, hcW⟩
        have hc'W' : c' ∈ W' := Finset.mem_erase.mpr ⟨hrc'.ne.symm, hc'W⟩
        set G' := G.induce (W' : Set (Fin k))
        set C₁ := W'.filter (fun x => ∃ hx : x ∈ W', G'.Reachable ⟨c, hcW'⟩ ⟨x, hx⟩)
        set C₂ := W' \ C₁
        have hc_in_C1 : c ∈ C₁ :=
          Finset.mem_filter.mpr ⟨hcW', ⟨hcW', SimpleGraph.Reachable.refl _⟩⟩
        have hc'_not_C1 : c' ∉ C₁ := by
          intro hmem
          rcases (Finset.mem_filter.mp hmem).2 with ⟨_, hreach⟩
          obtain ⟨w⟩ := hreach
          set p := w.toPath
          have hpG : (unliftWalk p.1).IsPath := unliftWalk_isPath p.2
          have hr_not_p : r ∉ (unliftWalk p.1).support := by
            rw [unliftWalk_support, List.mem_map]
            rintro ⟨u, _, hu⟩
            exact (Finset.mem_erase.mp u.2).1 hu
          let q : G.Walk c c' := Walk.cons hrc.symm (Walk.cons hrc' Walk.nil)
          have hq : q.IsPath := by
            rw [SimpleGraph.Walk.isPath_def]
            simp [q, hrc.ne.symm, hrc'.ne, hcc']
          have hpq : unliftWalk p.1 = q :=
            (hT.2.existsUnique_path c c').unique hpG hq
          have hr_in_q : r ∈ q.support := by simp [q]
          exact hr_not_p (hpq ▸ hr_in_q)
        have hc'_in_C2 : c' ∈ C₂ := Finset.mem_sdiff.mpr ⟨hc'W', hc'_not_C1⟩
        have hC1_sub : C₁ ⊆ W' := Finset.filter_subset _ _
        have hC2_sub : C₂ ⊆ W' := Finset.sdiff_subset
        have hno_cross : ∀ x ∈ C₁, ∀ y ∈ C₂, ¬ G.Adj x y := by
          intro x hx1 y hy2 hxy
          rcases (Finset.mem_filter.mp hx1).2 with ⟨hxW', hreach⟩
          have hyW' : y ∈ W' := (Finset.mem_sdiff.mp hy2).1
          have hreach_y : G'.Reachable ⟨c, hcW'⟩ ⟨y, hyW'⟩ :=
            hreach.trans ⟨SimpleGraph.Walk.cons
              (show G'.Adj ⟨x, hxW'⟩ ⟨y, hyW'⟩ from hxy) SimpleGraph.Walk.nil⟩
          exact (Finset.mem_sdiff.mp hy2).2 (Finset.mem_filter.mpr ⟨hyW', ⟨hyW', hreach_y⟩⟩)
        set W₁ := insert r C₁
        set W₂ := insert r C₂
        have hr_not_C1 : r ∉ C₁ := fun h => (Finset.mem_erase.mp (hC1_sub h)).1 rfl
        have hr_not_C2 : r ∉ C₂ := fun h => (Finset.mem_erase.mp (hC2_sub h)).1 rfl
        have hW1_sub : W₁ ⊆ W := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hr
          · exact (Finset.mem_erase.mp (hC1_sub hx1)).2
        have hW2_sub : W₂ ⊆ W := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact hr
          · exact (Finset.mem_erase.mp (hC2_sub hx2)).2
        have hW1_ssub : W₁ ⊂ W :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hW1_sub, fun h => by
            have : c' ∈ W₁ := h ▸ hc'W
            rcases Finset.mem_insert.mp this with h1 | h2
            · exact hrc'.ne h1.symm
            · exact hc'_not_C1 h2⟩
        have hW2_ssub : W₂ ⊂ W :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hW2_sub, fun h => by
            have : c ∈ W₂ := h ▸ hcW
            rcases Finset.mem_insert.mp this with h1 | h2
            · exact hrc.ne h1.symm
            · exact (Finset.mem_sdiff.mp h2).2 hc_in_C1⟩
        have hconn1 : (G.induce (W₁ : Set (Fin k))).Connected := by
          have hto_r : ∀ x : (W₁ : Set (Fin k)),
              (G.induce (W₁ : Set (Fin k))).Reachable ⟨r, Finset.mem_insert_self _ _⟩ x := by
            intro x
            rcases Finset.mem_insert.mp x.2 with hxr | hx1
            · have : x = ⟨r, Finset.mem_insert_self _ _⟩ := Subtype.ext hxr
              rw [this]
            · rcases (Finset.mem_filter.mp hx1).2 with ⟨hxW', hreach⟩
              obtain ⟨w⟩ := hreach
              have hw_sub : ∀ z ∈ (unliftWalk w).support, z ∈ (W₁ : Set (Fin k)) := by
                intro z hz
                rw [unliftWalk_support, List.mem_map] at hz
                rcases hz with ⟨u, hu, rfl⟩
                have hcu : G'.Reachable ⟨c, hcW'⟩ u := ⟨w.takeUntil u hu⟩
                exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨u.2, ⟨u.2, hcu⟩⟩)
              have hcW1 : c ∈ W₁ := Finset.mem_insert_of_mem hc_in_C1
              have w1 := liftWalk (unliftWalk w) hcW1 x.2 hw_sub
              exact ⟨SimpleGraph.Walk.cons
                (show (G.induce (W₁ : Set (Fin k))).Adj
                  ⟨r, Finset.mem_insert_self _ _⟩ ⟨c, hcW1⟩ from hrc) w1⟩
          exact ⟨fun a b => (hto_r a).symm.trans (hto_r b)⟩
        have hconn2 : (G.induce (W₂ : Set (Fin k))).Connected := by
          have hto_r : ∀ x : (W₂ : Set (Fin k)),
              (G.induce (W₂ : Set (Fin k))).Reachable x ⟨r, Finset.mem_insert_self _ _⟩ := by
            intro x
            rcases Finset.mem_insert.mp x.2 with hxr | hx2
            · have : x = ⟨r, Finset.mem_insert_self _ _⟩ := Subtype.ext hxr
              rw [this]
            · obtain ⟨w⟩ := hconn ⟨x.1, hW2_sub x.2⟩ ⟨r, hr⟩
              set p := w.toPath
              have hw_sub : ∀ z ∈ (unliftWalk p.1).support, z ∈ (W₂ : Set (Fin k)) := by
                intro z hz
                rw [unliftWalk_support, List.mem_map] at hz
                rcases hz with ⟨u, hu, rfl⟩
                by_cases hur : u.1 = r
                · exact hur ▸ Finset.mem_insert_self _ _
                · have huW' : u.1 ∈ W' := Finset.mem_erase.mpr ⟨hur, u.2⟩
                  refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨huW', ?_⟩)
                  intro hu1
                  set q := p.1.takeUntil u hu
                  have hr_not_q : (⟨r, hr⟩ : (W : Set (Fin k))) ∉ q.support := by
                    intro hru
                    have hsplit := SimpleGraph.Walk.take_spec p.1 hu
                    have hnd := p.2.support_nodup
                    have hsupp : p.1.support = q.support ++ (p.1.dropUntil u hu).support.tail := by
                      have := congrArg SimpleGraph.Walk.support hsplit
                      rw [SimpleGraph.Walk.support_append] at this
                      exact this.symm
                    have hr_in_tail : (⟨r, hr⟩ : (W : Set (Fin k))) ∈
                        (p.1.dropUntil u hu).support.tail :=
                      end_mem_support_tail_of_ne (p.1.dropUntil u hu)
                        (fun h => hur (congrArg Subtype.val h))
                    rw [hsupp, List.nodup_append] at hnd
                    exact hnd.2.2 _ hru _ hr_in_tail rfl
                  have hq_sub : ∀ y ∈ (unliftWalk q).support, y ∈ (W' : Set (Fin k)) := by
                    intro y hy
                    rw [unliftWalk_support, List.mem_map] at hy
                    rcases hy with ⟨v, hv, rfl⟩
                    have hvr : v.1 ≠ r := fun h =>
                      hr_not_q ((show v = ⟨r, hr⟩ from Subtype.ext h) ▸ hv)
                    exact Finset.mem_erase.mpr ⟨hvr, v.2⟩
                  have hxu : G'.Reachable ⟨x.1, (Finset.mem_sdiff.mp hx2).1⟩ ⟨u.1, huW'⟩ :=
                    ⟨liftWalk (unliftWalk q) (Finset.mem_sdiff.mp hx2).1 huW' hq_sub⟩
                  rcases (Finset.mem_filter.mp hu1).2 with ⟨_, hcu⟩
                  exact (Finset.mem_sdiff.mp hx2).2
                    (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx2).1,
                      ⟨(Finset.mem_sdiff.mp hx2).1, hcu.trans hxu.symm⟩⟩)
              exact ⟨liftWalk (unliftWalk p.1) x.2 (Finset.mem_insert_self _ _) hw_sub⟩
          exact ⟨fun a b => (hto_r a).trans (hto_r b).symm⟩
        obtain ⟨A, hAsize, hAemb⟩ :=
          ih W₁ hW1_ssub r (Finset.mem_insert_self _ _) dir hconn1
            (fun x hx => hdir x (hW1_sub hx))
        obtain ⟨B, hBsize, hBemb⟩ :=
          ih W₂ hW2_ssub r (Finset.mem_insert_self _ _) dir hconn2
            (fun x hx => hdir x (hW2_sub hx))
        refine ⟨.merge A B, ?_, ?_⟩
        · simp only [RTree.size, hAsize, hBsize]
          have h1 : W₁.card = C₁.card + 1 := Finset.card_insert_of_notMem hr_not_C1
          have h2 : W₂.card = C₂.card + 1 := Finset.card_insert_of_notMem hr_not_C2
          have h3 : C₁.card + C₂.card = W'.card := by
            rw [add_comm]
            exact Finset.card_sdiff_add_card_eq_card hC1_sub
          have h4 : W'.card + 1 = W.card := Finset.card_erase_add_one hr
          omega
        · intro V _ D v S hemb
          rcases hemb with ⟨hvS, SA, SB, hSA, hSB, hdisj, hA, hB⟩
          obtain ⟨fA, hfA_inj, hfA_r, hfA_mem, hfA_adj⟩ := hAemb D v (insert v SA) hA
          obtain ⟨fB, hfB_inj, hfB_r, hfB_mem, hfB_adj⟩ := hBemb D v (insert v SB) hB
          have hv_not_SA : v ∉ SA := fun h => (Finset.mem_erase.mp (hSA h)).1 rfl
          have hv_not_SB : v ∉ SB := fun h => (Finset.mem_erase.mp (hSB h)).1 rfl
          have hfA_SA : ∀ x : ↥W₁, x.1 ≠ r → fA x ∈ SA := by
            intro x hxr
            have hm := hfA_mem x
            rcases Finset.mem_insert.mp hm with hfv | hSAx
            · exfalso
              have := hfA_inj (hfv.trans hfA_r.symm)
              exact hxr (congrArg Subtype.val this)
            · exact hSAx
          have hfB_SB : ∀ x : ↥W₂, x.1 ≠ r → fB x ∈ SB := by
            intro x hxr
            have hm := hfB_mem x
            rcases Finset.mem_insert.mp hm with hfv | hSBx
            · exfalso
              have := hfB_inj (hfv.trans hfB_r.symm)
              exact hxr (congrArg Subtype.val this)
            · exact hSBx
          let f : ↥W → V := fun x =>
            if hx : x.1 ∈ W₁ then fA ⟨x.1, hx⟩
            else fB ⟨x.1, by
              have hxr : x.1 ≠ r := fun h => hx (h ▸ Finset.mem_insert_self _ _)
              have hxW' : x.1 ∈ W' := Finset.mem_erase.mpr ⟨hxr, x.2⟩
              have hxC1 : x.1 ∉ C₁ := fun h => hx (Finset.mem_insert_of_mem h)
              exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hxW', hxC1⟩)⟩
          have hf_r : f ⟨r, hr⟩ = v := by
            have hr1 : r ∈ W₁ := Finset.mem_insert_self _ _
            simp only [f, dif_pos hr1]
            exact hfA_r
          refine ⟨f, ?_, hf_r, ?_, ?_⟩
          · intro a b hab
            by_cases ha : a.1 ∈ W₁ <;> by_cases hb : b.1 ∈ W₁
            · simp only [f, dif_pos ha, dif_pos hb] at hab
              exact Subtype.ext (congrArg (fun z : ↥W₁ => z.1) (hfA_inj hab))
            · exfalso
              have hbr : b.1 ≠ r := fun h => hb (h ▸ Finset.mem_insert_self _ _)
              have hB_in : f b ∈ SB := by
                simp only [f, dif_neg hb]
                exact hfB_SB _ hbr
              by_cases har : a.1 = r
              · have hA_eq : f a = v := by
                  simp only [f, dif_pos ha]
                  have : (⟨a.1, ha⟩ : ↥W₁) = ⟨r, Finset.mem_insert_self _ _⟩ := Subtype.ext har
                  rw [this, hfA_r]
                rw [← hab, hA_eq] at hB_in
                exact hv_not_SB hB_in
              · have hA_in : f a ∈ SA := by
                  simp only [f, dif_pos ha]
                  exact hfA_SA _ har
                rw [hab] at hA_in
                exact Finset.disjoint_left.mp hdisj hA_in hB_in
            · exfalso
              have har : a.1 ≠ r := fun h => ha (h ▸ Finset.mem_insert_self _ _)
              have hB_in : f a ∈ SB := by
                simp only [f, dif_neg ha]
                exact hfB_SB _ har
              by_cases hbr : b.1 = r
              · have hA_eq : f b = v := by
                  simp only [f, dif_pos hb]
                  have : (⟨b.1, hb⟩ : ↥W₁) = ⟨r, Finset.mem_insert_self _ _⟩ := Subtype.ext hbr
                  rw [this, hfA_r]
                rw [hab, hA_eq] at hB_in
                exact hv_not_SB hB_in
              · have hA_in : f b ∈ SA := by
                  simp only [f, dif_pos hb]
                  exact hfA_SA _ hbr
                rw [← hab] at hA_in
                exact Finset.disjoint_left.mp hdisj hA_in hB_in
            · simp only [f, dif_neg ha, dif_neg hb] at hab
              exact Subtype.ext (congrArg (fun z : ↥W₂ => z.1) (hfB_inj hab))
          · intro x
            by_cases hx : x.1 ∈ W₁
            · simp only [f, dif_pos hx]
              rcases Finset.mem_insert.mp (hfA_mem ⟨x.1, hx⟩) with h | h
              · exact h ▸ hvS
              · exact (Finset.mem_erase.mp (hSA h)).2
            · simp only [f, dif_neg hx]
              rcases Finset.mem_insert.mp (hfB_mem _) with h | h
              · exact h ▸ hvS
              · exact (Finset.mem_erase.mp (hSB h)).2
          · intro a b hab
            have hne : a.1 ≠ b.1 := fun h => hT.1 a.1 a.1 (h ▸ hab) (h ▸ hab)
            have hGab : G.Adj a.1 b.1 := ⟨hne, Or.inl hab⟩
            by_cases ha : a.1 ∈ W₁ <;> by_cases hb : b.1 ∈ W₁
            · simp only [f, dif_pos ha, dif_pos hb]
              exact hfA_adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab
            · have hbr : b.1 ≠ r := fun h => hb (h ▸ Finset.mem_insert_self _ _)
              have hbC2 : b.1 ∈ C₂ :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hbr, b.2⟩,
                  fun h => hb (Finset.mem_insert_of_mem h)⟩
              have har : a.1 = r := by
                rcases Finset.mem_insert.mp ha with h | haC1
                · exact h
                · exact absurd hGab (hno_cross a.1 haC1 b.1 hbC2)
              simp only [f, dif_pos ha, dif_neg hb]
              have hfa : fA ⟨a.1, ha⟩ = fB ⟨r, Finset.mem_insert_self _ _⟩ := by
                have : (⟨a.1, ha⟩ : ↥W₁) = ⟨r, Finset.mem_insert_self _ _⟩ := Subtype.ext har
                rw [this, hfA_r, hfB_r]
              rw [hfa]
              exact hfB_adj ⟨r, Finset.mem_insert_self _ _⟩ _ (har ▸ hab)
            · have har : a.1 ≠ r := fun h => ha (h ▸ Finset.mem_insert_self _ _)
              have haC2 : a.1 ∈ C₂ :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨har, a.2⟩,
                  fun h => ha (Finset.mem_insert_of_mem h)⟩
              have hbr : b.1 = r := by
                rcases Finset.mem_insert.mp hb with h | hbC1
                · exact h
                · exact absurd hGab.symm (hno_cross b.1 hbC1 a.1 haC2)
              simp only [f, dif_neg ha, dif_pos hb]
              have hfb : fA ⟨b.1, hb⟩ = fB ⟨r, Finset.mem_insert_self _ _⟩ := by
                have : (⟨b.1, hb⟩ : ↥W₁) = ⟨r, Finset.mem_insert_self _ _⟩ := Subtype.ext hbr
                rw [this, hfA_r, hfB_r]
              rw [hfb]
              exact hfB_adj _ ⟨r, Finset.mem_insert_self _ _⟩ (hbr ▸ hab)
            · simp only [f, dif_neg ha, dif_neg hb]
              exact hfB_adj _ _ hab

/-- Every antidirected oriented tree on `k ≥ 2` vertices embeds into every loopless digraph
with more than `(k - 2)|V|` arcs. -/
theorem antidirected_tree_of_arc_density {k : ℕ} (hk : 2 ≤ k)
    {V : Type} [Fintype V] [DecidableEq V] (hn : 0 < Fintype.card V)
    (D : Digraph V) (hloop : ∀ v, ¬ D.Adj v v)
    (hdens : (k - 2) * Fintype.card V < ∑ u : V, ({v : V | D.Adj u v} : Set V).ncard)
    (T : Digraph (Fin k)) (hT : IsOrientedTree T)
    (hanti : ∀ a b c, T.Adj a b → ¬ T.Adj b c) :
    ContainsSubdigraph D T := by
  classical
  set G := SimpleGraph.fromRel T.Adj
  have hnt : Nontrivial (Fin k) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  have hdeg_pos : ∀ v : Fin k, 1 ≤ G.degree v := by
    intro v
    obtain ⟨w, hvw⟩ := hT.2.connected.preconnected.exists_adj_of_nontrivial v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G v w).mpr hvw⟩
  have hleaf : ∃ l : Fin k, G.degree l = 1 := by
    by_contra hall
    push Not at hall
    have hge2 : ∀ v : Fin k, 2 ≤ G.degree v := fun v => by
      have := hdeg_pos v; have := hall v; omega
    have hsum_ge : 2 * k ≤ ∑ v : Fin k, G.degree v := by
      calc 2 * k
          = ∑ _v : Fin k, 2 := by simp [mul_comm]
        _ ≤ ∑ v : Fin k, G.degree v := Finset.sum_le_sum (fun v _ => hge2 v)
    have hsum_eq := G.sum_degrees_eq_twice_card_edges
    have hedge : G.edgeFinset.card + 1 = k := by
      simpa [G] using hT.2.card_edgeFinset
    omega
  obtain ⟨l, hl_deg⟩ := hleaf
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hl_deg
  obtain ⟨p, hp_nb⟩ := Finset.card_eq_one.mp hl_deg
  have hlp : G.Adj l p :=
    (SimpleGraph.mem_neighborFinset G l p).mp (hp_nb ▸ Finset.mem_singleton_self p)
  have hpl_ne : p ≠ l := hlp.ne.symm
  set dir : Bool := decide (T.Adj p l)
  have hdir_pl : dirAdj T dir p l := by
    by_cases hpl : T.Adj p l
    · simp [dir, dirAdj, hpl]
    · have hlp_adj : T.Adj l p := hlp.2.resolve_right hpl
      simp [dir, dirAdj, hpl, hlp_adj]
  set W' : Finset (Fin k) := Finset.univ.erase l
  have hpW' : p ∈ W' := Finset.mem_erase.mpr ⟨hpl_ne, Finset.mem_univ p⟩
  have hconn' : (G.induce (W' : Set (Fin k))).Connected := by
    have : Nonempty (W' : Set (Fin k)) := ⟨⟨p, hpW'⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨w⟩ := hT.2.connected a.1 b.1
    set q := w.toPath
    have hl_not : l ∉ q.1.support := by
      intro hmem
      have hla : l ≠ a.1 := (Finset.mem_erase.mp a.2).1.symm
      have hlb : l ≠ b.1 := (Finset.mem_erase.mp b.2).1.symm
      obtain ⟨y₁, y₂, hyne, hy1, hy2⟩ := internal_vertex_two_neighbors q.2 hmem hla hlb
      have h1 : y₁ ∈ G.neighborFinset l := (SimpleGraph.mem_neighborFinset G l y₁).mpr hy1
      have h2 : y₂ ∈ G.neighborFinset l := (SimpleGraph.mem_neighborFinset G l y₂).mpr hy2
      rw [hp_nb, Finset.mem_singleton] at h1 h2
      exact hyne (h1.trans h2.symm)
    have hsub : ∀ z ∈ q.1.support, z ∈ (W' : Set (Fin k)) := fun z hz =>
      Finset.mem_erase.mpr ⟨fun h => hl_not (h ▸ hz), Finset.mem_univ z⟩
    exact ⟨liftWalk q.1 a.2 b.2 hsub⟩
  have hdir' : ∀ x ∈ W', G.Adj p x → dirAdj T dir p x := by
    intro x _ hpx
    rcases hpx.2 with h1 | h2
    · cases h : dir
      · rw [h] at hdir_pl
        exact absurd h1 (hanti l p x hdir_pl)
      · exact h1
    · cases h : dir
      · exact h2
      · rw [h] at hdir_pl
        exact absurd hdir_pl (hanti x p l h2)
  obtain ⟨t', ht'size, ht'emb⟩ := tree_to_rtree hT hanti W' p hpW' dir hconn' hdir'
  have ht'card : t'.size = k - 1 := by
    rw [ht'size, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  have hjump := jumping_sum_ge hn D hloop t' dir
  have hfac_pos : 0 < (Fintype.card V - 1).factorial := Nat.factorial_pos _
  have hstrict : (t'.size - 1) * (Fintype.card V).factorial <
      (Fintype.card V - 1).factorial * (∑ u : V, ({v : V | D.Adj u v} : Set V).ncard) := by
    rw [ht'card, ← Nat.mul_factorial_pred (by omega : Fintype.card V ≠ 0)]
    have h1 : (k - 1 - 1) * (Fintype.card V * (Fintype.card V - 1).factorial) =
        (Fintype.card V - 1).factorial * ((k - 2) * Fintype.card V) := by
      have : k - 1 - 1 = k - 2 := by omega
      rw [this]; ring
    rw [h1]
    exact Nat.mul_lt_mul_of_pos_left hdens hfac_pos
  have hsum_pos : 0 < ∑ π : Fin (Fintype.card V) ≃ V,
      ({v : V | IsJumping hn D t' dir π v} : Set V).ncard := by
    omega
  obtain ⟨π, _, hπ_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hsum_pos)
  have hπ_pos' : 0 < ({v : V | IsJumping hn D t' dir π v} : Set V).ncard := Nat.pos_of_ne_zero hπ_pos
  rw [ncard_setOf_eq_card_filter] at hπ_pos'
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hπ_pos'
  have hj : IsJumping hn D t' dir π v := (Finset.mem_filter.mp hv).2
  obtain ⟨f', hf'_inj, hf'_p, hf'_mem, hf'_adj⟩ := ht'emb D (π ⟨0, hn⟩) (prefixLT π (π.symm v)) hj.2
  have hv_not_pref : v ∉ prefixLT π (π.symm v) := by
    simp [prefixLT]
  let f : Fin k → V := fun x =>
    if hx : x = l then v else f' ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
  refine ⟨f, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a = l <;> by_cases hb : b = l
    · exact ha.trans hb.symm
    · exfalso
      simp only [f, dif_pos ha, dif_neg hb] at hab
      exact hv_not_pref (hab ▸ hf'_mem _)
    · exfalso
      simp only [f, dif_neg ha, dif_pos hb] at hab
      exact hv_not_pref (hab.symm ▸ hf'_mem _)
    · simp only [f, dif_neg ha, dif_neg hb] at hab
      exact congrArg Subtype.val (hf'_inj hab)
  · intro a b hab
    have hne : a ≠ b := fun h => hT.1 a a (h ▸ hab) (h ▸ hab)
    by_cases ha : a = l
    · have hb : b ≠ l := fun h => hne (ha.trans h.symm)
      have hlb : G.Adj l b := ⟨by rwa [← ha], Or.inl (ha ▸ hab)⟩
      have hbp : b = p := by
        have : b ∈ G.neighborFinset l := (SimpleGraph.mem_neighborFinset G l b).mpr hlb
        rwa [hp_nb, Finset.mem_singleton] at this
      have hdir_f : dir = false := by
        have hnot : ¬ T.Adj p l := fun h => hT.1 l p (ha ▸ hbp ▸ hab) h
        simp [dir, hnot]
      simp only [f, dif_pos ha, dif_neg hb]
      have hfb : f' ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩⟩ = π ⟨0, hn⟩ := by
        have : (⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩⟩ : ↥W') = ⟨p, hpW'⟩ :=
          Subtype.ext hbp
        rw [this, hf'_p]
      rw [hfb]
      simpa [dirAdj, hdir_f] using hj.1
    · by_cases hb : b = l
      · have hla : G.Adj l a := ⟨Ne.symm ha, Or.inr (hb ▸ hab)⟩
        have hap : a = p := by
          have : a ∈ G.neighborFinset l := (SimpleGraph.mem_neighborFinset G l a).mpr hla
          rwa [hp_nb, Finset.mem_singleton] at this
        have hdir_t : dir = true := by
          have hpl : T.Adj p l := hap ▸ hb ▸ hab
          simp [dir, hpl]
        simp only [f, dif_neg ha, dif_pos hb]
        have hfa : f' ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩⟩ = π ⟨0, hn⟩ := by
          have : (⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩⟩ : ↥W') = ⟨p, hpW'⟩ :=
            Subtype.ext hap
          rw [this, hf'_p]
        rw [hfa]
        simpa [dirAdj, hdir_t] using hj.1
      · simp only [f, dif_neg ha, dif_neg hb]
        exact hf'_adj ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩⟩
          ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩⟩ hab

end OMA.P_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3_H1

theorem OMA.solution : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3.H1 := by
  classical
  intro k hk V _ D hχ T hT _ hanti
  obtain ⟨U, hχU, hdegU⟩ :=
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3.TwoCentres.exists_minDegree_subdigraph
      D (2 * k - 2) (by omega) hχ
  let D' : Digraph ↥U := ⟨fun a b => a ≠ b ∧ D.Adj a.1 b.1⟩
  have hloop : ∀ v : ↥U, ¬ D'.Adj v v := fun v h => h.1 rfl
  have hG_eq : SimpleGraph.fromRel D'.Adj =
      SimpleGraph.fromRel (fun a b : ↥U => D.Adj a.1 b.1) := by
    ext a b
    simp only [SimpleGraph.fromRel_adj, D']
    constructor
    · rintro ⟨hne, h | h⟩
      · exact ⟨hne, Or.inl h.2⟩
      · exact ⟨hne, Or.inr h.2⟩
    · rintro ⟨hne, h | h⟩
      · exact ⟨hne, Or.inl ⟨hne, h⟩⟩
      · exact ⟨hne, Or.inr ⟨hne.symm, h⟩⟩
  have hn : 0 < Fintype.card ↥U := by
    by_contra h0
    have hemp : IsEmpty ↥U := Fintype.card_eq_zero_iff.mp (by omega)
    have hcol : (SimpleGraph.fromRel (fun a b : ↥U => D.Adj a.1 b.1)).Colorable 0 :=
      ⟨SimpleGraph.Coloring.mk (fun v => (hemp.false v).elim) (fun {v} _ => (hemp.false v).elim)⟩
    have hle := hχU.trans hcol.chromaticNumber_le
    have hnat : 2 * k - 2 ≤ 0 := by exact_mod_cast hle
    omega
  have hdeg_split : ∀ u : ↥U,
      2 * k - 3 ≤ ({v : ↥U | D'.Adj u v} : Set ↥U).ncard +
        ({v : ↥U | D'.Adj v u} : Set ↥U).ncard := by
    intro u
    have h1 := hdegU u
    rw [show 2 * k - 2 - 1 = 2 * k - 3 by omega, ← hG_eq] at h1
    have hsub : (SimpleGraph.fromRel D'.Adj).neighborSet u ⊆
        ({v : ↥U | D'.Adj u v} : Set ↥U) ∪ ({v : ↥U | D'.Adj v u} : Set ↥U) := by
      intro v hv
      rcases hv.2 with h | h
      · exact Or.inl h
      · exact Or.inr h
    calc 2 * k - 3
        ≤ ((SimpleGraph.fromRel D'.Adj).neighborSet u).ncard := h1
      _ ≤ (({v : ↥U | D'.Adj u v} : Set ↥U) ∪ ({v : ↥U | D'.Adj v u} : Set ↥U)).ncard :=
          Set.ncard_le_ncard hsub
      _ ≤ ({v : ↥U | D'.Adj u v} : Set ↥U).ncard +
          ({v : ↥U | D'.Adj v u} : Set ↥U).ncard := Set.ncard_union_le _ _
  have hsum_in : ∑ u : ↥U, ({v : ↥U | D'.Adj v u} : Set ↥U).ncard =
      ∑ u : ↥U, ({v : ↥U | D'.Adj u v} : Set ↥U).ncard := by
    simpa [OMA.P_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3_H1.dirAdj] using
      OMA.P_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3_H1.sum_dirAdj_eq D' false
  have hsum_deg : (2 * k - 3) * Fintype.card ↥U ≤
      2 * ∑ u : ↥U, ({v : ↥U | D'.Adj u v} : Set ↥U).ncard := by
    calc (2 * k - 3) * Fintype.card ↥U
        = ∑ _u : ↥U, (2 * k - 3) := by simp [mul_comm]
      _ ≤ ∑ u : ↥U, (({v : ↥U | D'.Adj u v} : Set ↥U).ncard +
            ({v : ↥U | D'.Adj v u} : Set ↥U).ncard) :=
          Finset.sum_le_sum (fun u _ => hdeg_split u)
      _ = (∑ u : ↥U, ({v : ↥U | D'.Adj u v} : Set ↥U).ncard) +
            (∑ u : ↥U, ({v : ↥U | D'.Adj v u} : Set ↥U).ncard) := Finset.sum_add_distrib
      _ = 2 * ∑ u : ↥U, ({v : ↥U | D'.Adj u v} : Set ↥U).ncard := by rw [hsum_in]; ring
  have hdens : (k - 2) * Fintype.card ↥U <
      ∑ u : ↥U, ({v : ↥U | D'.Adj u v} : Set ↥U).ncard := by
    have hmul : 2 * ((k - 2) * Fintype.card ↥U) + Fintype.card ↥U =
        (2 * k - 3) * Fintype.card ↥U := by
      have : 2 * (k - 2) + 1 = 2 * k - 3 := by omega
      nlinarith
    omega
  obtain ⟨f, hf_inj, hf_adj⟩ :=
    OMA.P_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3_H1.antidirected_tree_of_arc_density
      (by omega : 2 ≤ k) hn D' hloop hdens T hT hanti
  exact ⟨fun x => (f x).1, fun a b h => hf_inj (Subtype.ext h), fun a b hab => (hf_adj a b hab).2⟩
