import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1`

No `(k + 1)`-AsymDFLY bipartite core exists in a 2-connected non-bipartite `C_{>= n}`-odd-free graph
(`11 <= n <= 499` odd, `2*n + 1 <= m <= 4*n - 3`).
Self-contained bundle of Asymmetric DFLY bipanconnectedness (`GraphLib.asym_dfly_bipanconnected`),
elementary Menger `k = 2` (`two_disjoint_paths_of_twoConn`), BFS odd-cycle extraction, and parity kill.
-/


/-
# Shared Classical Extremal Cycle Backbone — Part 1: Ore, Dirac, Ore-HC, Bondy

Self-contained, lint.py-compliant Lean 4.33.1 formalization of:
1. Cycle and path bridges (`cycleGraph_of_fin_adj`, `exists_fin_adj_of_cycleGraph`,
   `hasPath_of_fin_adj`, `exists_fin_of_hasPath`)
2. Ore theorem (1960): `d(u) + d(v) >= n` for non-adjacent `u != v` implies `cycleGraph n <= G`
3. Dirac theorem (1952): `2 * d(v) >= n` implies `cycleGraph n <= G`
4. Ore Hamilton-connected theorem (1963): `d(u) + d(v) >= n + 1` for non-adjacent `u != v`
   implies every `u != v` has a Hamiltonian path
5. Bondy pancyclicity theorem (1971): Hamiltonian `G` on `n >= 3` vertices with `4 * e(G) > n^2`
   contains `cycleGraph L` for all `3 <= L <= n`
-/

namespace GraphLib

open SimpleGraph Finset

/- ### Section 1: Fin Arithmetic, Cycle and Path Bridges -/

theorem fin_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have hi := i.isLt
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self]

theorem fin_mk_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) {a : ℕ} (ha : a + 1 < n) :
    (⟨a, by omega⟩ : Fin n) + 1 = ⟨a + 1, ha⟩ := by
  apply Fin.ext
  rw [fin_val_add_one hn]
  simp [ha]

/-- A simple path of length `L` between `u` and `v` in `G`. -/
def HasPath {V : Type*} (G : SimpleGraph V) (u v : V) (L : ℕ) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ p.length = L

/-- An injective map `f : Fin L -> V` with cyclic adjacency gives `cycleGraph L ⊑ G` for `L >= 3`. -/
theorem cycleGraph_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (f : Fin L → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  have hcases : (a - b).val = 1 ∨ (b - a).val = 1 := SimpleGraph.cycleGraph_adj'.mp hab
  have hstep : ∀ x y : Fin L, (y - x).val = 1 → G.Adj (f x) (f y) := by
    intro x y hxy
    have hy : y = x + 1 := by
      have h1 : y - x = 1 := by
        apply Fin.ext
        rw [hxy]
        simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
      exact eq_add_of_sub_eq' h1
    rw [hy]
    exact hadj x
  rcases hcases with h | h
  · exact (hstep b a h).symm
  · exact hstep a b h

/-- Conversely, `cycleGraph L ⊑ G` for `L >= 3` yields an injective cyclic map `Fin L -> V`. -/
theorem exists_fin_adj_of_cycleGraph {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) (hc : cycleGraph L ⊑ G) :
    ∃ f : Fin L → V, Function.Injective f ∧ ∀ i : Fin L, G.Adj (f i) (f (i + 1)) := by
  obtain ⟨c⟩ := hc
  refine ⟨c.toHom, c.injective, ?_⟩
  intro i
  apply c.toHom.map_rel
  rw [SimpleGraph.cycleGraph_adj']
  right
  have hsub : i + 1 - i = (1 : Fin L) := add_sub_cancel_left i 1
  rw [hsub]
  simp [Nat.mod_eq_of_lt (by omega : 1 < L)]

/-- A walk built from a function `f : Fin (L + 1) -> V` with consecutive adjacency. -/
def walkOfFin {V : Type*} {G : SimpleGraph V} :
    ∀ {L : ℕ} (f : Fin (L + 1) → V),
      (∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)) →
      G.Walk (f 0) (f (Fin.last L))
  | 0, _, _ => Walk.nil
  | _ + 1, f, hadj =>
      Walk.cons (hadj 0)
        (walkOfFin (fun j => f j.succ) (fun i => hadj i.succ))

theorem walkOfFin_length {V : Type*} {G : SimpleGraph V} :
    ∀ {L : ℕ} (f : Fin (L + 1) → V) (hadj : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)),
      (walkOfFin f hadj).length = L
  | 0, _, _ => rfl
  | L + 1, f, hadj => by
      change (Walk.cons (hadj 0) (walkOfFin (fun j => f j.succ) (fun i => hadj i.succ))).length = L + 1
      rw [Walk.length_cons, walkOfFin_length]

theorem walkOfFin_support {V : Type*} {G : SimpleGraph V} :
    ∀ {L : ℕ} (f : Fin (L + 1) → V) (hadj : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)),
      (walkOfFin f hadj).support = List.ofFn f
  | 0, f, _ => by
      simp [walkOfFin, List.ofFn_succ]
  | _ + 1, f, hadj => by
      change (Walk.cons (hadj 0) (walkOfFin (fun j => f j.succ) (fun i => hadj i.succ))).support =
        List.ofFn f
      rw [Walk.support_cons, walkOfFin_support, Fin.castSucc_zero]; symm; exact List.ofFn_succ

theorem hasPath_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (f : Fin (L + 1) → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)) :
    HasPath G (f 0) (f (Fin.last L)) L := by
  refine ⟨walkOfFin f hadj, ?_, walkOfFin_length f hadj⟩
  rw [Walk.isPath_def, walkOfFin_support]
  exact List.nodup_ofFn.mpr hinj

/-- Extract a `Fin (L + 1) -> V` representation from `HasPath G u v L`. -/
theorem exists_fin_of_hasPath {V : Type*} {G : SimpleGraph V} {u v : V} {L : ℕ}
    (hp : HasPath G u v L) :
    ∃ f : Fin (L + 1) → V, Function.Injective f ∧ f 0 = u ∧ f (Fin.last L) = v ∧
      ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ) := by
  obtain ⟨p, hpath, hlen⟩ := hp
  let f : Fin (L + 1) → V := fun i => p.getVert i.val
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    have hsup_len : p.support.length = L + 1 := by rw [Walk.length_support, hlen]
    have hnd := hpath.support_nodup
    have hget : p.support[i.val]'(by omega) = p.support[j.val]'(by omega) := by
      rw [Walk.support_getElem_eq_getVert, Walk.support_getElem_eq_getVert]
      exact hij
    have h1 := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i.val, by omega⟩)
      (a₂ := ⟨j.val, by omega⟩) hget
    exact Fin.ext (Fin.mk.inj h1)
  · simp [f]
  · simp [f, Fin.last, ← hlen]
  · intro i
    have hi_lt := i.isLt
    exact p.adj_getVert_succ (by simp [Fin.castSucc]; omega)

/-- Helper: adding a single edge `u ~ v` to `G`. -/
def addEdge {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

theorem le_addEdge {V : Type*} (G : SimpleGraph V) (u v : V) : G ≤ addEdge G u v :=
  le_sup_left

theorem adj_addEdge {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    (addEdge G u v).Adj x y ↔ G.Adj x y ∨ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ x ≠ y := by
  simp only [addEdge, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]

theorem card_edgeFinset_addEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) (hnuv : ¬ G.Adj u v) :
    letI : DecidableRel (addEdge G u v).Adj := Classical.decRel _
    (addEdge G u v).edgeFinset.card = G.edgeFinset.card + 1 := by
  classical
  have hsub : (addEdge G u v).edgeFinset = insert s(u, v) G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, adj_addEdge, Sym2.eq_iff]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · right
          refine ⟨h, ?_⟩
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne
          · exact hne.symm
        · exact Or.inl h
  rw [hsub, Finset.card_insert_of_notMem]
  simpa [mem_edgeFinset, mem_edgeSet] using hnuv

theorem degree_le_addEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V) :
    letI : DecidableRel (addEdge G u v).Adj := Classical.decRel _
    G.degree x ≤ (addEdge G u v).degree x := by
  classical
  exact SimpleGraph.degree_le_of_le (le_addEdge G u v)


end GraphLib


/-
# Shared Classical Extremal Cycle Backbone — Part 6: Asymmetric DFLY Bipanconnectivity

Complete, self-contained, lint.py-compliant Lean 4.33.1 formalization of the
Asymmetric DFLY Bipanconnectivity Theorem (`ASYM_DFLY_PROOF.md`, accepted `#10`):

Let `G` be a bipartite graph with bipartition `(X, Y)` of sizes `2 <= |X| = a <= |Y| = b`
satisfying `deg(x) >= (b + 1) / 2 + 1` for all `x ∈ X` and `deg(y) >= (a + 1) / 2 + 1`
for all `y ∈ Y`. Then for every pair of distinct vertices `u, v`:
1. (Case `XX`) `u, v ∈ X`: `HasPath G u v l` for every even `l ∈ [2, 2 * a - 2]`.
2. (Case `XY`/`YX`) `u ∈ X, v ∈ Y` (or `u ∈ Y, v ∈ X`): `HasPath G u v l` for every odd
   `l ∈ [3, 2 * a - 1]`.
3. (Case `YY`) `u, v ∈ Y`: `HasPath G u v l` for every even `l ∈ [2, min (2 * a) (2 * b - 2)]`.
-/

namespace GraphLib

open SimpleGraph Finset

/-- Wrapper around `hasPath_of_fin_adj` with explicit endpoint equalities. -/
theorem hasPath_of_fin_adj_ends {V : Type*} {G : SimpleGraph V} {u v : V} {l : ℕ}
    (q : Fin (l + 1) → V) (hqinj : Function.Injective q)
    (h0 : q 0 = u) (hl : q (Fin.last l) = v)
    (hqadj : ∀ i : Fin l, G.Adj (q i.castSucc) (q i.succ)) :
    HasPath G u v l := by
  rw [← h0, ← hl]
  exact hasPath_of_fin_adj q hqinj hqadj


/- ### Section 1: Four Elementary Path-Lengthening Surgeries (`l -> l + 2`) -/

/-- Surgery 1: replace a single edge `(z i, z (i + 1))` of a path `z : Fin (l + 1) -> V`
by a 3-path `z i - w1 - w2 - z (i + 1)` using two distinct external vertices `w1, w2 ∉ Im(z)`. -/
theorem hasPath_replace_1_by_3 {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (z : Fin (l + 1) → V) (hzinj : Function.Injective z)
    (hzadj : ∀ k : Fin l, G.Adj (z k.castSucc) (z k.succ))
    {i : ℕ} (hi : i + 1 ≤ l) {w1 w2 : V} (hw12 : w1 ≠ w2)
    (hw1 : ∀ k : Fin (l + 1), w1 ≠ z k) (hw2 : ∀ k : Fin (l + 1), w2 ≠ z k)
    (h1 : G.Adj (z ⟨i, by omega⟩) w1) (h2 : G.Adj w1 w2)
    (h3 : G.Adj w2 (z ⟨i + 1, by omega⟩)) :
    HasPath G (z 0) (z (Fin.last l)) (l + 2) := by
  let q : Fin (l + 2 + 1) → V := fun k =>
    if h1 : k.val ≤ i then z ⟨k.val, by omega⟩
    else if h2 : k.val = i + 1 then w1
    else if h3 : k.val = i + 2 then w2
    else z ⟨k.val - 2, by have := k.isLt; omega⟩
  apply hasPath_of_fin_adj_ends q
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [q] at hab
    split_ifs at hab
    all_goals try exact Fin.ext (by omega)
    all_goals try exact Fin.ext (Fin.mk.inj (hzinj hab))
    all_goals try exact absurd hab.symm (hw1 _)
    all_goals try exact absurd hab (hw1 _)
    all_goals try exact absurd hab.symm (hw2 _)
    all_goals try exact absurd hab (hw2 _)
    all_goals try exact absurd hab hw12
    all_goals try exact absurd hab.symm hw12
    all_goals (have := Fin.mk.inj (hzinj hab); exact Fin.ext (by omega))
  · dsimp only [q]; rw [dif_pos (by simp)]; rfl
  · dsimp only [q]
    rw [dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega),
      dif_neg (by simp [Fin.last]; omega)]
    congr 1
  · intro k
    have hk := k.isLt
    dsimp only [q]
    by_cases hk1 : k.val + 1 ≤ i
    · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
      have heq1 : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).castSucc := rfl
      have heq2 : (⟨k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).succ := rfl
      rw [heq1, heq2]; exact hzadj ⟨k.val, by omega⟩
    · by_cases hk2 : k.val = i
      · rw [dif_pos (by simp [hk2]), dif_neg (by simp [Fin.succ]; omega),
          dif_pos (by simp [Fin.succ, hk2])]
        have : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = ⟨i, by omega⟩ := Fin.ext (by simp [hk2])
        rw [this]; exact h1
      · by_cases hk3 : k.val = i + 1
        · rw [dif_neg (by simp; omega), dif_pos (by simp [hk3]),
            dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
            dif_pos (by simp [Fin.succ, hk3])]
          exact h2
        · by_cases hk4 : k.val = i + 2
          · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_pos (by simp [hk4]),
              dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
              dif_neg (by simp [Fin.succ]; omega)]
            have : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = ⟨i + 1, by omega⟩ :=
              Fin.ext (by simp [Fin.succ, hk4])
            rw [this]; exact h3
          · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
              dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
              dif_neg (by simp [Fin.succ]; omega)]
            have heq1 : (⟨k.castSucc.val - 2, by omega⟩ : Fin (l + 1)) =
                (⟨k.val - 2, by omega⟩ : Fin l).castSucc := Fin.ext (by simp)
            have heq2 : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) =
                (⟨k.val - 2, by omega⟩ : Fin l).succ := Fin.ext (by simp [Fin.succ]; omega)
            rw [heq1, heq2]; exact hzadj ⟨k.val - 2, by omega⟩

/-- Surgery 2: replace a 2-path `(z i, z (i + 1), z (i + 2))` of `z : Fin (l + 1) -> V`
by a 4-path `z i - w1 - w2 - w3 - z (i + 2)` using three pairwise distinct external vertices. -/
theorem hasPath_replace_2_by_4 {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (z : Fin (l + 1) → V) (hzinj : Function.Injective z)
    (hzadj : ∀ k : Fin l, G.Adj (z k.castSucc) (z k.succ))
    {i : ℕ} (hi : i + 2 ≤ l) {w1 w2 w3 : V}
    (hw12 : w1 ≠ w2) (hw13 : w1 ≠ w3) (hw23 : w2 ≠ w3)
    (hw1 : ∀ k : Fin (l + 1), w1 ≠ z k)
    (hw2 : ∀ k : Fin (l + 1), w2 ≠ z k)
    (hw3 : ∀ k : Fin (l + 1), w3 ≠ z k)
    (h1 : G.Adj (z ⟨i, by omega⟩) w1) (h2 : G.Adj w1 w2)
    (h3 : G.Adj w2 w3) (h4 : G.Adj w3 (z ⟨i + 2, by omega⟩)) :
    HasPath G (z 0) (z (Fin.last l)) (l + 2) := by
  let q : Fin (l + 2 + 1) → V := fun k =>
    if h1 : k.val ≤ i then z ⟨k.val, by omega⟩
    else if h2 : k.val = i + 1 then w1
    else if h3 : k.val = i + 2 then w2
    else if h4 : k.val = i + 3 then w3
    else z ⟨k.val - 2, by have := k.isLt; omega⟩
  apply hasPath_of_fin_adj_ends q
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [q] at hab
    split_ifs at hab
    all_goals try exact Fin.ext (by omega)
    all_goals try exact absurd hab.symm (hw1 _)
    all_goals try exact absurd hab (hw1 _)
    all_goals try exact absurd hab.symm (hw2 _)
    all_goals try exact absurd hab (hw2 _)
    all_goals try exact absurd hab.symm (hw3 _)
    all_goals try exact absurd hab (hw3 _)
    all_goals try exact absurd hab hw12
    all_goals try exact absurd hab.symm hw12
    all_goals try exact absurd hab hw13
    all_goals try exact absurd hab.symm hw13
    all_goals try exact absurd hab hw23
    all_goals try exact absurd hab.symm hw23
    all_goals (have := Fin.mk.inj (hzinj hab); exact Fin.ext (by omega))
  · dsimp only [q]; rw [dif_pos (by simp)]; rfl
  · dsimp only [q]
    rw [dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega),
      dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega)]
    congr 1
  · intro k
    have hk := k.isLt
    dsimp only [q]
    by_cases hk1 : k.val + 1 ≤ i
    · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
      have heq1 : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).castSucc := rfl
      have heq2 : (⟨k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).succ := rfl
      rw [heq1, heq2]; exact hzadj ⟨k.val, by omega⟩
    · by_cases hk2 : k.val = i
      · rw [dif_pos (by simp [hk2]), dif_neg (by simp [Fin.succ]; omega),
          dif_pos (by simp [Fin.succ, hk2])]
        have : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = ⟨i, by omega⟩ := Fin.ext (by simp [hk2])
        rw [this]; exact h1
      · by_cases hk3 : k.val = i + 1
        · rw [dif_neg (by simp; omega), dif_pos (by simp [hk3]),
            dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
            dif_pos (by simp [Fin.succ, hk3])]
          exact h2
        · by_cases hk4 : k.val = i + 2
          · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_pos (by simp [hk4]),
              dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
              dif_neg (by simp [Fin.succ]; omega), dif_pos (by simp [Fin.succ, hk4])]
            exact h3
          · by_cases hk5 : k.val = i + 3
            · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
                dif_pos (by simp [hk5]),
                dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega)]
              have : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = ⟨i + 2, by omega⟩ :=
                Fin.ext (by simp [Fin.succ, hk5])
              rw [this]; exact h4
            · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
                dif_neg (by simp; omega),
                dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega)]
              have heq1 : (⟨k.castSucc.val - 2, by omega⟩ : Fin (l + 1)) =
                  (⟨k.val - 2, by omega⟩ : Fin l).castSucc := Fin.ext (by simp)
              have heq2 : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) =
                  (⟨k.val - 2, by omega⟩ : Fin l).succ := Fin.ext (by simp [Fin.succ]; omega)
              rw [heq1, heq2]; exact hzadj ⟨k.val - 2, by omega⟩

/-- Surgery 3 (Case 1): `z_0 .. z_i - w1 - z_j .. z_{i+1} - w2 - z_{j+1} .. z_l` (`i + 2 <= j < l`). -/
theorem hasPath_surgery_case1 {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (z : Fin (l + 1) → V) (hzinj : Function.Injective z)
    (hzadj : ∀ k : Fin l, G.Adj (z k.castSucc) (z k.succ))
    {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < l)
    {w1 w2 : V} (hw12 : w1 ≠ w2)
    (hw1 : ∀ k : Fin (l + 1), w1 ≠ z k) (hw2 : ∀ k : Fin (l + 1), w2 ≠ z k)
    (h1 : G.Adj (z ⟨i, by omega⟩) w1) (h2 : G.Adj w1 (z ⟨j, by omega⟩))
    (h3 : G.Adj (z ⟨i + 1, by omega⟩) w2) (h4 : G.Adj w2 (z ⟨j + 1, by omega⟩)) :
    HasPath G (z 0) (z (Fin.last l)) (l + 2) := by
  -- Segments: [0..i] -> z k; i+1 -> w1; [i+2..j+1] -> z (i + j + 2 - k); j+2 -> w2; [j+3..l+2] -> z (k - 2)
  let q : Fin (l + 2 + 1) → V := fun k =>
    if h1 : k.val ≤ i then z ⟨k.val, by omega⟩
    else if h2 : k.val = i + 1 then w1
    else if h3 : k.val ≤ j + 1 then z ⟨i + j + 2 - k.val, by omega⟩
    else if h4 : k.val = j + 2 then w2
    else z ⟨k.val - 2, by have := k.isLt; omega⟩
  apply hasPath_of_fin_adj_ends q
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [q] at hab
    split_ifs at hab
    all_goals try exact Fin.ext (by omega)
    all_goals try exact absurd hab.symm (hw1 _)
    all_goals try exact absurd hab (hw1 _)
    all_goals try exact absurd hab.symm (hw2 _)
    all_goals try exact absurd hab (hw2 _)
    all_goals try exact absurd hab hw12
    all_goals try exact absurd hab.symm hw12
    all_goals (have := Fin.mk.inj (hzinj hab); exact Fin.ext (by omega))
  · dsimp only [q]; rw [dif_pos (by simp)]; rfl
  · dsimp only [q]
    rw [dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega),
      dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega)]
    congr 1
  · intro k
    have hk := k.isLt
    dsimp only [q]
    by_cases hk1 : k.val + 1 ≤ i
    · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
      have heq1 : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).castSucc := rfl
      have heq2 : (⟨k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).succ := rfl
      rw [heq1, heq2]; exact hzadj ⟨k.val, by omega⟩
    · by_cases hk2 : k.val = i
      · rw [dif_pos (by simp [hk2]), dif_neg (by simp [Fin.succ]; omega),
          dif_pos (by simp [Fin.succ, hk2])]
        have : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = ⟨i, by omega⟩ := Fin.ext (by simp [hk2])
        rw [this]; exact h1
      · by_cases hk3 : k.val = i + 1
        · rw [dif_neg (by simp; omega), dif_pos (by simp [hk3]),
            dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
            dif_pos (by simp [Fin.succ]; omega)]
          have : (⟨i + j + 2 - k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = ⟨j, by omega⟩ :=
            Fin.ext (by simp [Fin.succ, hk3])
          rw [this]; exact h2
        · by_cases hk4 : k.val + 1 ≤ j + 1
          · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_pos (by simp; omega),
              dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
              dif_pos (by simp [Fin.succ]; omega)]
            set p := i + j + 1 - k.val
            have heq1 : (⟨i + j + 2 - k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) =
                (⟨p, by omega⟩ : Fin l).succ := Fin.ext (by simp [Fin.succ, p]; omega)
            have heq2 : (⟨i + j + 2 - k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) =
                (⟨p, by omega⟩ : Fin l).castSucc := Fin.ext (by simp [Fin.succ, p])
            rw [heq1, heq2]; exact (hzadj ⟨p, by omega⟩).symm
          · by_cases hk5 : k.val = j + 1
            · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_pos (by simp [hk5]),
                dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                dif_neg (by simp [Fin.succ]; omega), dif_pos (by simp [Fin.succ, hk5])]
              have : (⟨i + j + 2 - k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = ⟨i + 1, by omega⟩ :=
                Fin.ext (by simp [hk5]; omega)
              rw [this]; exact h3
            · by_cases hk6 : k.val = j + 2
              · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
                  dif_pos (by simp [hk6]),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega)]
                have : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = ⟨j + 1, by omega⟩ :=
                  Fin.ext (by simp [Fin.succ, hk6])
                rw [this]; exact h4
              · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
                  dif_neg (by simp; omega),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega)]
                have heq1 : (⟨k.castSucc.val - 2, by omega⟩ : Fin (l + 1)) =
                    (⟨k.val - 2, by omega⟩ : Fin l).castSucc := Fin.ext (by simp)
                have heq2 : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) =
                    (⟨k.val - 2, by omega⟩ : Fin l).succ := Fin.ext (by simp [Fin.succ]; omega)
                rw [heq1, heq2]; exact hzadj ⟨k.val - 2, by omega⟩

/-- Surgery 4 (Subcase 2c): `z_0 .. z_{p-1} - z_{q-1} .. z_p - w1 - w2 - z_q .. z_l` (`1 <= p`, `p + 2 <= q <= l`). -/
theorem hasPath_surgery_sub2c {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (z : Fin (l + 1) → V) (hzinj : Function.Injective z)
    (hzadj : ∀ k : Fin l, G.Adj (z k.castSucc) (z k.succ))
    {p q : ℕ} (hp1 : 1 ≤ p) (hpq : p + 2 ≤ q) (hq : q ≤ l)
    {w1 w2 : V} (hw12 : w1 ≠ w2)
    (hw1 : ∀ k : Fin (l + 1), w1 ≠ z k) (hw2 : ∀ k : Fin (l + 1), w2 ≠ z k)
    (h1 : G.Adj (z ⟨p - 1, by omega⟩) (z ⟨q - 1, by omega⟩))
    (h2 : G.Adj (z ⟨p, by omega⟩) w1) (h3 : G.Adj w1 w2)
    (h4 : G.Adj w2 (z ⟨q, by omega⟩)) :
    HasPath G (z 0) (z (Fin.last l)) (l + 2) := by
  -- Segments: [0..p-1] -> z k; [p..q-1] -> z (p + q - 1 - k); q -> w1; q+1 -> w2; [q+2..l+2] -> z (k - 2)
  let r : Fin (l + 2 + 1) → V := fun k =>
    if h1 : k.val < p then z ⟨k.val, by omega⟩
    else if h2 : k.val < q then z ⟨p + q - 1 - k.val, by omega⟩
    else if h3 : k.val = q then w1
    else if h4 : k.val = q + 1 then w2
    else z ⟨k.val - 2, by have := k.isLt; omega⟩
  apply hasPath_of_fin_adj_ends r
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [r] at hab
    split_ifs at hab
    all_goals try exact Fin.ext (by omega)
    all_goals try exact absurd hab.symm (hw1 _)
    all_goals try exact absurd hab (hw1 _)
    all_goals try exact absurd hab.symm (hw2 _)
    all_goals try exact absurd hab (hw2 _)
    all_goals try exact absurd hab hw12
    all_goals try exact absurd hab.symm hw12
    all_goals (have := Fin.mk.inj (hzinj hab); exact Fin.ext (by omega))
  · dsimp only [r]; rw [dif_pos (by simp; omega)]; rfl
  · dsimp only [r]
    rw [dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega),
      dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega)]
    congr 1
  · intro k
    have hk := k.isLt
    dsimp only [r]
    by_cases hk1 : k.val + 1 < p
    · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
      have heq1 : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).castSucc := rfl
      have heq2 : (⟨k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).succ := rfl
      rw [heq1, heq2]; exact hzadj ⟨k.val, by omega⟩
    · by_cases hk2 : k.val + 1 = p
      · rw [dif_pos (by simp; omega), dif_neg (by simp [Fin.succ]; omega),
          dif_pos (by simp [Fin.succ]; omega)]
        have heq1 : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = ⟨p - 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        have heq2 : (⟨p + q - 1 - k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = ⟨q - 1, by omega⟩ :=
          Fin.ext (by simp [Fin.succ]; omega)
        rw [heq1, heq2]; exact h1
      · by_cases hk3 : k.val + 1 < q
        · rw [dif_neg (by simp; omega), dif_pos (by simp; omega),
            dif_neg (by simp [Fin.succ]; omega), dif_pos (by simp [Fin.succ]; omega)]
          set s := p + q - 2 - k.val
          have heq1 : (⟨p + q - 1 - k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) =
              (⟨s, by omega⟩ : Fin l).succ := Fin.ext (by simp [Fin.succ, s]; omega)
          have heq2 : (⟨p + q - 1 - k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) =
              (⟨s, by omega⟩ : Fin l).castSucc := Fin.ext (by simp [Fin.succ, s]; omega)
          rw [heq1, heq2]; exact (hzadj ⟨s, by omega⟩).symm
        · by_cases hk4 : k.val + 1 = q
          · rw [dif_neg (by simp; omega), dif_pos (by simp; omega),
              dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
              dif_pos (by simp [Fin.succ]; omega)]
            have : (⟨p + q - 1 - k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = ⟨p, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [this]; exact h2
          · by_cases hk5 : k.val = q
            · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_pos (by simp [hk5]),
                dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                dif_neg (by simp [Fin.succ]; omega), dif_pos (by simp [Fin.succ, hk5])]
              exact h3
            · by_cases hk6 : k.val = q + 1
              · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
                  dif_pos (by simp [hk6]),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega)]
                have : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = ⟨q, by omega⟩ :=
                  Fin.ext (by simp [Fin.succ, hk6])
                rw [this]; exact h4
              · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
                  dif_neg (by simp; omega),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega)]
                have heq1 : (⟨k.castSucc.val - 2, by omega⟩ : Fin (l + 1)) =
                    (⟨k.val - 2, by omega⟩ : Fin l).castSucc := Fin.ext (by simp)
                have heq2 : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) =
                    (⟨k.val - 2, by omega⟩ : Fin l).succ := Fin.ext (by simp [Fin.succ]; omega)
                rw [heq1, heq2]; exact hzadj ⟨k.val - 2, by omega⟩

/- ### Section 2: Bipartite Parity & Common-Neighbor Helpers -/

/-- A bipartite partition of `G` into disjoint finsets `X, Y` covering all vertices. -/
structure Bipartition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  X : Finset V
  Y : Finset V
  hdisj : Disjoint X Y
  hcover : X ∪ Y = Finset.univ
  hedge : ∀ u v, G.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)

theorem Bipartition.mem_Y_of_adj {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (B : Bipartition G) {x y : V} (hx : x ∈ B.X) (h : G.Adj x y) : y ∈ B.Y := by
  rcases B.hedge x y h with ⟨_, hy⟩ | ⟨hy, _⟩
  · exact hy
  · exact absurd hx (Finset.disjoint_right.mp B.hdisj hy)

theorem Bipartition.mem_X_of_adj {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (B : Bipartition G) {y x : V} (hy : y ∈ B.Y) (h : G.Adj y x) : x ∈ B.X := by
  rcases B.hedge y x h with ⟨hx, _⟩ | ⟨_, hx⟩
  · exact absurd hy (Finset.disjoint_left.mp B.hdisj hx)
  · exact hx

theorem Bipartition.neighborFinset_subset_Y {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : Bipartition G) {x : V} (hx : x ∈ B.X) :
    G.neighborFinset x ⊆ B.Y := fun _ hy =>
  B.mem_Y_of_adj hx ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)

theorem Bipartition.neighborFinset_subset_X {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : Bipartition G) {y : V} (hy : y ∈ B.Y) :
    G.neighborFinset y ⊆ B.X := fun _ hx =>
  B.mem_X_of_adj hy ((SimpleGraph.mem_neighborFinset _ _ _).mp hx)

/-- Parity alternation along a path in a bipartite graph. -/
theorem bip_path_parity {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (B : Bipartition G)
    {l : ℕ} (z : Fin (l + 1) → V) (hzadj : ∀ k : Fin l, G.Adj (z k.castSucc) (z k.succ)) :
    (z 0 ∈ B.X → ∀ k : Fin (l + 1), (k.val % 2 = 0 → z k ∈ B.X) ∧ (k.val % 2 = 1 → z k ∈ B.Y)) ∧
    (z 0 ∈ B.Y → ∀ k : Fin (l + 1), (k.val % 2 = 0 → z k ∈ B.Y) ∧ (k.val % 2 = 1 → z k ∈ B.X)) := by
  have aux : ∀ (k : ℕ) (hk : k ≤ l),
      (z 0 ∈ B.X → (k % 2 = 0 → z ⟨k, by omega⟩ ∈ B.X) ∧ (k % 2 = 1 → z ⟨k, by omega⟩ ∈ B.Y)) ∧
      (z 0 ∈ B.Y → (k % 2 = 0 → z ⟨k, by omega⟩ ∈ B.Y) ∧ (k % 2 = 1 → z ⟨k, by omega⟩ ∈ B.X)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun h0 => ⟨fun _ => h0, fun h => by omega⟩, fun h0 => ⟨fun _ => h0, fun h => by omega⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨ihX, ihY⟩ := ih (by omega)
      have hadj : G.Adj (z ⟨k, by omega⟩) (z ⟨k + 1, by omega⟩) := hzadj ⟨k, by omega⟩
      constructor
      · intro h0
        obtain ⟨hX, hY⟩ := ihX h0
        exact ⟨fun hm => B.mem_X_of_adj (hY (by omega)) hadj,
               fun hm => B.mem_Y_of_adj (hX (by omega)) hadj⟩
      · intro h0
        obtain ⟨hY, hX⟩ := ihY h0
        exact ⟨fun hm => B.mem_Y_of_adj (hX (by omega)) hadj,
               fun hm => B.mem_X_of_adj (hY (by omega)) hadj⟩
  exact ⟨fun h0 k => (aux k.val (by have := k.isLt; omega)).1 h0,
         fun h0 k => (aux k.val (by have := k.isLt; omega)).2 h0⟩

/-- Common-neighbor lower bound: two subsets of `S` with sum of sizes `>= |S| + 2` share `>= 2` elements. -/
theorem card_inter_ge_two {V : Type*} [DecidableEq V] {A B S : Finset V}
    (hA : A ⊆ S) (hB : B ⊆ S) (hsum : S.card + 2 ≤ A.card + B.card) :
    2 ≤ (A ∩ B).card := by
  have hu := Finset.card_union_add_card_inter A B
  have hle : (A ∪ B).card ≤ S.card := Finset.card_le_card (Finset.union_subset hA hB)
  omega

/-- Complete bipartite path builder (`K_{a, b}` handles Step 0: `a ∈ {2, 3}`!). -/
theorem hasPath_complete_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (B : Bipartition G)
    (hcomp : ∀ x ∈ B.X, ∀ y ∈ B.Y, G.Adj x y)
    {u v : V} (huv : u ≠ v) {l : ℕ} (hl2 : 2 ≤ l)
    (hspec :
      (u ∈ B.X ∧ v ∈ B.X ∧ l % 2 = 0 ∧ l / 2 + 1 ≤ B.X.card ∧ l / 2 ≤ B.Y.card) ∨
      (u ∈ B.X ∧ v ∈ B.Y ∧ l % 2 = 1 ∧ (l + 1) / 2 ≤ B.X.card ∧ (l + 1) / 2 ≤ B.Y.card) ∨
      (u ∈ B.Y ∧ v ∈ B.Y ∧ l % 2 = 0 ∧ l / 2 ≤ B.X.card ∧ l / 2 + 1 ≤ B.Y.card)) :
    HasPath G u v l := by
  classical
  rcases hspec with ⟨huX, hvX, hpar, hXsz, hYsz⟩ | ⟨huX, hvY, hpar, hXsz, hYsz⟩ | ⟨huY, hvY, hpar, hXsz, hYsz⟩
  · -- Case XX
    let Xr := (B.X.erase u).erase v
    have hXr : Xr.card = B.X.card - 2 := by
      have hv_in : v ∈ B.X.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvX⟩
      dsimp only [Xr]; rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem huX]; omega
    have eX := Xr.equivFin
    have eY := B.Y.equivFin
    let z : Fin (l + 1) → V := fun k =>
      if h0 : k.val = 0 then u
      else if hl : k.val = l then v
      else if hp : k.val % 2 = 0 then (eX.symm ⟨k.val / 2 - 1, by have := k.isLt; omega⟩).1
      else (eY.symm ⟨k.val / 2, by have := k.isLt; omega⟩).1
    have hz_mem : ∀ k : Fin (l + 1), (k.val % 2 = 0 → z k ∈ B.X) ∧ (k.val % 2 = 1 → z k ∈ B.Y) := by
      intro k; dsimp only [z]
      split_ifs with h0 hl hp
      · exact ⟨fun _ => huX, fun h => by omega⟩
      · exact ⟨fun _ => hvX, fun h => by omega⟩
      · exact ⟨fun _ => Finset.erase_subset _ _ (Finset.erase_subset _ _ (eX.symm _).2), fun h => by omega⟩
      · exact ⟨fun h => by omega, fun _ => (eY.symm _).2⟩
    apply hasPath_of_fin_adj_ends z
    · intro a b hab; have ha := a.isLt; have hb := b.isLt
      have hsame_par : a.val % 2 = b.val % 2 := by
        by_contra hne
        by_cases hap : a.val % 2 = 0
        · exact Finset.disjoint_left.mp B.hdisj ((hz_mem a).1 hap) (hab ▸ (hz_mem b).2 (by omega))
        · exact Finset.disjoint_left.mp B.hdisj ((hz_mem b).1 (by omega)) (hab.symm ▸ (hz_mem a).2 (by omega))
      dsimp only [z] at hab
      by_cases hap : a.val % 2 = 0
      · have hbp : b.val % 2 = 0 := by omega
        split_ifs at hab
        all_goals try exact Fin.ext (by omega)
        all_goals try exact absurd hab huv
        all_goals try exact absurd hab.symm huv
        all_goals try (have hm := (eX.symm ⟨b.val / 2 - 1, by omega⟩).2; rw [← hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl))
        all_goals try (have hm := (eX.symm ⟨b.val / 2 - 1, by omega⟩).2; rw [← hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals try (have hm := (eX.symm ⟨a.val / 2 - 1, by omega⟩).2; rw [hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl))
        all_goals try (have hm := (eX.symm ⟨a.val / 2 - 1, by omega⟩).2; rw [hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals (have h1 := Fin.mk.inj (eX.symm.injective (Subtype.ext hab)); exact Fin.ext (by omega))
      · have hbp : b.val % 2 ≠ 0 := by omega
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg hap,
          dif_neg (by omega), dif_neg (by omega), dif_neg hbp] at hab
        have h1 := Fin.mk.inj (eY.symm.injective (Subtype.ext hab)); exact Fin.ext (by omega)
    · dsimp only [z]; rw [dif_pos (by simp)]
    · dsimp only [z]; rw [dif_neg (by simp [Fin.last]; omega), dif_pos (by simp [Fin.last])]
    · intro k
      by_cases hp : k.val % 2 = 0
      · exact hcomp _ ((hz_mem k.castSucc).1 (by simpa using hp)) _ ((hz_mem k.succ).2 (by simp [Fin.succ]; omega))
      · exact (hcomp _ ((hz_mem k.succ).1 (by simp [Fin.succ]; omega)) _ ((hz_mem k.castSucc).2 (by simp; omega))).symm
  · -- Case XY
    let Xr := B.X.erase u
    let Yr := B.Y.erase v
    have hXr : Xr.card = B.X.card - 1 := Finset.card_erase_of_mem huX
    have hYr : Yr.card = B.Y.card - 1 := Finset.card_erase_of_mem hvY
    have eX := Xr.equivFin
    have eY := Yr.equivFin
    let z : Fin (l + 1) → V := fun k =>
      if h0 : k.val = 0 then u
      else if hl : k.val = l then v
      else if hp : k.val % 2 = 0 then (eX.symm ⟨k.val / 2 - 1, by have := k.isLt; omega⟩).1
      else (eY.symm ⟨k.val / 2, by have := k.isLt; omega⟩).1
    have hz_mem : ∀ k : Fin (l + 1), (k.val % 2 = 0 → z k ∈ B.X) ∧ (k.val % 2 = 1 → z k ∈ B.Y) := by
      intro k; dsimp only [z]
      split_ifs with h0 hl hp
      · exact ⟨fun _ => huX, fun h => by omega⟩
      · exact ⟨fun h => by omega, fun _ => hvY⟩
      · exact ⟨fun _ => Finset.erase_subset _ _ (eX.symm _).2, fun h => by omega⟩
      · exact ⟨fun h => by omega, fun _ => Finset.erase_subset _ _ (eY.symm _).2⟩
    apply hasPath_of_fin_adj_ends z
    · intro a b hab; have ha := a.isLt; have hb := b.isLt
      have hsame_par : a.val % 2 = b.val % 2 := by
        by_contra hne
        by_cases hap : a.val % 2 = 0
        · exact Finset.disjoint_left.mp B.hdisj ((hz_mem a).1 hap) (hab ▸ (hz_mem b).2 (by omega))
        · exact Finset.disjoint_left.mp B.hdisj ((hz_mem b).1 (by omega)) (hab.symm ▸ (hz_mem a).2 (by omega))
      dsimp only [z] at hab
      by_cases hap : a.val % 2 = 0
      · have hbp : b.val % 2 = 0 := by omega
        split_ifs at hab
        all_goals try exact Fin.ext (by omega)
        all_goals try (have hm := (eX.symm ⟨b.val / 2 - 1, by omega⟩).2; rw [← hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals try (have hm := (eX.symm ⟨a.val / 2 - 1, by omega⟩).2; rw [hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals (have h1 := Fin.mk.inj (eX.symm.injective (Subtype.ext hab)); exact Fin.ext (by omega))
      · have hbp : b.val % 2 ≠ 0 := by omega
        split_ifs at hab
        all_goals try exact Fin.ext (by omega)
        all_goals try (have hm := (eY.symm ⟨b.val / 2, by omega⟩).2; rw [← hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals try (have hm := (eY.symm ⟨a.val / 2, by omega⟩).2; rw [hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals (have h1 := Fin.mk.inj (eY.symm.injective (Subtype.ext hab)); exact Fin.ext (by omega))
    · dsimp only [z]; rw [dif_pos (by simp)]
    · dsimp only [z]; rw [dif_neg (by simp [Fin.last]; omega), dif_pos (by simp [Fin.last])]
    · intro k
      by_cases hp : k.val % 2 = 0
      · exact hcomp _ ((hz_mem k.castSucc).1 (by simpa using hp)) _ ((hz_mem k.succ).2 (by simp [Fin.succ]; omega))
      · exact (hcomp _ ((hz_mem k.succ).1 (by simp [Fin.succ]; omega)) _ ((hz_mem k.castSucc).2 (by simp; omega))).symm
  · -- Case YY
    let Yr := (B.Y.erase u).erase v
    have hYr : Yr.card = B.Y.card - 2 := by
      have hv_in : v ∈ B.Y.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvY⟩
      dsimp only [Yr]; rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem huY]; omega
    have eX := B.X.equivFin
    have eY := Yr.equivFin
    let z : Fin (l + 1) → V := fun k =>
      if h0 : k.val = 0 then u
      else if hl : k.val = l then v
      else if hp : k.val % 2 = 0 then (eY.symm ⟨k.val / 2 - 1, by have := k.isLt; omega⟩).1
      else (eX.symm ⟨k.val / 2, by have := k.isLt; omega⟩).1
    have hz_mem : ∀ k : Fin (l + 1), (k.val % 2 = 0 → z k ∈ B.Y) ∧ (k.val % 2 = 1 → z k ∈ B.X) := by
      intro k; dsimp only [z]
      split_ifs with h0 hl hp
      · exact ⟨fun _ => huY, fun h => by omega⟩
      · exact ⟨fun _ => hvY, fun h => by omega⟩
      · exact ⟨fun _ => Finset.erase_subset _ _ (Finset.erase_subset _ _ (eY.symm _).2), fun h => by omega⟩
      · exact ⟨fun h => by omega, fun _ => (eX.symm _).2⟩
    apply hasPath_of_fin_adj_ends z
    · intro a b hab; have ha := a.isLt; have hb := b.isLt
      have hsame_par : a.val % 2 = b.val % 2 := by
        by_contra hne
        by_cases hap : a.val % 2 = 0
        · exact Finset.disjoint_right.mp B.hdisj ((hz_mem a).1 hap) (hab ▸ (hz_mem b).2 (by omega))
        · exact Finset.disjoint_right.mp B.hdisj ((hz_mem b).1 (by omega)) (hab.symm ▸ (hz_mem a).2 (by omega))
      dsimp only [z] at hab
      by_cases hap : a.val % 2 = 0
      · have hbp : b.val % 2 = 0 := by omega
        split_ifs at hab
        all_goals try exact Fin.ext (by omega)
        all_goals try exact absurd hab huv
        all_goals try exact absurd hab.symm huv
        all_goals try (have hm := (eY.symm ⟨b.val / 2 - 1, by omega⟩).2; rw [← hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl))
        all_goals try (have hm := (eY.symm ⟨b.val / 2 - 1, by omega⟩).2; rw [← hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals try (have hm := (eY.symm ⟨a.val / 2 - 1, by omega⟩).2; rw [hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl))
        all_goals try (have hm := (eY.symm ⟨a.val / 2 - 1, by omega⟩).2; rw [hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals (have h1 := Fin.mk.inj (eY.symm.injective (Subtype.ext hab)); exact Fin.ext (by omega))
      · have hbp : b.val % 2 ≠ 0 := by omega
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg hap,
          dif_neg (by omega), dif_neg (by omega), dif_neg hbp] at hab
        have h1 := Fin.mk.inj (eX.symm.injective (Subtype.ext hab)); exact Fin.ext (by omega)
    · dsimp only [z]; rw [dif_pos (by simp)]
    · dsimp only [z]; rw [dif_neg (by simp [Fin.last]; omega), dif_pos (by simp [Fin.last])]
    · intro k
      by_cases hp : k.val % 2 = 0
      · exact (hcomp _ ((hz_mem k.succ).2 (by simp [Fin.succ]; omega)) _ ((hz_mem k.castSucc).1 (by simpa using hp))).symm
      · exact hcomp _ ((hz_mem k.castSucc).2 (by simp; omega)) _ ((hz_mem k.succ).1 (by simp [Fin.succ]; omega))

/- ### Section 3: Step 1 (Base Lengths 2, 3, 4) & Step 2 (Inductive Lengthening `l -> l + 2`) -/

/-- Base lengths `l ∈ {2, 4}` for same-side pairs (`XX` or `YY`) when `a, b >= 4`. -/
theorem asym_dfly_base_same {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : Bipartition G)
    (hdegX : ∀ x ∈ B.X, (B.Y.card + 1) / 2 + 1 ≤ G.degree x)
    (hdegY : ∀ y ∈ B.Y, (B.X.card + 1) / 2 + 1 ≤ G.degree y)
    (ha4 : 4 ≤ B.X.card) (hb4 : 4 ≤ B.Y.card)
    {u v : V} (hu : u ∈ B.X) (hv : v ∈ B.X) (huv : u ≠ v) :
    HasPath G u v 2 ∧ HasPath G u v 4 := by
  have hcnX : ∀ x1 ∈ B.X, ∀ x2 ∈ B.X, 2 ≤ (G.neighborFinset x1 ∩ G.neighborFinset x2).card := by
    intro x1 hx1 x2 hx2
    apply card_inter_ge_two (B.neighborFinset_subset_Y hx1) (B.neighborFinset_subset_Y hx2)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
    have h1 := hdegX x1 hx1; have h2 := hdegX x2 hx2; omega
  have hcnY : ∀ y1 ∈ B.Y, ∀ y2 ∈ B.Y, 2 ≤ (G.neighborFinset y1 ∩ G.neighborFinset y2).card := by
    intro y1 hy1 y2 hy2
    apply card_inter_ge_two (B.neighborFinset_subset_X hy1) (B.neighborFinset_subset_X hy2)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
    have h1 := hdegY y1 hy1; have h2 := hdegY y2 hy2; omega
  have hXY_ne : ∀ x ∈ B.X, ∀ y ∈ B.Y, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp B.hdisj hx (h ▸ hy)
  constructor
  · -- l = 2
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset u ∩ G.neighborFinset v).card by have := hcnX u hu v hv; omega)
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hy
    have hyY : y ∈ B.Y := B.mem_Y_of_adj hu hy.1
    let q : Fin 3 → V := ![u, y, v]
    apply hasPath_of_fin_adj_ends q
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp [q] at hab ⊢
      · exact absurd hab (hXY_ne u hu y hyY)
      · exact absurd hab huv
      · exact absurd hab.symm (hXY_ne u hu y hyY)
      · exact absurd hab.symm (hXY_ne v hv y hyY)
      · exact absurd hab.symm huv
      · exact absurd hab (hXY_ne v hv y hyY)
    · rfl
    · rfl
    · intro i; fin_cases i
      · exact hy.1
      · exact hy.2.symm
  · -- l = 4
    have build4 : ∀ {y1 x1 y2 : V}, y1 ∈ B.Y → x1 ∈ B.X → y2 ∈ B.Y →
        y1 ≠ y2 → x1 ≠ u → x1 ≠ v →
        G.Adj u y1 → G.Adj y1 x1 → G.Adj x1 y2 → G.Adj y2 v → HasPath G u v 4 := by
      intro y1 x1 y2 hy1 hx1 hy2 hy12 hx1u hx1v h1 h2 h3 h4
      let q : Fin 5 → V := ![u, y1, x1, y2, v]
      apply hasPath_of_fin_adj_ends q
      · intro a b hab; fin_cases a <;> fin_cases b <;> simp [q] at hab ⊢
        all_goals try exact absurd hab (hXY_ne _ hu _ hy1)
        all_goals try exact absurd hab.symm (hXY_ne _ hu _ hy1)
        all_goals try exact absurd hab (hXY_ne _ hu _ hy2)
        all_goals try exact absurd hab.symm (hXY_ne _ hu _ hy2)
        all_goals try exact absurd hab (hXY_ne _ hv _ hy1)
        all_goals try exact absurd hab.symm (hXY_ne _ hv _ hy1)
        all_goals try exact absurd hab (hXY_ne _ hv _ hy2)
        all_goals try exact absurd hab.symm (hXY_ne _ hv _ hy2)
        all_goals try exact absurd hab (hXY_ne _ hx1 _ hy1)
        all_goals try exact absurd hab.symm (hXY_ne _ hx1 _ hy1)
        all_goals try exact absurd hab (hXY_ne _ hx1 _ hy2)
        all_goals try exact absurd hab.symm (hXY_ne _ hx1 _ hy2)
        all_goals try exact absurd hab huv
        all_goals try exact absurd hab.symm huv
        all_goals try exact absurd hab hx1u.symm
        all_goals try exact absurd hab hx1u
        all_goals try exact absurd hab hx1v
        all_goals try exact absurd hab hx1v.symm
        all_goals try exact absurd hab hy12
        all_goals exact absurd hab.symm hy12
      · rfl
      · rfl
      · intro i; fin_cases i
        · exact h1
        · exact h2
        · exact h3
        · exact h4
    by_cases hNeq : G.neighborFinset u = G.neighborFinset v
    · -- Subcase B: N(u) = N(v)
      have hdu : 3 ≤ (G.neighborFinset u).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdegX u hu; omega
      obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u).card)
      have huy1 : G.Adj u y1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hy1
      have hy1Y : y1 ∈ B.Y := B.mem_Y_of_adj hu huy1
      have hdy1 : 3 ≤ (G.neighborFinset y1).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdegY y1 hy1Y; omega
      have hcard_x1 : 1 ≤ ((G.neighborFinset y1).erase u |>.erase v).card := by
        have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset y1) (a := u)
        have h2 := Finset.pred_card_le_card_erase (s := (G.neighborFinset y1).erase u) (a := v)
        omega
      obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (show 0 < (((G.neighborFinset y1).erase u).erase v).card by omega)
      rw [Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx1
      have hx1X : x1 ∈ B.X := B.mem_X_of_adj hy1Y hx1.2.2
      have hcn := hcnX x1 hx1X v hv
      have hcard_y2 : 1 ≤ ((G.neighborFinset x1 ∩ G.neighborFinset v).erase y1).card := by
        have := Finset.pred_card_le_card_erase (s := G.neighborFinset x1 ∩ G.neighborFinset v) (a := y1)
        omega
      obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset x1 ∩ G.neighborFinset v).erase y1).card by omega)
      rw [Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hy2
      exact build4 hy1Y hx1X (B.mem_Y_of_adj hv hy2.2.2) hy2.1.symm hx1.2.1 hx1.1
        huy1 hx1.2.2 hy2.2.1 hy2.2.2.symm
    · -- Subcase A: N(u) != N(v) -> wlog pick y1 in N(u) \ N(v) or N(v) \ N(u)
      have hdiff : (∃ y1 ∈ G.neighborFinset u, y1 ∉ G.neighborFinset v) ∨
          (∃ y1 ∈ G.neighborFinset v, y1 ∉ G.neighborFinset u) := by
        by_contra hnone; push Not at hnone
        exact hNeq (Finset.Subset.antisymm hnone.1 hnone.2)
      rcases hdiff with ⟨y1, hy1u, hy1nv⟩ | ⟨y1, hy1v, hy1nu⟩
      · have huy1 : G.Adj u y1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hy1u
        have hy1Y : y1 ∈ B.Y := B.mem_Y_of_adj hu huy1
        have hdv : 3 ≤ (G.neighborFinset v).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdegX v hv; omega
        obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset v).erase y1).card by
          have := Finset.pred_card_le_card_erase (s := G.neighborFinset v) (a := y1); omega)
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy2
        have hy2Y : y2 ∈ B.Y := B.mem_Y_of_adj hv hy2.2
        have hcn := hcnY y1 hy1Y y2 hy2Y
        have hv_notin : v ∉ G.neighborFinset y1 ∩ G.neighborFinset y2 := by
          intro h; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at h
          exact hy1nv ((SimpleGraph.mem_neighborFinset _ _ _).mpr h.1.symm)
        obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset y1 ∩ G.neighborFinset y2).erase u).card by
          have := Finset.pred_card_le_card_erase (s := G.neighborFinset y1 ∩ G.neighborFinset y2) (a := u); omega)
        rw [Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx1
        have hx1v : x1 ≠ v := fun h => hv_notin (h ▸ Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hx1.2.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr hx1.2.2⟩)
        exact build4 hy1Y (B.mem_X_of_adj hy1Y hx1.2.1) hy2Y hy2.1.symm hx1.1 hx1v
          huy1 hx1.2.1 hx1.2.2.symm hy2.2.symm
      · have hvy1 : G.Adj v y1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hy1v
        have hy1Y : y1 ∈ B.Y := B.mem_Y_of_adj hv hvy1
        have hdu : 3 ≤ (G.neighborFinset u).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdegX u hu; omega
        obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset u).erase y1).card by
          have := Finset.pred_card_le_card_erase (s := G.neighborFinset u) (a := y1); omega)
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy2
        have hy2Y : y2 ∈ B.Y := B.mem_Y_of_adj hu hy2.2
        have hcn := hcnY y2 hy2Y y1 hy1Y
        have hu_notin : u ∉ G.neighborFinset y2 ∩ G.neighborFinset y1 := by
          intro h; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at h
          exact hy1nu ((SimpleGraph.mem_neighborFinset _ _ _).mpr h.2.symm)
        obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset y2 ∩ G.neighborFinset y1).erase v).card by
          have := Finset.pred_card_le_card_erase (s := G.neighborFinset y2 ∩ G.neighborFinset y1) (a := v); omega)
        rw [Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx1
        have hx1u : x1 ≠ u := fun h => hu_notin (h ▸ Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hx1.2.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr hx1.2.2⟩)
        exact build4 hy2Y (B.mem_X_of_adj hy2Y hx1.2.1) hy1Y hy2.1 hx1u hx1.1
          hy2.2 hx1.2.1 hx1.2.2.symm hvy1.symm

/-- Base length `l = 3` for cross-side pairs (`XY`) when `a, b >= 4`. -/
theorem asym_dfly_base_cross {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : Bipartition G)
    (hdegX : ∀ x ∈ B.X, (B.Y.card + 1) / 2 + 1 ≤ G.degree x)
    (hdegY : ∀ y ∈ B.Y, (B.X.card + 1) / 2 + 1 ≤ G.degree y)
    (_ha4 : 4 ≤ B.X.card) (hb4 : 4 ≤ B.Y.card)
    {u v : V} (hu : u ∈ B.X) (hv : v ∈ B.Y) :
    HasPath G u v 3 := by
  have hdu : 3 ≤ (G.neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdegX u hu; omega
  obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset u).erase v).card by
    have := Finset.pred_card_le_card_erase (s := G.neighborFinset u) (a := v); omega)
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy1
  have hy1Y : y1 ∈ B.Y := B.mem_Y_of_adj hu hy1.2
  have hcnY : 2 ≤ (G.neighborFinset y1 ∩ G.neighborFinset v).card := by
    apply card_inter_ge_two (B.neighborFinset_subset_X hy1Y) (B.neighborFinset_subset_X hv)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
    have h1 := hdegY y1 hy1Y; have h2 := hdegY v hv; omega
  obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset y1 ∩ G.neighborFinset v).erase u).card by
    have := Finset.pred_card_le_card_erase (s := G.neighborFinset y1 ∩ G.neighborFinset v) (a := u); omega)
  rw [Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx1
  have hx1X : x1 ∈ B.X := B.mem_X_of_adj hy1Y hx1.2.1
  have hXY_ne : ∀ x ∈ B.X, ∀ y ∈ B.Y, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp B.hdisj hx (h ▸ hy)
  let q : Fin 4 → V := ![u, y1, x1, v]
  apply hasPath_of_fin_adj_ends q
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp [q] at hab ⊢
    all_goals try exact absurd hab (hXY_ne _ hu _ hy1Y)
    all_goals try exact absurd hab.symm (hXY_ne _ hu _ hy1Y)
    all_goals try exact absurd hab (hXY_ne _ hu _ hv)
    all_goals try exact absurd hab.symm (hXY_ne _ hu _ hv)
    all_goals try exact absurd hab (hXY_ne _ hx1X _ hy1Y)
    all_goals try exact absurd hab.symm (hXY_ne _ hx1X _ hy1Y)
    all_goals try exact absurd hab (hXY_ne _ hx1X _ hv)
    all_goals try exact absurd hab.symm (hXY_ne _ hx1X _ hv)
    all_goals try exact absurd hab hx1.1.symm
    all_goals try exact absurd hab hx1.1
    all_goals try exact absurd hab hy1.1
    all_goals exact absurd hab.symm hy1.1
  · rfl
  · rfl
  · intro i; fin_cases i
    · exact hy1.2
    · exact hx1.2.1
    · exact hx1.2.2.symm

/-- Inductive lengthening step (`l -> l + 2`) of Asymmetric DFLY (`ASYM_DFLY_PROOF.md` Step 2). -/
theorem asym_dfly_step {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : Bipartition G)
    (hab : B.X.card ≤ B.Y.card)
    (hdegX : ∀ x ∈ B.X, (B.Y.card + 1) / 2 + 1 ≤ G.degree x)
    (hdegY : ∀ y ∈ B.Y, (B.X.card + 1) / 2 + 1 ≤ G.degree y)
    {u v : V} {l : ℕ}
    (hcase :
      (u ∈ B.X ∧ v ∈ B.X ∧ 4 ≤ l ∧ l % 2 = 0 ∧ l + 4 ≤ 2 * B.X.card) ∨
      (u ∈ B.X ∧ v ∈ B.Y ∧ 3 ≤ l ∧ l % 2 = 1 ∧ l + 3 ≤ 2 * B.X.card) ∨
      (u ∈ B.Y ∧ v ∈ B.Y ∧ 4 ≤ l ∧ l % 2 = 0 ∧ l + 2 ≤ min (2 * B.X.card) (2 * B.Y.card - 2)))
    (hp : HasPath G u v l) :
    HasPath G u v (l + 2) := by
  classical
  set a := B.X.card
  set b := B.Y.card
  have hXY_ne : ∀ x ∈ B.X, ∀ y ∈ B.Y, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp B.hdisj hx (h ▸ hy)
  obtain ⟨z, hzinj, hz0, hzl, hzadj⟩ := exists_fin_of_hasPath hp
  -- Vertex sets on and off the path P
  let VP : Finset V := Finset.univ.image z
  let X1 : Finset V := B.X ∩ VP
  let Y1 : Finset V := B.Y ∩ VP
  let X0 : Finset V := B.X \ VP
  let Y0 : Finset V := B.Y \ VP
  have hX_split : X1.card + X0.card = a := by
    have h1 := Finset.card_sdiff_add_card_inter B.X VP
    dsimp only [X1, X0, a]; omega
  have hY_split : Y1.card + Y0.card = b := by
    have h1 := Finset.card_sdiff_add_card_inter B.Y VP
    dsimp only [Y1, Y0, b]; omega
  have hnot_on : ∀ w, w ∉ VP → ∀ k : Fin (l + 1), w ≠ z k := fun w hw k h =>
    hw (h ▸ Finset.mem_image_of_mem z (Finset.mem_univ k))
  have hpar := bip_path_parity B z hzadj
  -- Compute exact sizes of X1, Y1 and check: a1 <= a - 1, a0 >= 1, b0 >= 1, l >= 3,
  -- plus existence of 2-paths on X1 and Y1!
  have hVP_card : VP.card = l + 1 := by
    rw [Finset.card_image_of_injective _ hzinj, Finset.card_univ, Fintype.card_fin]
  have hXY_VP : X1.card + Y1.card = l + 1 := by
    have hu : X1 ∪ Y1 = VP := by
      ext w; simp only [X1, Y1, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hw
        have hcov : w ∈ B.X ∪ B.Y := by rw [B.hcover]; exact Finset.mem_univ w
        rcases Finset.mem_union.mp hcov with hX | hY
        · exact Or.inl ⟨hX, hw⟩
        · exact Or.inr ⟨hY, hw⟩
    have hdisj1 : Disjoint X1 Y1 :=
      B.hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_union_of_disjoint hdisj1, hu, hVP_card]
  have hX1_eq : ∀ (h0X : z 0 ∈ B.X), X1.card = l / 2 + 1 := by
    intro h0X
    have hbij : X1.card = ((Finset.univ : Finset (Fin (l + 1))).filter (fun k => k.val % 2 = 0)).card := by
      refine (Finset.card_bij (fun k _ => z k) ?_ ?_ ?_).symm
      · intro k hk
        rw [Finset.mem_filter] at hk
        exact Finset.mem_inter.mpr ⟨(hpar.1 h0X k).1 hk.2, Finset.mem_image_of_mem z (Finset.mem_univ k)⟩
      · intro k1 _ k2 _ h; exact hzinj h
      · intro w hw
        rw [Finset.mem_inter, Finset.mem_image] at hw
        obtain ⟨hwX, k, _, rfl⟩ := hw
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩, rfl⟩
        by_contra hodd
        have hY := (hpar.1 h0X k).2 (by omega)
        exact Finset.disjoint_left.mp B.hdisj hwX hY
    rw [hbij]
    have hcard_ev : ((Finset.univ : Finset (Fin (l + 1))).filter (fun k => k.val % 2 = 0)).card = l / 2 + 1 := by
      have hbij2 : ((Finset.univ : Finset (Fin (l + 1))).filter (fun k => k.val % 2 = 0)).card =
          (Finset.range (l / 2 + 1)).card := by
        refine Finset.card_bij (fun k _ => k.val / 2) ?_ ?_ ?_
        · intro k hk; have := k.isLt; rw [Finset.mem_range]; omega
        · intro k1 hk1 k2 hk2 heq
          rw [Finset.mem_filter] at hk1 hk2
          exact Fin.ext (by omega)
        · intro m hm; rw [Finset.mem_range] at hm
          refine ⟨⟨2 * m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
      rw [hbij2, Finset.card_range]
    exact hcard_ev
  have hY1_eq : ∀ (h0Y : z 0 ∈ B.Y), Y1.card = l / 2 + 1 := by
    intro h0Y
    have hbij : Y1.card = ((Finset.univ : Finset (Fin (l + 1))).filter (fun k => k.val % 2 = 0)).card := by
      refine (Finset.card_bij (fun k _ => z k) ?_ ?_ ?_).symm
      · intro k hk
        rw [Finset.mem_filter] at hk
        exact Finset.mem_inter.mpr ⟨(hpar.2 h0Y k).1 hk.2, Finset.mem_image_of_mem z (Finset.mem_univ k)⟩
      · intro k1 _ k2 _ h; exact hzinj h
      · intro w hw
        rw [Finset.mem_inter, Finset.mem_image] at hw
        obtain ⟨hwY, k, _, rfl⟩ := hw
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩, rfl⟩
        by_contra hodd
        have hX := (hpar.2 h0Y k).2 (by omega)
        exact Finset.disjoint_right.mp B.hdisj hwY hX
    rw [hbij]
    have hbij2 : ((Finset.univ : Finset (Fin (l + 1))).filter (fun k => k.val % 2 = 0)).card =
        (Finset.range (l / 2 + 1)).card := by
      refine Finset.card_bij (fun k _ => k.val / 2) ?_ ?_ ?_
      · intro k hk; have := k.isLt; rw [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 heq
        rw [Finset.mem_filter] at hk1 hk2; exact Fin.ext (by omega)
      · intro m hm; rw [Finset.mem_range] at hm
        refine ⟨⟨2 * m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
    rw [hbij2, Finset.card_range]
  have hbounds : 3 ≤ l ∧ X1.card ≤ a - 1 ∧ 1 ≤ X0.card ∧ 1 ≤ Y0.card := by
    rcases hcase with ⟨huX, _, hl4, hpar_l, hlmax⟩ | ⟨huX, _, hl3, hpar_l, hlmax⟩ | ⟨huY, _, hl4, hpar_l, hlmax⟩
    · have := hX1_eq (hz0.symm ▸ huX); omega
    · have := hX1_eq (hz0.symm ▸ huX); omega
    · have := hY1_eq (hz0.symm ▸ huY); omega
  obtain ⟨hl3, ha1_le, ha0_pos, hb0_pos⟩ := hbounds
  -- Both a 2-path in X1 and a 2-path in Y1 exist along P (using indices 0,1,2 and 1,2,3)!
  have h2pathX : ∃ (i : ℕ) (hi : i + 2 ≤ l), z ⟨i, by omega⟩ ∈ B.X ∧ z ⟨i + 2, by omega⟩ ∈ B.X := by
    rcases hcase with ⟨huX, _, hl4, _, _⟩ | ⟨huX, _, hl3', _, _⟩ | ⟨huY, _, hl4, _, _⟩
    · exact ⟨0, by omega, (hpar.1 (hz0.symm ▸ huX) ⟨0, by omega⟩).1 rfl,
        (hpar.1 (hz0.symm ▸ huX) ⟨2, by omega⟩).1 (by dsimp)⟩
    · exact ⟨0, by omega, (hpar.1 (hz0.symm ▸ huX) ⟨0, by omega⟩).1 rfl,
        (hpar.1 (hz0.symm ▸ huX) ⟨2, by omega⟩).1 (by dsimp)⟩
    · exact ⟨1, by omega, (hpar.2 (hz0.symm ▸ huY) ⟨1, by omega⟩).2 rfl,
        (hpar.2 (hz0.symm ▸ huY) ⟨3, by omega⟩).2 (by dsimp)⟩
  have h2pathY : ∃ (j : ℕ) (hj : j + 2 ≤ l), z ⟨j, by omega⟩ ∈ B.Y ∧ z ⟨j + 2, by omega⟩ ∈ B.Y := by
    rcases hcase with ⟨huX, _, hl4, _, _⟩ | ⟨huX, _, hl3', _, _⟩ | ⟨huY, _, hl4, _, _⟩
    · exact ⟨1, by omega, (hpar.1 (hz0.symm ▸ huX) ⟨1, by omega⟩).2 rfl,
        (hpar.1 (hz0.symm ▸ huX) ⟨3, by omega⟩).2 (by dsimp)⟩
    · exact ⟨1, by omega, (hpar.1 (hz0.symm ▸ huX) ⟨1, by omega⟩).2 rfl,
        (hpar.1 (hz0.symm ▸ huX) ⟨3, by omega⟩).2 (by dsimp)⟩
    · exact ⟨0, by omega, (hpar.2 (hz0.symm ▸ huY) ⟨0, by omega⟩).1 rfl,
        (hpar.2 (hz0.symm ▸ huY) ⟨2, by omega⟩).1 (by dsimp)⟩
  -- Assume for contradiction no (u, v)-path of length l + 2 exists!
  by_contra hno
  have hno_z : ¬ HasPath G (z 0) (z (Fin.last l)) (l + 2) := by rwa [hz0, hzl]
  -- Split into Case 1 (E(X0, Y0) = ∅) vs Case 2 (∃ x0 ∈ X0, y0 ∈ Y0, x0 ~ y0)!
  by_cases hcross : ∃ x0 ∈ X0, ∃ y0 ∈ Y0, G.Adj x0 y0
  · -- Case 2: E(X0, Y0) != ∅
    obtain ⟨x0, hx0, y0, hy0, hx0y0⟩ := hcross
    have hx0X : x0 ∈ B.X := (Finset.mem_sdiff.mp hx0).1
    have hx0nP : x0 ∉ VP := (Finset.mem_sdiff.mp hx0).2
    have hy0Y : y0 ∈ B.Y := (Finset.mem_sdiff.mp hy0).1
    have hy0nP : y0 ∉ VP := (Finset.mem_sdiff.mp hy0).2
    let S := G.neighborFinset x0 ∩ Y1
    let T := G.neighborFinset y0 ∩ X1
    have hx0_split : (G.neighborFinset x0 ∩ Y0).card + S.card = G.degree x0 := by
      have hu : (G.neighborFinset x0 ∩ Y0) ∪ S = G.neighborFinset x0 := by
        ext w; simp only [S, Y0, Y1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hw
          have hwY : w ∈ B.Y := B.neighborFinset_subset_Y hx0X hw
          by_cases hP : w ∈ VP
          · exact Or.inr ⟨hw, hwY, hP⟩
          · exact Or.inl ⟨hw, hwY, hP⟩
      have hd : Disjoint (G.neighborFinset x0 ∩ Y0) S := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
      rw [← Finset.card_union_of_disjoint hd, hu, SimpleGraph.card_neighborFinset_eq_degree]
    have hy0_split : (G.neighborFinset y0 ∩ X0).card + T.card = G.degree y0 := by
      have hu : (G.neighborFinset y0 ∩ X0) ∪ T = G.neighborFinset y0 := by
        ext w; simp only [T, X0, X1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hw
          have hwX : w ∈ B.X := B.neighborFinset_subset_X hy0Y hw
          by_cases hP : w ∈ VP
          · exact Or.inr ⟨hw, hwX, hP⟩
          · exact Or.inl ⟨hw, hwX, hP⟩
      have hd : Disjoint (G.neighborFinset y0 ∩ X0) T := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
      rw [← Finset.card_union_of_disjoint hd, hu, SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hs0 : S.card = 0
    · -- Subcase 2a: s = 0
      obtain ⟨i, hi, hziX, hzi2X⟩ := h2pathX
      have hcn_Y0 : ∀ x ∈ B.X, 2 ≤ ((G.neighborFinset x ∩ Y0) ∩ (G.neighborFinset x0 ∩ Y0)).card := by
        intro x hxX
        have hx_split : (G.neighborFinset x ∩ Y0).card + (G.neighborFinset x ∩ Y1).card = G.degree x := by
          have hu : (G.neighborFinset x ∩ Y0) ∪ (G.neighborFinset x ∩ Y1) = G.neighborFinset x := by
            ext w; simp only [Y0, Y1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hw
              have hwY := B.neighborFinset_subset_Y hxX hw
              by_cases hP : w ∈ VP
              · exact Or.inr ⟨hw, hwY, hP⟩
              · exact Or.inl ⟨hw, hwY, hP⟩
          have hd : Disjoint (G.neighborFinset x ∩ Y0) (G.neighborFinset x ∩ Y1) := by
            rw [Finset.disjoint_left]; intro w h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
          rw [← Finset.card_union_of_disjoint hd, hu, SimpleGraph.card_neighborFinset_eq_degree]
        have hY1_le : (G.neighborFinset x ∩ Y1).card ≤ Y1.card := Finset.card_le_card Finset.inter_subset_right
        apply card_inter_ge_two Finset.inter_subset_right Finset.inter_subset_right
        have hdx := hdegX x hxX; have hdx0 := hdegX x0 hx0X; omega
      obtain ⟨y', hy'⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset (z ⟨i, by omega⟩) ∩ Y0) ∩ (G.neighborFinset x0 ∩ Y0)).card by have := hcn_Y0 _ hziX; omega)
      obtain ⟨y'', hy''⟩ := Finset.card_pos.mp (show 0 < (((G.neighborFinset (z ⟨i + 2, by omega⟩) ∩ Y0) ∩ (G.neighborFinset x0 ∩ Y0)).erase y').card by
        have h1 := hcn_Y0 _ hzi2X
        have h2 := Finset.pred_card_le_card_erase (s := (G.neighborFinset (z ⟨i + 2, by omega⟩) ∩ Y0) ∩ (G.neighborFinset x0 ∩ Y0)) (a := y')
        omega)
      rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hy'
      rw [Finset.mem_erase, Finset.mem_inter, Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hy''
      have hy'Y : y' ∈ B.Y := (Finset.mem_sdiff.mp hy'.1.2).1
      have hy''Y : y'' ∈ B.Y := (Finset.mem_sdiff.mp hy''.2.1.2).1
      exact hno_z (hasPath_replace_2_by_4 z hzinj hzadj hi
        (hXY_ne x0 hx0X y' hy'Y).symm hy''.1.symm (hXY_ne x0 hx0X y'' hy''Y)
        (hnot_on y' (Finset.mem_sdiff.mp hy'.1.2).2) (hnot_on x0 hx0nP)
        (hnot_on y'' (Finset.mem_sdiff.mp hy''.2.1.2).2)
        hy'.1.1 hy'.2.1.symm hy''.2.2.1 hy''.2.1.1.symm)
    · by_cases ht0 : T.card = 0
      · -- Subcase 2b: t = 0
        obtain ⟨j, hj, hzjY, hzj2Y⟩ := h2pathY
        have hcn_X0 : ∀ y ∈ B.Y, 2 ≤ ((G.neighborFinset y ∩ X0) ∩ (G.neighborFinset y0 ∩ X0)).card := by
          intro y hyY
          have hy_split : (G.neighborFinset y ∩ X0).card + (G.neighborFinset y ∩ X1).card = G.degree y := by
            have hu : (G.neighborFinset y ∩ X0) ∪ (G.neighborFinset y ∩ X1) = G.neighborFinset y := by
              ext w; simp only [X0, X1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hw
                have hwX := B.neighborFinset_subset_X hyY hw
                by_cases hP : w ∈ VP
                · exact Or.inr ⟨hw, hwX, hP⟩
                · exact Or.inl ⟨hw, hwX, hP⟩
            have hd : Disjoint (G.neighborFinset y ∩ X0) (G.neighborFinset y ∩ X1) := by
              rw [Finset.disjoint_left]; intro w h1 h2
              exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
            rw [← Finset.card_union_of_disjoint hd, hu, SimpleGraph.card_neighborFinset_eq_degree]
          have hX1_le : (G.neighborFinset y ∩ X1).card ≤ X1.card := Finset.card_le_card Finset.inter_subset_right
          apply card_inter_ge_two Finset.inter_subset_right Finset.inter_subset_right
          have hdy := hdegY y hyY; have hdy0 := hdegY y0 hy0Y; omega
        obtain ⟨x', hx'⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset (z ⟨j, by omega⟩) ∩ X0) ∩ (G.neighborFinset y0 ∩ X0)).card by have := hcn_X0 _ hzjY; omega)
        obtain ⟨x'', hx''⟩ := Finset.card_pos.mp (show 0 < (((G.neighborFinset (z ⟨j + 2, by omega⟩) ∩ X0) ∩ (G.neighborFinset y0 ∩ X0)).erase x').card by
          have h1 := hcn_X0 _ hzj2Y
          have h2 := Finset.pred_card_le_card_erase (s := (G.neighborFinset (z ⟨j + 2, by omega⟩) ∩ X0) ∩ (G.neighborFinset y0 ∩ X0)) (a := x')
          omega)
        rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx'
        rw [Finset.mem_erase, Finset.mem_inter, Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx''
        have hx'X : x' ∈ B.X := (Finset.mem_sdiff.mp hx'.1.2).1
        have hx''X : x'' ∈ B.X := (Finset.mem_sdiff.mp hx''.2.1.2).1
        exact hno_z (hasPath_replace_2_by_4 z hzinj hzadj hj
          (hXY_ne x' hx'X y0 hy0Y) hx''.1.symm (hXY_ne x'' hx''X y0 hy0Y).symm
          (hnot_on x' (Finset.mem_sdiff.mp hx'.1.2).2) (hnot_on y0 hy0nP)
          (hnot_on x'' (Finset.mem_sdiff.mp hx''.2.1.2).2)
          hx'.1.1 hx'.2.1.symm hx''.2.2.1 hx''.2.1.1.symm)
      · -- Subcase 2c: s >= 1 and t >= 1
        have hs1 : 1 ≤ S.card := by omega
        have ht1 : 1 ≤ T.card := by omega
        -- (1) For any z_p ∈ S and path-neighbor z_k of z_p, N_{Y0}(z_k) ∩ N_{Y0}(x0) = ∅!
        have hdisj_x : ∀ (p : Fin (l + 1)), z p ∈ S → ∀ (k : Fin (l + 1)),
            (p.val = k.val + 1 ∨ k.val = p.val + 1) →
            Disjoint (G.neighborFinset (z k) ∩ Y0) (G.neighborFinset x0 ∩ Y0) := by
          intro p hp k hpk
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy1 hy2
          have hyY : y ∈ B.Y := (Finset.mem_sdiff.mp hy1.2).1
          have hynP : y ∉ VP := (Finset.mem_sdiff.mp hy1.2).2
          have hx0zp : G.Adj x0 (z p) := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hp).1
          have hpk_lt := p.isLt; have hk_lt := k.isLt
          rcases hpk with h1 | h1
          · exact hno_z (hasPath_replace_1_by_3 z hzinj hzadj (i := k.val) (by omega)
              (hXY_ne x0 hx0X y hyY).symm (hnot_on y hynP) (hnot_on x0 hx0nP)
              (by convert hy1.1 using 2) hy2.1.symm
              (by convert hx0zp using 2; exact Fin.ext (by dsimp; omega)))
          · exact hno_z (hasPath_replace_1_by_3 z hzinj hzadj (i := p.val) (by omega)
              (hXY_ne x0 hx0X y hyY) (hnot_on x0 hx0nP) (hnot_on y hynP)
              (by convert hx0zp.symm using 2) hy2.1
              (by convert hy1.1.symm using 2; exact Fin.ext (by dsimp; omega)))
        have hdisj_y : ∀ (q : Fin (l + 1)), z q ∈ T → ∀ (k : Fin (l + 1)),
            (q.val = k.val + 1 ∨ k.val = q.val + 1) →
            Disjoint (G.neighborFinset (z k) ∩ X0) (G.neighborFinset y0 ∩ X0) := by
          intro q hq k hqk
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx1 hx2
          have hxX : x ∈ B.X := (Finset.mem_sdiff.mp hx1.2).1
          have hxnP : x ∉ VP := (Finset.mem_sdiff.mp hx1.2).2
          have hy0zq : G.Adj y0 (z q) := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hq).1
          have hq_lt := q.isLt; have hk_lt := k.isLt
          rcases hqk with h1 | h1
          · exact hno_z (hasPath_replace_1_by_3 z hzinj hzadj (i := k.val) (by omega)
              (hXY_ne x hxX y0 hy0Y) (hnot_on x hxnP) (hnot_on y0 hy0nP)
              (by convert hx1.1 using 2) hx2.1.symm
              (by convert hy0zq using 2; exact Fin.ext (by dsimp; omega)))
          · exact hno_z (hasPath_replace_1_by_3 z hzinj hzadj (i := q.val) (by omega)
              (hXY_ne x hxX y0 hy0Y).symm (hnot_on y0 hy0nP) (hnot_on x hxnP)
              (by convert hy0zq.symm using 2) hx2.1
              (by convert hx1.1.symm using 2; exact Fin.ext (by dsimp; omega)))
        -- Deduce s >= 2 and t >= 2!
        have hs2 : 2 ≤ S.card := by
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          have hwP : w ∈ VP := (Finset.mem_inter.mp (Finset.mem_inter.mp hw).2).2
          rw [Finset.mem_image] at hwP
          obtain ⟨p, _, rfl⟩ := hwP
          have hp_lt := p.isLt
          have hex_k : ∃ k : Fin (l + 1), (p.val = k.val + 1 ∨ k.val = p.val + 1) ∧ G.Adj (z k) (z p) := by
            by_cases hp0 : p.val = 0
            · refine ⟨⟨1, by omega⟩, Or.inr (by dsimp; omega), ?_⟩
              have heq : p = (⟨0, by omega⟩ : Fin l).castSucc := Fin.ext (by simp [hp0])
              rw [heq]; exact (hzadj ⟨0, by omega⟩).symm
            · refine ⟨⟨p.val - 1, by omega⟩, Or.inl (by dsimp; omega), ?_⟩
              convert hzadj ⟨p.val - 1, by omega⟩ using 2
              · rfl
              · exact Fin.ext (by simp [Fin.succ]; omega)
          obtain ⟨k, hpk, hadj_kp⟩ := hex_k
          have hzkX : z k ∈ B.X := B.mem_X_of_adj (Finset.mem_inter.mp (Finset.mem_inter.mp hw).2).1 hadj_kp.symm
          have hd := hdisj_x p hw k hpk
          have hu_le : (G.neighborFinset (z k) ∩ Y0).card + (G.neighborFinset x0 ∩ Y0).card ≤ Y0.card := by
            rw [← Finset.card_union_of_disjoint hd]
            exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
          have hzk_split : (G.neighborFinset (z k) ∩ Y0).card + (G.neighborFinset (z k) ∩ Y1).card = G.degree (z k) := by
            have hu : (G.neighborFinset (z k) ∩ Y0) ∪ (G.neighborFinset (z k) ∩ Y1) = G.neighborFinset (z k) := by
              ext y; simp only [Y0, Y1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hy
                have hyY := B.neighborFinset_subset_Y hzkX hy
                by_cases hP : y ∈ VP
                · exact Or.inr ⟨hy, hyY, hP⟩
                · exact Or.inl ⟨hy, hyY, hP⟩
            have hd2 : Disjoint (G.neighborFinset (z k) ∩ Y0) (G.neighborFinset (z k) ∩ Y1) := by
              rw [Finset.disjoint_left]; intro y h1 h2
              exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
            rw [← Finset.card_union_of_disjoint hd2, hu, SimpleGraph.card_neighborFinset_eq_degree]
          have hY1_le : (G.neighborFinset (z k) ∩ Y1).card ≤ Y1.card := Finset.card_le_card Finset.inter_subset_right
          have hdxk := hdegX (z k) hzkX; have hdx0 := hdegX x0 hx0X; omega
        have ht2 : 2 ≤ T.card := by
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
          have hwP : w ∈ VP := (Finset.mem_inter.mp (Finset.mem_inter.mp hw).2).2
          rw [Finset.mem_image] at hwP
          obtain ⟨q, _, rfl⟩ := hwP
          have hq_lt := q.isLt
          have hex_k : ∃ k : Fin (l + 1), (q.val = k.val + 1 ∨ k.val = q.val + 1) ∧ G.Adj (z k) (z q) := by
            by_cases hq0 : q.val = 0
            · refine ⟨⟨1, by omega⟩, Or.inr (by dsimp; omega), ?_⟩
              have heq : q = (⟨0, by omega⟩ : Fin l).castSucc := Fin.ext (by simp [hq0])
              rw [heq]; exact (hzadj ⟨0, by omega⟩).symm
            · refine ⟨⟨q.val - 1, by omega⟩, Or.inl (by dsimp; omega), ?_⟩
              convert hzadj ⟨q.val - 1, by omega⟩ using 2
              · rfl
              · exact Fin.ext (by simp [Fin.succ]; omega)
          obtain ⟨k, hqk, hadj_kq⟩ := hex_k
          have hzkY : z k ∈ B.Y := B.mem_Y_of_adj (Finset.mem_inter.mp (Finset.mem_inter.mp hw).2).1 hadj_kq.symm
          have hd := hdisj_y q hw k hqk
          have hu_le : (G.neighborFinset (z k) ∩ X0).card + (G.neighborFinset y0 ∩ X0).card ≤ X0.card := by
            rw [← Finset.card_union_of_disjoint hd]
            exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
          have hzk_split : (G.neighborFinset (z k) ∩ X0).card + (G.neighborFinset (z k) ∩ X1).card = G.degree (z k) := by
            have hu : (G.neighborFinset (z k) ∩ X0) ∪ (G.neighborFinset (z k) ∩ X1) = G.neighborFinset (z k) := by
              ext x; simp only [X0, X1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hx
                have hxX := B.neighborFinset_subset_X hzkY hx
                by_cases hP : x ∈ VP
                · exact Or.inr ⟨hx, hxX, hP⟩
                · exact Or.inl ⟨hx, hxX, hP⟩
            have hd2 : Disjoint (G.neighborFinset (z k) ∩ X0) (G.neighborFinset (z k) ∩ X1) := by
              rw [Finset.disjoint_left]; intro x h1 h2
              exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
            rw [← Finset.card_union_of_disjoint hd2, hu, SimpleGraph.card_neighborFinset_eq_degree]
          have hX1_le : (G.neighborFinset (z k) ∩ X1).card ≤ X1.card := Finset.card_le_card Finset.inter_subset_right
          have hdyk := hdegY (z k) hzkY; have hdy0 := hdegY y0 hy0Y; omega
        -- (2) Left-shifts S^- and T^- have no edges between them!
        let Sidx : Finset (Fin (l + 1)) := Finset.univ.filter (fun p => 0 < p.val ∧ z p ∈ S)
        let Tidx : Finset (Fin (l + 1)) := Finset.univ.filter (fun q => 0 < q.val ∧ z q ∈ T)
        let Sminus : Finset V := Sidx.image (fun p => z ⟨p.val - 1, by have := p.isLt; omega⟩)
        let Tminus : Finset V := Tidx.image (fun q => z ⟨q.val - 1, by have := q.isLt; omega⟩)
        have hSidx_card : S.card - 1 ≤ Sidx.card := by
          have hsub : S.erase (z 0) ⊆ Sidx.image z := by
            intro w hw
            rw [Finset.mem_erase] at hw
            have hwP : w ∈ VP := (Finset.mem_inter.mp (Finset.mem_inter.mp hw.2).2).2
            rw [Finset.mem_image] at hwP
            obtain ⟨p, _, rfl⟩ := hwP
            refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_, hw.2⟩, rfl⟩
            by_contra h0; apply hw.1; congr 1; exact Fin.ext (by dsimp; omega)
          have hle : (S.erase (z 0)).card ≤ Sidx.card :=
            (Finset.card_le_card hsub).trans Finset.card_image_le
          have h1 := Finset.pred_card_le_card_erase (s := S) (a := z 0)
          omega
        have hTidx_card : T.card - 1 ≤ Tidx.card := by
          have hsub : T.erase (z 0) ⊆ Tidx.image z := by
            intro w hw
            rw [Finset.mem_erase] at hw
            have hwP : w ∈ VP := (Finset.mem_inter.mp (Finset.mem_inter.mp hw.2).2).2
            rw [Finset.mem_image] at hwP
            obtain ⟨q, _, rfl⟩ := hwP
            refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_, hw.2⟩, rfl⟩
            by_contra h0; apply hw.1; congr 1; exact Fin.ext (by dsimp; omega)
          have hle : (T.erase (z 0)).card ≤ Tidx.card :=
            (Finset.card_le_card hsub).trans Finset.card_image_le
          have h1 := Finset.pred_card_le_card_erase (s := T) (a := z 0)
          omega
        have hSm_card : Sminus.card = Sidx.card := by
          refine Finset.card_image_of_injOn (fun p1 hp1 p2 hp2 heq => ?_)
          rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
          have := Fin.mk.inj (hzinj heq); exact Fin.ext (by omega)
        have hTm_card : Tminus.card = Tidx.card := by
          refine Finset.card_image_of_injOn (fun q1 hq1 q2 hq2 heq => ?_)
          rw [Finset.mem_coe, Finset.mem_filter] at hq1 hq2
          have := Fin.mk.inj (hzinj heq); exact Fin.ext (by omega)
        have hSm_sub : Sminus ⊆ X1 := by
          intro x hx; rw [Finset.mem_image] at hx
          obtain ⟨p, hp, rfl⟩ := hx
          rw [Finset.mem_filter] at hp
          have hp_lt := p.isLt
          have hadj_p : G.Adj (z ⟨p.val - 1, by omega⟩) (z p) := by
            convert hzadj ⟨p.val - 1, by omega⟩ using 2
            · rfl
            · exact Fin.ext (by simp [Fin.succ]; omega)
          exact Finset.mem_inter.mpr ⟨B.mem_X_of_adj (Finset.mem_inter.mp (Finset.mem_inter.mp hp.2.2).2).1 hadj_p.symm,
            Finset.mem_image_of_mem z (Finset.mem_univ _)⟩
        have hTm_sub : Tminus ⊆ Y1 := by
          intro y hy; rw [Finset.mem_image] at hy
          obtain ⟨q, hq, rfl⟩ := hy
          rw [Finset.mem_filter] at hq
          have hq_lt := q.isLt
          have hadj_q : G.Adj (z ⟨q.val - 1, by omega⟩) (z q) := by
            convert hzadj ⟨q.val - 1, by omega⟩ using 2
            · rfl
            · exact Fin.ext (by simp [Fin.succ]; omega)
          exact Finset.mem_inter.mpr ⟨B.mem_Y_of_adj (Finset.mem_inter.mp (Finset.mem_inter.mp hq.2.2).2).1 hadj_q.symm,
            Finset.mem_image_of_mem z (Finset.mem_univ _)⟩
        -- No edge between Sminus and Tminus!
        have hno_ST : ∀ p ∈ Sidx, ∀ q ∈ Tidx,
            ¬ G.Adj (z ⟨p.val - 1, by have := p.isLt; omega⟩) (z ⟨q.val - 1, by have := q.isLt; omega⟩) := by
          intro p hp q hq hadj_pq
          rw [Finset.mem_filter] at hp hq
          have hp_lt := p.isLt; have hq_lt := q.isLt
          have hzpY : z p ∈ B.Y := (Finset.mem_inter.mp (Finset.mem_inter.mp hp.2.2).2).1
          have hzqX : z q ∈ B.X := (Finset.mem_inter.mp (Finset.mem_inter.mp hq.2.2).2).1
          have hx0zp : G.Adj x0 (z p) := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hp.2.2).1
          have hy0zq : G.Adj y0 (z q) := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hq.2.2).1
          have hpq_ne : p.val ≠ q.val := fun h =>
            hXY_ne (z q) hzqX (z p) hzpY (congrArg z (Fin.ext h.symm))
          by_cases h1 : p.val + 1 = q.val
          · exact hno_z (hasPath_replace_1_by_3 z hzinj hzadj (i := p.val) (by omega)
              (hXY_ne x0 hx0X y0 hy0Y) (hnot_on x0 hx0nP) (hnot_on y0 hy0nP)
              (by convert hx0zp.symm using 2) hx0y0
              (by convert hy0zq using 2; exact Fin.ext (by dsimp; omega)))
          · by_cases h2 : q.val + 1 = p.val
            · exact hno_z (hasPath_replace_1_by_3 z hzinj hzadj (i := q.val) (by omega)
                (hXY_ne x0 hx0X y0 hy0Y).symm (hnot_on y0 hy0nP) (hnot_on x0 hx0nP)
                (by convert hy0zq.symm using 2) hx0y0.symm
                (by convert hx0zp using 2; exact Fin.ext (by dsimp; omega)))
            · by_cases hlt : p.val < q.val
              · exact hno_z (hasPath_surgery_sub2c z hzinj hzadj (p := p.val) (q := q.val)
                  hp.2.1 (by omega) (by omega) (hXY_ne x0 hx0X y0 hy0Y)
                  (hnot_on x0 hx0nP) (hnot_on y0 hy0nP) hadj_pq
                  (by convert hx0zp.symm using 2) hx0y0 (by convert hy0zq using 2))
              · exact hno_z (hasPath_surgery_sub2c z hzinj hzadj (p := q.val) (q := p.val)
                  hq.2.1 (by omega) (by omega) (hXY_ne x0 hx0X y0 hy0Y).symm
                  (hnot_on y0 hy0nP) (hnot_on x0 hx0nP) hadj_pq.symm
                  (by convert hy0zq.symm using 2) hx0y0.symm (by convert hx0zp using 2))
        -- (3) Two-sided degree contradiction: t <= s - 1 AND s <= t - 1!
        obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < Sidx.card)
        have hp0_f := Finset.mem_filter.mp hp0
        have hp0_lt := p0.isLt
        let xStar := z ⟨p0.val - 1, by omega⟩
        have hxStar_mem : xStar ∈ Sminus := Finset.mem_image_of_mem _ hp0
        have hxStarX : xStar ∈ B.X := (Finset.mem_inter.mp (hSm_sub hxStar_mem)).1
        have hxStar_disj_Y0 : Disjoint (G.neighborFinset xStar ∩ Y0) (G.neighborFinset x0 ∩ Y0) :=
          hdisj_x p0 hp0_f.2.2 ⟨p0.val - 1, by omega⟩ (Or.inl (by dsimp; omega))
        have hxStar_disj_Tm : Disjoint (G.neighborFinset xStar ∩ Y1) Tminus := by
          rw [Finset.disjoint_right]
          intro y hyTm hyN
          rw [Finset.mem_image] at hyTm; obtain ⟨q, hq, rfl⟩ := hyTm
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hyN
          exact hno_ST p0 hp0 q hq hyN.1
        have hxStar_Y1_le : (G.neighborFinset xStar ∩ Y1).card + Tminus.card ≤ Y1.card := by
          rw [← Finset.card_union_of_disjoint hxStar_disj_Tm]
          exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right hTm_sub)
        have hxStar_Y0_le : (G.neighborFinset xStar ∩ Y0).card + (G.neighborFinset x0 ∩ Y0).card ≤ Y0.card := by
          rw [← Finset.card_union_of_disjoint hxStar_disj_Y0]
          exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
        have hxStar_split : (G.neighborFinset xStar ∩ Y0).card + (G.neighborFinset xStar ∩ Y1).card = G.degree xStar := by
          have hu : (G.neighborFinset xStar ∩ Y0) ∪ (G.neighborFinset xStar ∩ Y1) = G.neighborFinset xStar := by
            ext y; simp only [Y0, Y1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hy; have hyY := B.neighborFinset_subset_Y hxStarX hy
              by_cases hP : y ∈ VP
              · exact Or.inr ⟨hy, hyY, hP⟩
              · exact Or.inl ⟨hy, hyY, hP⟩
          have hd2 : Disjoint (G.neighborFinset xStar ∩ Y0) (G.neighborFinset xStar ∩ Y1) := by
            rw [Finset.disjoint_left]; intro y h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
          rw [← Finset.card_union_of_disjoint hd2, hu, SimpleGraph.card_neighborFinset_eq_degree]
        have h_t_le : T.card + 1 ≤ S.card := by
          have h1 := hdegX xStar hxStarX; have h2 := hdegX x0 hx0X; omega
        -- Symmetrically pick q0 ∈ Tidx to get S.card + 1 <= T.card!
        obtain ⟨q0, hq0⟩ := Finset.card_pos.mp (by omega : 0 < Tidx.card)
        have hq0_f := Finset.mem_filter.mp hq0
        have hq0_lt := q0.isLt
        let yStar := z ⟨q0.val - 1, by omega⟩
        have hyStar_mem : yStar ∈ Tminus := Finset.mem_image_of_mem _ hq0
        have hyStarY : yStar ∈ B.Y := (Finset.mem_inter.mp (hTm_sub hyStar_mem)).1
        have hyStar_disj_X0 : Disjoint (G.neighborFinset yStar ∩ X0) (G.neighborFinset y0 ∩ X0) :=
          hdisj_y q0 hq0_f.2.2 ⟨q0.val - 1, by omega⟩ (Or.inl (by dsimp; omega))
        have hyStar_disj_Sm : Disjoint (G.neighborFinset yStar ∩ X1) Sminus := by
          rw [Finset.disjoint_right]
          intro x hxSm hxN
          rw [Finset.mem_image] at hxSm; obtain ⟨p, hp, rfl⟩ := hxSm
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hxN
          exact hno_ST p hp q0 hq0 hxN.1.symm
        have hyStar_X1_le : (G.neighborFinset yStar ∩ X1).card + Sminus.card ≤ X1.card := by
          rw [← Finset.card_union_of_disjoint hyStar_disj_Sm]
          exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right hSm_sub)
        have hyStar_X0_le : (G.neighborFinset yStar ∩ X0).card + (G.neighborFinset y0 ∩ X0).card ≤ X0.card := by
          rw [← Finset.card_union_of_disjoint hyStar_disj_X0]
          exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
        have hyStar_split : (G.neighborFinset yStar ∩ X0).card + (G.neighborFinset yStar ∩ X1).card = G.degree yStar := by
          have hu : (G.neighborFinset yStar ∩ X0) ∪ (G.neighborFinset yStar ∩ X1) = G.neighborFinset yStar := by
            ext x; simp only [X0, X1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hx; have hxX := B.neighborFinset_subset_X hyStarY hx
              by_cases hP : x ∈ VP
              · exact Or.inr ⟨hx, hxX, hP⟩
              · exact Or.inl ⟨hx, hxX, hP⟩
          have hd2 : Disjoint (G.neighborFinset yStar ∩ X0) (G.neighborFinset yStar ∩ X1) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
          rw [← Finset.card_union_of_disjoint hd2, hu, SimpleGraph.card_neighborFinset_eq_degree]
        have h1 := hdegY yStar hyStarY; have h2 := hdegY y0 hy0Y; omega
  · -- Case 1: E(X0, Y0) = ∅
    push Not at hcross
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < X0.card)
    obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < Y0.card)
    have hx0X : x0 ∈ B.X := (Finset.mem_sdiff.mp hx0).1
    have hx0nP : x0 ∉ VP := (Finset.mem_sdiff.mp hx0).2
    have hy0Y : y0 ∈ B.Y := (Finset.mem_sdiff.mp hy0).1
    have hy0nP : y0 ∉ VP := (Finset.mem_sdiff.mp hy0).2
    have hx0_sub : G.neighborFinset x0 ⊆ Y1 := by
      intro w hw
      have hwY := B.neighborFinset_subset_Y hx0X hw
      refine Finset.mem_inter.mpr ⟨hwY, ?_⟩
      by_contra hnotP
      exact hcross x0 hx0 w (Finset.mem_sdiff.mpr ⟨hwY, hnotP⟩) ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
    have hy0_sub : G.neighborFinset y0 ⊆ X1 := by
      intro w hw
      have hwX := B.neighborFinset_subset_X hy0Y hw
      refine Finset.mem_inter.mpr ⟨hwX, ?_⟩
      by_contra hnotP
      exact hcross w (Finset.mem_sdiff.mpr ⟨hwX, hnotP⟩) y0 hy0 ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).symm
    let MXY : Finset (Fin l) := Finset.univ.filter (fun k => z k.castSucc ∈ B.X ∧ z k.succ ∈ B.Y)
    let Aset : Finset (Fin l) := MXY.filter (fun k => G.Adj y0 (z k.castSucc))
    let Bset : Finset (Fin l) := MXY.filter (fun k => G.Adj x0 (z k.succ))
    have hM_le : MXY.card ≤ X1.card := by
      refine Finset.card_le_card_of_injOn (fun k => z k.castSucc) ?_ ?_
      · intro k hk; rw [Finset.mem_coe, Finset.mem_filter] at hk
        exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hk.2.1, Finset.mem_image_of_mem z (Finset.mem_univ _)⟩)
      · intro k1 _ k2 _ heq; exact Fin.ext (Fin.mk.inj (hzinj heq))
    -- Lower bound |(N(y0).erase (z (last l)))| <= |Aset| and |(N(x0).erase (z 0))| <= |Bset|!
    have hA_er : ((G.neighborFinset y0).erase (z (Fin.last l))).card ≤ Aset.card := by
      refine Finset.card_le_card_of_injOn
        (fun w => if h : ∃ k : Fin l, z k.castSucc = w then h.choose else ⟨0, by omega⟩) ?_ ?_
      · intro w hw
        rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
        have hwX1 := hy0_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw.2)
        rw [Finset.mem_inter, Finset.mem_image] at hwX1
        obtain ⟨hwX, k0, _, rfl⟩ := hwX1
        have hk0_lt : k0.val < l := by
          have hlt := k0.isLt
          by_contra hge; apply hw.1; congr 1; exact Fin.ext (by simp [Fin.last]; omega)
        have hex : ∃ k : Fin l, z k.castSucc = z k0 := ⟨⟨k0.val, hk0_lt⟩, rfl⟩
        simp only [dif_pos hex, Finset.mem_coe, Aset, MXY, Finset.mem_filter, Finset.mem_univ, true_and]
        set k := hex.choose
        have hk_eq : z k.castSucc = z k0 := hex.choose_spec
        have hzkY : z k.succ ∈ B.Y := B.mem_Y_of_adj (hk_eq.symm ▸ hwX) (hzadj k)
        exact ⟨⟨hk_eq.symm ▸ hwX, hzkY⟩, hk_eq.symm ▸ hw.2⟩
      · intro w1 hw1 w2 hw2 heq
        rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw1 hw2
        have h1 := hy0_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw1.2)
        have h2 := hy0_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw2.2)
        rw [Finset.mem_inter, Finset.mem_image] at h1 h2
        obtain ⟨_, k1, _, hk1⟩ := h1; obtain ⟨_, k2, _, hk2⟩ := h2
        have hex1 : ∃ k : Fin l, z k.castSucc = w1 := by
          have hlt : k1.val < l := by have := k1.isLt; by_contra hge; apply hw1.1; rw [← hk1]; congr 1; exact Fin.ext (by simp [Fin.last]; omega)
          exact ⟨⟨k1.val, hlt⟩, hk1⟩
        have hex2 : ∃ k : Fin l, z k.castSucc = w2 := by
          have hlt : k2.val < l := by have := k2.isLt; by_contra hge; apply hw2.1; rw [← hk2]; congr 1; exact Fin.ext (by simp [Fin.last]; omega)
          exact ⟨⟨k2.val, hlt⟩, hk2⟩
        simp only [dif_pos hex1, dif_pos hex2] at heq
        rw [← hex1.choose_spec, ← hex2.choose_spec, heq]
    have hA_ge : G.degree y0 - 1 ≤ Aset.card := by
      have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset y0) (a := z (Fin.last l))
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1; omega
    have hB_er : ((G.neighborFinset x0).erase (z 0)).card ≤ Bset.card := by
      refine Finset.card_le_card_of_injOn
        (fun w => if h : ∃ k : Fin l, z k.succ = w then h.choose else ⟨0, by omega⟩) ?_ ?_
      · intro w hw
        rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
        have hwY1 := hx0_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw.2)
        rw [Finset.mem_inter, Finset.mem_image] at hwY1
        obtain ⟨hwY, k0, _, rfl⟩ := hwY1
        have hk0_pos : 0 < k0.val := by
          by_contra h0; apply hw.1; congr 1; exact Fin.ext (by dsimp; omega)
        have hk0_lt := k0.isLt
        have hex : ∃ k : Fin l, z k.succ = z k0 :=
          ⟨⟨k0.val - 1, by omega⟩, by congr 1; exact Fin.ext (by simp [Fin.succ]; omega)⟩
        simp only [dif_pos hex, Finset.mem_coe, Bset, MXY, Finset.mem_filter, Finset.mem_univ, true_and]
        set k := hex.choose
        have hk_eq : z k.succ = z k0 := hex.choose_spec
        have hzkX : z k.castSucc ∈ B.X := B.mem_X_of_adj (hk_eq.symm ▸ hwY) (hzadj k).symm
        exact ⟨⟨hzkX, hk_eq.symm ▸ hwY⟩, hk_eq.symm ▸ hw.2⟩
      · intro w1 hw1 w2 hw2 heq
        rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw1 hw2
        have h1 := hx0_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw1.2)
        have h2 := hx0_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw2.2)
        rw [Finset.mem_inter, Finset.mem_image] at h1 h2
        obtain ⟨_, k1, _, hk1⟩ := h1; obtain ⟨_, k2, _, hk2⟩ := h2
        have hex1 : ∃ k : Fin l, z k.succ = w1 := by
          have h0 : 0 < k1.val := by by_contra h; apply hw1.1; rw [← hk1]; congr 1; exact Fin.ext (by dsimp; omega)
          have := k1.isLt
          exact ⟨⟨k1.val - 1, by omega⟩, by rw [← hk1]; congr 1; exact Fin.ext (by simp [Fin.succ]; omega)⟩
        have hex2 : ∃ k : Fin l, z k.succ = w2 := by
          have h0 : 0 < k2.val := by by_contra h; apply hw2.1; rw [← hk2]; congr 1; exact Fin.ext (by dsimp; omega)
          have := k2.isLt
          exact ⟨⟨k2.val - 1, by omega⟩, by rw [← hk2]; congr 1; exact Fin.ext (by simp [Fin.succ]; omega)⟩
        simp only [dif_pos hex1, dif_pos hex2] at heq
        rw [← hex1.choose_spec, ← hex2.choose_spec, heq]
    have hB_ge : G.degree x0 - 1 ≤ Bset.card := by
      have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset x0) (a := z 0)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1; omega
    have hAB_sum : G.degree y0 + G.degree x0 - 1 ≤ Aset.card + Bset.card := by
      rcases hcase with ⟨huX, _, _, _, _⟩ | ⟨huX, _, _, _, _⟩ | ⟨_, hvY, _, _, _⟩
      · have hz0_not : z 0 ∉ G.neighborFinset x0 := fun h =>
          Finset.disjoint_left.mp B.hdisj (hz0.symm ▸ huX) (B.neighborFinset_subset_Y hx0X h)
        rw [Finset.erase_eq_of_notMem hz0_not, SimpleGraph.card_neighborFinset_eq_degree] at hB_er
        omega
      · have hz0_not : z 0 ∉ G.neighborFinset x0 := fun h =>
          Finset.disjoint_left.mp B.hdisj (hz0.symm ▸ huX) (B.neighborFinset_subset_Y hx0X h)
        rw [Finset.erase_eq_of_notMem hz0_not, SimpleGraph.card_neighborFinset_eq_degree] at hB_er
        omega
      · have hzl_not : z (Fin.last l) ∉ G.neighborFinset y0 := fun h =>
          Finset.disjoint_right.mp B.hdisj (hzl.symm ▸ hvY) (B.neighborFinset_subset_X hy0Y h)
        rw [Finset.erase_eq_of_notMem hzl_not, SimpleGraph.card_neighborFinset_eq_degree] at hA_er
        omega
    have hAB_inter : 2 ≤ (Aset ∩ Bset).card := by
      apply card_inter_ge_two (show Aset ⊆ MXY from Finset.filter_subset _ _) (show Bset ⊆ MXY from Finset.filter_subset _ _)
      have hdy0 := hdegY y0 hy0Y; have hdx0 := hdegX x0 hx0X; omega
    obtain ⟨k1, hk1, k2, hk2, hk12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Aset ∩ Bset).card)
    have hord : ∃ i j : Fin l, i ∈ Aset ∩ Bset ∧ j ∈ Aset ∩ Bset ∧ i.val < j.val := by
      rcases lt_or_gt_of_ne (fun h => hk12 (Fin.ext h)) with h | h
      · exact ⟨k1, k2, hk1, hk2, h⟩
      · exact ⟨k2, k1, hk2, hk1, h⟩
    obtain ⟨i, j, hiAB, hjAB, hij_lt⟩ := hord
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hiAB hjAB
    have hi_lt := i.isLt; have hj_lt := j.isLt
    -- Since z i.castSucc ∈ X and z j.castSucc ∈ X, they cannot be adjacent on P, so i + 2 <= j!
    have hij2 : i.val + 2 ≤ j.val := by
      by_contra hlt
      have heq : j.val = i.val + 1 := by omega
      have hsame : z i.succ = z j.castSucc := by congr 1; exact Fin.ext (by simp [Fin.succ, heq])
      exact Finset.disjoint_left.mp B.hdisj hjAB.1.1.2.1 (hsame ▸ hiAB.1.1.2.2)
    exact hno_z (hasPath_surgery_case1 z hzinj hzadj (i := i.val) (j := j.val) hij2 hj_lt
      (hXY_ne x0 hx0X y0 hy0Y).symm (hnot_on y0 hy0nP) (hnot_on x0 hx0nP)
      hiAB.1.2.symm hjAB.1.2
      (by convert hiAB.2.2.symm using 2; exact Fin.ext (by simp [Fin.succ]))
      (by convert hjAB.2.2 using 2; exact Fin.ext (by simp [Fin.succ])))

/- ### Section 4: Main Asymmetric DFLY Bipanconnectivity Theorem -/

/-- Asymmetric DFLY Bipanconnectivity Theorem (`ASYM_DFLY_PROOF.md`, accepted `#10`):
In a bipartite graph `G` with bipartition `(X, Y)` of sizes `2 <= |X| = a <= |Y| = b`
and minimum degrees `deg(x) >= (b + 1) / 2 + 1` (`x ∈ X`), `deg(y) >= (a + 1) / 2 + 1` (`y ∈ Y`):
1. Every distinct `u, v ∈ X` are joined by paths of all even lengths `l ∈ [2, 2 * a - 2]`.
2. Every `u ∈ X, v ∈ Y` (or `u ∈ Y, v ∈ X`) are joined by paths of all odd lengths `l ∈ [3, 2 * a - 1]`.
3. Every distinct `u, v ∈ Y` are joined by paths of all even lengths `l ∈ [2, min (2 * a) (2 * b - 2)]`. -/
theorem asym_dfly_bipanconnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : Bipartition G)
    (ha2 : 2 ≤ B.X.card) (hab : B.X.card ≤ B.Y.card)
    (hdegX : ∀ x ∈ B.X, (B.Y.card + 1) / 2 + 1 ≤ G.degree x)
    (hdegY : ∀ y ∈ B.Y, (B.X.card + 1) / 2 + 1 ≤ G.degree y) :
    (∀ u ∈ B.X, ∀ v ∈ B.X, u ≠ v → ∀ l, 2 ≤ l → l ≤ 2 * B.X.card - 2 → l % 2 = 0 → HasPath G u v l) ∧
    (∀ u ∈ B.X, ∀ v ∈ B.Y, ∀ l, 3 ≤ l → l ≤ 2 * B.X.card - 1 → l % 2 = 1 → HasPath G u v l) ∧
    (∀ u ∈ B.Y, ∀ v ∈ B.X, ∀ l, 3 ≤ l → l ≤ 2 * B.X.card - 1 → l % 2 = 1 → HasPath G u v l) ∧
    (∀ u ∈ B.Y, ∀ v ∈ B.Y, u ≠ v → ∀ l, 2 ≤ l → l ≤ min (2 * B.X.card) (2 * B.Y.card - 2) → l % 2 = 0 → HasPath G u v l) := by
  have hrev : ∀ {u v : V} {l : ℕ}, HasPath G u v l → HasPath G v u l := by
    intro u v l ⟨p, hp, hlen⟩
    exact ⟨p.reverse, hp.reverse, by simp [hlen]⟩
  by_cases ha3 : B.X.card ≤ 3
  · -- Step 0: a ∈ {2, 3} -> G = K_{a, b}!
    have hcomp : ∀ x ∈ B.X, ∀ y ∈ B.Y, G.Adj x y := by
      intro x hx y hy
      have hdy : B.X.card ≤ (G.neighborFinset y).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdegY y hy; omega
      have hsub := B.neighborFinset_subset_X hy
      have heq : G.neighborFinset y = B.X := Finset.eq_of_subset_of_card_le hsub hdy
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp (heq.symm ▸ hx) |>.symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu v hv huv l hl2 hlmax hpar
      exact hasPath_complete_bipartite B hcomp huv hl2 (Or.inl ⟨hu, hv, hpar, by omega, by omega⟩)
    · intro u hu v hv l hl3 hlmax hpar
      have huv : u ≠ v := fun h => Finset.disjoint_left.mp B.hdisj hu (h ▸ hv)
      exact hasPath_complete_bipartite B hcomp huv (by omega) (Or.inr (Or.inl ⟨hu, hv, hpar, by omega, by omega⟩))
    · intro u hu v hv l hl3 hlmax hpar
      have hvu : v ≠ u := fun h => Finset.disjoint_left.mp B.hdisj hv (h ▸ hu)
      exact hrev (hasPath_complete_bipartite B hcomp hvu (by omega) (Or.inr (Or.inl ⟨hv, hu, hpar, by omega, by omega⟩)))
    · intro u hu v hv huv l hl2 hlmax hpar
      exact hasPath_complete_bipartite B hcomp huv hl2 (Or.inr (Or.inr ⟨hu, hv, hpar, by omega, by omega⟩))
  · -- Main case: a >= 4 (so b >= 4)
    have ha4 : 4 ≤ B.X.card := by omega
    have hb4 : 4 ≤ B.Y.card := by omega
    -- Swap bipartition helper for YY base case!
    let Bswap : Bipartition G :=
      ⟨B.Y, B.X, B.hdisj.symm, by rw [Finset.union_comm, B.hcover],
        fun u v h => (B.hedge u v h).symm⟩
    have hXX : ∀ u ∈ B.X, ∀ v ∈ B.X, u ≠ v → ∀ l, 2 ≤ l → l ≤ 2 * B.X.card - 2 → l % 2 = 0 → HasPath G u v l := by
      intro u hu v hv huv l hl2 hlmax hpar
      have hbase := asym_dfly_base_same B hdegX hdegY ha4 hb4 hu hv huv
      by_cases hl2_eq : l = 2
      · exact hl2_eq ▸ hbase.1
      · suffices ∀ m : ℕ, 4 + 2 * m ≤ 2 * B.X.card - 2 → HasPath G u v (4 + 2 * m) by
          have hm : l = 4 + 2 * ((l - 4) / 2) := by omega
          rw [hm]; exact this ((l - 4) / 2) (by omega)
        intro m
        induction m with
        | zero => intro _; exact hbase.2
        | succ m ih =>
          intro hm
          have hprev := ih (by omega)
          have hstep : 4 + 2 * (m + 1) = (4 + 2 * m) + 2 := by omega
          rw [hstep]
          exact asym_dfly_step B hab hdegX hdegY (Or.inl ⟨hu, hv, by omega, by omega, by omega⟩) hprev
    have hXY : ∀ u ∈ B.X, ∀ v ∈ B.Y, ∀ l, 3 ≤ l → l ≤ 2 * B.X.card - 1 → l % 2 = 1 → HasPath G u v l := by
      intro u hu v hv l hl3 hlmax hpar
      have hbase := asym_dfly_base_cross B hdegX hdegY ha4 hb4 hu hv
      suffices ∀ m : ℕ, 3 + 2 * m ≤ 2 * B.X.card - 1 → HasPath G u v (3 + 2 * m) by
        have hm : l = 3 + 2 * ((l - 3) / 2) := by omega
        rw [hm]; exact this ((l - 3) / 2) (by omega)
      intro m
      induction m with
      | zero => intro _; exact hbase
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hstep : 3 + 2 * (m + 1) = (3 + 2 * m) + 2 := by omega
        rw [hstep]
        exact asym_dfly_step B hab hdegX hdegY (Or.inr (Or.inl ⟨hu, hv, by omega, by omega, by omega⟩)) hprev
    have hYY : ∀ u ∈ B.Y, ∀ v ∈ B.Y, u ≠ v → ∀ l, 2 ≤ l → l ≤ min (2 * B.X.card) (2 * B.Y.card - 2) → l % 2 = 0 → HasPath G u v l := by
      intro u hu v hv huv l hl2 hlmax hpar
      have hbase := asym_dfly_base_same Bswap hdegY hdegX hb4 ha4 hu hv huv
      by_cases hl2_eq : l = 2
      · exact hl2_eq ▸ hbase.1
      · suffices ∀ m : ℕ, 4 + 2 * m ≤ min (2 * B.X.card) (2 * B.Y.card - 2) → HasPath G u v (4 + 2 * m) by
          have hm : l = 4 + 2 * ((l - 4) / 2) := by omega
          rw [hm]; exact this ((l - 4) / 2) (by omega)
        intro m
        induction m with
        | zero => intro _; exact hbase.2
        | succ m ih =>
          intro hm
          have hprev := ih (by omega)
          have hstep : 4 + 2 * (m + 1) = (4 + 2 * m) + 2 := by omega
          rw [hstep]
          exact asym_dfly_step B hab hdegX hdegY (Or.inr (Or.inr ⟨hu, hv, by omega, by omega, by omega⟩)) hprev
    exact ⟨hXX, hXY, fun u hu v hv l hl3 hlmax hpar => hrev (hXY v hv u hu l hl3 hlmax hpar), hYY⟩

end GraphLib


namespace OddNoDFLYCore

open SimpleGraph Finset

/- ### Section 1: Simple Path Lists & Cycle Builder -/

private theorem cycleGraph_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (f : Fin L → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  have hcases : (a - b).val = 1 ∨ (b - a).val = 1 := SimpleGraph.cycleGraph_adj'.mp hab
  have hstep : ∀ x y : Fin L, (y - x).val = 1 → G.Adj (f x) (f y) := by
    intro x y hxy
    have hy : y = x + 1 := by
      have h1 : y - x = 1 := by
        apply Fin.ext; rw [hxy]; simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
      exact eq_add_of_sub_eq' h1
    rw [hy]; exact hadj x
  rcases hcases with h | h
  · exact (hstep b a h).symm
  · exact hstep a b h

private theorem cycleGraph_of_nodup_list {V : Type*} {G : SimpleGraph V}
    (vs : List V) (hlen : 3 ≤ vs.length) (hnodup : vs.Nodup)
    (hchain : vs.IsChain G.Adj)
    (hwrap : G.Adj vs[vs.length - 1] vs[0]) :
    cycleGraph vs.length ⊑ G := by
  have hne : NeZero vs.length := ⟨by omega⟩
  let g : Fin vs.length → V := fun i => vs[i.val]
  apply cycleGraph_of_fin_adj hlen g
  · intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hab)
  · intro i
    show G.Adj vs[i.val] vs[(i + 1).val]
    have hi := i.isLt
    by_cases hlt : i.val + 1 < vs.length
    · have hadd : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < vs.length)]
        exact Nat.mod_eq_of_lt hlt
      simp only [hadd]
      exact (List.isChain_iff_getElem.mp hchain) i.val hlt
    · have hadd : (i + 1).val = 0 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < vs.length)]
        rw [show i.val + 1 = vs.length by omega, Nat.mod_self]
      have heq : i.val = vs.length - 1 := by omega
      simp only [hadd, heq]; exact hwrap

/-- A simple path as a nonempty nodup list whose consecutive pairs are adjacent in `G`. -/
private structure SPath {V : Type*} (G : SimpleGraph V) where
  vs : List V
  ne_nil : vs ≠ []
  nodup : vs.Nodup
  chain : vs.IsChain G.Adj

private def SPath.fst {V : Type*} {G : SimpleGraph V} (P : SPath G) : V := P.vs.head P.ne_nil
private def SPath.lst {V : Type*} {G : SimpleGraph V} (P : SPath G) : V := P.vs.getLast P.ne_nil

private lemma isChain_reverse_symm {V : Type*} {G : SimpleGraph V} {l : List V}
    (hl : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hl ⊢
  intro i hi
  simp only [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have h1 := (hl (l.length - 1 - (i + 1)) (by omega)).symm
  convert h1 using 2; omega

private lemma isChain_take {V : Type*} {G : SimpleGraph V} {l : List V}
    (hl : l.IsChain G.Adj) (n : ℕ) : (l.take n).IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hl ⊢
  intro i hi
  simp only [List.length_take] at hi
  simp only [List.getElem_take]
  exact hl i (by omega)

private lemma isChain_drop {V : Type*} {G : SimpleGraph V} {l : List V}
    (hl : l.IsChain G.Adj) (n : ℕ) : (l.drop n).IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hl ⊢
  intro i hi
  simp only [List.length_drop] at hi
  simp only [List.getElem_drop]
  have h1 := hl (n + i) (by omega)
  convert h1 using 2; omega

private lemma isChain_append {V : Type*} {G : SimpleGraph V} (A B : List V)
    (hA : A.IsChain G.Adj) (hB : B.IsChain G.Adj)
    (hlink : ∀ (hneA : A ≠ []) (hneB : B ≠ []), G.Adj (A.getLast hneA) (B.head hneB)) :
    (A ++ B).IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hA hB ⊢
  intro i hi
  rw [List.length_append] at hi
  by_cases h1 : i + 1 < A.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hA i h1
  · by_cases h2 : i < A.length
    · rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
      have hneA : A ≠ [] := by intro h; simp [h] at h2
      have hneB : B ≠ [] := by intro h; simp [h] at hi; omega
      have hL1 : A[i] = A.getLast hneA := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hH2 : B[i + 1 - A.length] = B.head hneB := by
        rw [List.head_eq_getElem_zero]; congr 1; omega
      rw [hL1, hH2]; exact hlink hneA hneB
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have : i + 1 - A.length = (i - A.length) + 1 := by omega
      simp only [this]; exact hB (i - A.length) (by omega)

private def SPath.reverse {V : Type*} {G : SimpleGraph V} (P : SPath G) : SPath G :=
  ⟨P.vs.reverse, List.reverse_ne_nil_iff.mpr P.ne_nil,
   List.nodup_reverse.mpr P.nodup, isChain_reverse_symm P.chain⟩

private lemma SPath.reverse_fst {V : Type*} {G : SimpleGraph V} (P : SPath G) :
    P.reverse.fst = P.lst := by
  simp [SPath.reverse, SPath.fst, SPath.lst, List.head_reverse]

private lemma SPath.reverse_lst {V : Type*} {G : SimpleGraph V} (P : SPath G) :
    P.reverse.lst = P.fst := by
  simp [SPath.reverse, SPath.fst, SPath.lst, List.getLast_reverse]

/-- Convert a `G.Walk u v` to a simple path `SPath G` from `u` to `v` using vertices of `w.support`. -/
private lemma spath_of_walk {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) :
    ∃ P : SPath G, P.fst = u ∧ P.lst = v ∧ ∀ x ∈ P.vs, x ∈ w.support := by
  let p := w.toPath
  have hne : p.val.support ≠ [] := SimpleGraph.Walk.support_ne_nil _
  refine ⟨⟨p.val.support, hne, p.property.support_nodup, p.val.isChain_adj_support⟩, ?_, ?_, ?_⟩
  · simp [SPath.fst, SimpleGraph.Walk.head_support]
  · simp [SPath.lst, SimpleGraph.Walk.getLast_support]
  · intro x hx; exact SimpleGraph.Walk.support_toPath_subset_support w hx

/-- Convert a walk in `G.induce U` to a simple path in `G` staying inside `U`. -/
private lemma spath_of_reachable_induce {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Set V} {u v : V} (hu : u ∈ U) (hv : v ∈ U)
    (hreach : (G.induce U).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ∃ P : SPath G, P.fst = u ∧ P.lst = v ∧ ∀ x ∈ P.vs, x ∈ U := by
  obtain ⟨w⟩ := hreach
  obtain ⟨P, hfst, hlst, hsub⟩ := spath_of_walk w
  let vs := P.vs.map Subtype.val
  have hne : vs ≠ [] := by intro h; have hl := congrArg List.length h; simp [vs] at hl; exact P.ne_nil hl
  have hnodup : vs.Nodup := P.nodup.map Subtype.val_injective
  have hch : vs.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [vs, List.length_map] at hi
    simp only [vs, List.getElem_map]
    exact (List.isChain_iff_getElem.mp P.chain) i hi
  refine ⟨⟨vs, hne, hnodup, hch⟩, ?_, ?_, ?_⟩
  · rw [SPath.fst, List.head_eq_getElem_zero]
    simp only [vs, List.getElem_map]
    rw [← List.head_eq_getElem_zero P.ne_nil, ← SPath.fst, hfst]
  · rw [SPath.lst, List.getLast_eq_getElem]
    simp only [vs, List.length_map, List.getElem_map]
    rw [← List.getLast_eq_getElem P.ne_nil, ← SPath.lst, hlst]
  · intro x hx
    simp only [vs, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx; exact y.2

/-- Trim a simple path `P` to its FIRST vertex in `T`: `Q.fst = P.fst`, `Q.lst ∈ T`,
and all earlier vertices of `Q` are `∉ T`. -/
private lemma spath_trim_first {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : SPath G) (T : Finset V) (hhit : ∃ x ∈ P.vs, x ∈ T) :
    ∃ Q : SPath G, Q.fst = P.fst ∧ Q.lst ∈ T ∧
      (∀ x ∈ Q.vs, x ∈ P.vs) ∧
      (∀ x ∈ Q.vs.dropLast, x ∉ T) := by
  classical
  have hex : ∃ i : ℕ, ∃ hi : i < P.vs.length, P.vs[i] ∈ T := by
    obtain ⟨x, hxP, hxT⟩ := hhit
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxP
    exact ⟨i, hi, hxT⟩
  let i := Nat.find hex
  have hspec : ∃ hi : i < P.vs.length, P.vs[i] ∈ T := Nat.find_spec hex
  obtain ⟨hi, hiT⟩ := hspec
  let vs := P.vs.take (i + 1)
  have hlen : vs.length = i + 1 := by simp [vs, List.length_take]; omega
  have hne : vs ≠ [] := by intro h; have := congrArg List.length h; simp [hlen] at this
  have hnodup : vs.Nodup := P.nodup.sublist (List.take_sublist _ _)
  have hch : vs.IsChain G.Adj := isChain_take P.chain (i + 1)
  refine ⟨⟨vs, hne, hnodup, hch⟩, ?_, ?_, ?_, ?_⟩
  · simp only [SPath.fst, List.head_eq_getElem_zero, vs, List.getElem_take]
  · simp only [SPath.lst, List.getLast_eq_getElem, hlen, vs, List.getElem_take]
    simpa [show i + 1 - 1 = i by omega] using hiT
  · intro x hx; exact List.mem_of_mem_take hx
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_dropLast, hlen] at hj
    have hget : vs.dropLast[j] = P.vs[j] := by
      simp [vs, List.getElem_dropLast, List.getElem_take]
    rw [hget]
    intro hjT
    exact Nat.find_min hex (by omega : j < i) ⟨by omega, hjT⟩

/-- Trim a simple path `P` from its LAST vertex in `S`: `Q.fst ∈ S`, `Q.lst = P.lst`,
and all later vertices of `Q` are `∉ S`. -/
private lemma spath_trim_last {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : SPath G) (S : Finset V) (hhit : ∃ x ∈ P.vs, x ∈ S) :
    ∃ Q : SPath G, Q.fst ∈ S ∧ Q.lst = P.lst ∧
      (∀ x ∈ Q.vs, x ∈ P.vs) ∧
      (∀ x ∈ Q.vs.tail, x ∉ S) := by
  have hhit' : ∃ x ∈ P.reverse.vs, x ∈ S := by
    obtain ⟨x, hxP, hxS⟩ := hhit
    exact ⟨x, List.mem_reverse.mpr hxP, hxS⟩
  obtain ⟨R, hRfst, hRlst, hRsub, hRdrop⟩ := spath_trim_first P.reverse S hhit'
  refine ⟨R.reverse, ?_, ?_, ?_, ?_⟩
  · rw [R.reverse_fst]; exact hRlst
  · rw [R.reverse_lst, hRfst, P.reverse_fst]
  · intro x hx
    have := hRsub x (List.mem_reverse.mp hx)
    exact List.mem_reverse.mp this
  · intro x hx
    have htail : R.reverse.vs.tail = R.vs.dropLast.reverse := by
      simp [SPath.reverse, List.tail_reverse]
    rw [htail, List.mem_reverse] at hx
    exact hRdrop x hx

/-- Concatenate two simple paths `P, Q` meeting ONLY at `P.lst = Q.fst`. -/
private lemma spath_concat {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P Q : SPath G) (hmeet : P.lst = Q.fst)
    (hdisj : ∀ x ∈ P.vs, x ∈ Q.vs → x = P.lst) :
    ∃ R : SPath G, R.fst = P.fst ∧ R.lst = Q.lst ∧
      R.vs.length = P.vs.length + Q.vs.length - 1 ∧
      (∀ x, x ∈ R.vs ↔ x ∈ P.vs ∨ x ∈ Q.vs) := by
  let vs := P.vs ++ Q.vs.tail
  have hne : vs ≠ [] := List.append_ne_nil_of_left_ne_nil P.ne_nil _
  have hnodup : vs.Nodup := by
    rw [List.nodup_append]
    refine ⟨P.nodup, Q.nodup.sublist (List.tail_sublist _), ?_⟩
    intro a ha b hb hab; subst hab
    have haQ : a ∈ Q.vs := List.mem_of_mem_tail hb
    have ha_eq : a = P.lst := hdisj a ha haQ
    rw [ha_eq, hmeet] at hb
    cases hQ : Q.vs with
    | nil => exact absurd hQ Q.ne_nil
    | cons q0 qt =>
      have hnd := Q.nodup; rw [hQ, List.nodup_cons] at hnd
      simp [SPath.fst, hQ] at hb
      exact hnd.1 hb
  have hch : vs.IsChain G.Adj := by
    apply isChain_append P.vs Q.vs.tail P.chain (by
      cases hQ : Q.vs with
      | nil => exact absurd hQ Q.ne_nil
      | cons q0 qt =>
        have hc := Q.chain; rw [hQ] at hc
        cases hc with
        | singleton => simp
        | cons_cons _ hrest => simpa using hrest)
    intro hneP hneQt
    revert hneQt
    cases hQ : Q.vs with
    | nil => exact absurd hQ Q.ne_nil
    | cons q0 qt =>
      intro hneQt
      cases qt with
      | nil => simp at hneQt
      | cons q1 qt' =>
        have hc := Q.chain; rw [hQ] at hc
        cases hc with
        | cons_cons hadj _ =>
          have hP : P.vs.getLast hneP = q0 := by simpa [SPath.lst, SPath.fst, hQ] using hmeet
          rw [hP]; simpa [hQ] using hadj
  refine ⟨⟨vs, hne, hnodup, hch⟩, ?_, ?_, ?_, ?_⟩
  · simp [SPath.fst, vs, List.head_append_of_ne_nil P.ne_nil]
  · cases hQ : Q.vs with
    | nil => exact absurd hQ Q.ne_nil
    | cons q0 qt =>
      cases qt with
      | nil =>
        simp [SPath.lst, vs, hQ] at hmeet ⊢
        simpa [SPath.fst, hQ] using hmeet
      | cons q1 qt' =>
        have hneQt : Q.vs.tail ≠ [] := by simp [hQ]
        simp [SPath.lst, vs, hQ]
  · simp [vs, List.length_append, List.length_tail]
    have : 1 ≤ Q.vs.length := List.length_pos_iff_ne_nil.mpr Q.ne_nil
    omega
  · intro x
    simp only [vs, List.mem_append]
    constructor
    · rintro (h | h); exact Or.inl h; exact Or.inr (List.mem_of_mem_tail h)
    · rintro (h | h)
      · exact Or.inl h
      · cases hQ : Q.vs with
        | nil => exact absurd hQ Q.ne_nil
        | cons q0 qt =>
          rw [hQ, List.mem_cons] at h
          rcases h with hq0 | hmem
          · left; rw [hq0, ← show P.lst = q0 by simpa [SPath.fst, hQ] using hmeet]
            exact List.getLast_mem P.ne_nil
          · right; simpa [hQ] using hmem

/-- Split a simple path `P` at an element `z ∈ P.vs` into prefix `P1` (`fst -> z`) and suffix `P2` (`z -> lst`). -/
private lemma spath_split_at {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : SPath G) {z : V} (hz : z ∈ P.vs) :
    ∃ (P1 P2 : SPath G), P1.fst = P.fst ∧ P1.lst = z ∧ P2.fst = z ∧ P2.lst = P.lst ∧
      (∀ x ∈ P1.vs, x ∈ P.vs) ∧ (∀ x ∈ P2.vs, x ∈ P.vs) ∧
      (∀ x ∈ P1.vs, x ∈ P2.vs → x = z) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  let l1 := P.vs.take (i + 1)
  let l2 := P.vs.drop i
  have hl1_len : l1.length = i + 1 := by simp [l1, List.length_take]; omega
  have hl2_len : l2.length = P.vs.length - i := by simp [l2, List.length_drop]
  have hne1 : l1 ≠ [] := by intro h; have := congrArg List.length h; simp [hl1_len] at this
  have hne2 : l2 ≠ [] := by intro h; have := congrArg List.length h; simp [hl2_len] at this; omega
  refine ⟨⟨l1, hne1, P.nodup.sublist (List.take_sublist _ _), isChain_take P.chain _⟩,
          ⟨l2, hne2, P.nodup.sublist (List.drop_sublist _ _), isChain_drop P.chain _⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [SPath.fst, List.head_eq_getElem_zero, l1]
  · simp [SPath.lst, List.getLast_eq_getElem, hl1_len, l1]
  · simp [SPath.fst, List.head_eq_getElem_zero, l2]
  · simp [SPath.lst, List.getLast_eq_getElem, hl2_len, l2]; congr 1; omega
  · intro x hx; exact List.mem_of_mem_take hx
  · intro x hx; exact List.mem_of_mem_drop hx
  · intro x hx1 hx2
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx1
    obtain ⟨b, hb, heq⟩ := List.getElem_of_mem hx2
    simp only [hl1_len] at ha; simp only [hl2_len] at hb
    have h1 : l1[a] = P.vs[a] := by simp [l1]
    have h2 : l2[b] = P.vs[i + b] := by simp [l2]
    rw [h1, h2] at heq
    have hidx : i + b = a := (List.Nodup.getElem_inj_iff P.nodup).mp heq
    have ha_eq : a = i := by omega
    rw [h1]; simp only [ha_eq]

/- ### Section 2: 2-Vertex-Disjoint Paths (Menger `k = 2` for 2-Connected Graphs) -/

/-- A simple path from `X` to `Y` internally disjoint from `X ∪ Y`. -/
private def IsXYPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (X Y : Finset V) (P : SPath G) : Prop :=
  P.fst ∈ X ∧ P.lst ∈ Y ∧
  (∀ x ∈ P.vs.tail, x ∉ X) ∧ (∀ x ∈ P.vs.dropLast, x ∉ Y)

/-- Trim any simple path hitting `X` and `Y` (with `X, Y` disjoint, `P.fst ∈ X`, `P.lst ∈ Y`)
to an `IsXYPath X Y` inside `P.vs`. -/
private lemma to_isXYPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {X Y : Finset V} (_hdisj : Disjoint X Y)
    (P : SPath G) (hX : P.fst ∈ X) (hY : P.lst ∈ Y) :
    ∃ Q : SPath G, IsXYPath X Y Q ∧ ∀ x ∈ Q.vs, x ∈ P.vs := by
  obtain ⟨P1, h1f, h1l, h1sub, h1drop⟩ := spath_trim_first P Y ⟨P.lst, List.getLast_mem P.ne_nil, hY⟩
  obtain ⟨P2, h2f, h2l, h2sub, h2tail⟩ := spath_trim_last P1 X ⟨P1.fst, List.head_mem P1.ne_nil, h1f ▸ hX⟩
  refine ⟨P2, ⟨h2f, h2l ▸ h1l, h2tail, ?_⟩, fun x hx => h1sub x (h2sub x hx)⟩
  intro x hx hxY
  have hxP1 : x ∈ P1.vs := h2sub x (List.mem_of_mem_dropLast hx)
  -- Since x ∈ P2.vs.dropLast, x ≠ P2.lst = P1.lst!
  have hx_ne : x ≠ P1.lst := by
    intro heq
    rw [← h2l] at heq
    have hnd := P2.nodup
    obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hx
    simp only [List.length_dropLast] at hj
    have hget : P2.vs[j] = P2.vs[P2.vs.length - 1] := by
      have h1 : P2.vs.dropLast[j] = P2.vs[j] := List.getElem_dropLast _
      rw [← h1, hxj, heq, SPath.lst, List.getLast_eq_getElem]
    have := (List.Nodup.getElem_inj_iff hnd).mp hget
    omega
  -- So x ∈ P1.vs.dropLast, contradicting h1drop!
  have hx_drop1 : x ∈ P1.vs.dropLast := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxP1
    have hj_lt : j < P1.vs.length - 1 := by
      by_contra hge
      have hjeq : j = P1.vs.length - 1 := by omega
      apply hx_ne; simp only [SPath.lst, List.getLast_eq_getElem, hjeq]
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp; omega, by simp [List.getElem_dropLast]⟩
  exact h1drop x hx_drop1 hxY



/-- Menger `k = 2` for 2-connected graphs (`|V| >= 3`): any two disjoint sets `X, Y` of size `>= 2`
are joined by two vertex-disjoint `IsXYPath X Y` paths! -/
private lemma two_disjoint_paths_of_twoConn {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V)
    (h2conn : ∀ v : V, (G.induce {u | u ≠ v}).Connected) :
    ∀ (k : ℕ) (X Y : Finset V), (Finset.univ \ Y).card ≤ k →
      Disjoint X Y → 2 ≤ X.card → 2 ≤ Y.card →
      ∃ P1 P2 : SPath G, IsXYPath X Y P1 ∧ IsXYPath X Y P2 ∧
        ∀ w, w ∈ P1.vs → w ∉ P2.vs := by
  -- Helper: G is connected (for any u, v, pick w ∉ {u, v} since |V| >= 3 and use h2conn w)
  have hconn : ∀ u v : V, G.Reachable u v := by
    intro u v
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl u
    · have hex : ∃ w : V, w ≠ u ∧ w ≠ v := by
        have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
          have := Finset.card_le_two (a := u) (b := v)
          rw [Finset.card_univ]; omega
        obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        exact ⟨w, hw.1, hw.2⟩
      obtain ⟨w, hwu, hwv⟩ := hex
      obtain ⟨p⟩ := (h2conn w).preconnected ⟨u, hwu.symm⟩ ⟨v, hwv.symm⟩
      exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩
  intro k
  induction k with
  | zero =>
    intro X Y hk hdisj hX2 hY2
    -- |univ \ Y| = 0 means Y = univ, contradicting Disjoint X Y and 2 <= X.card!
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    have hx_notY : x ∉ Y := Finset.disjoint_left.mp hdisj hx
    have hx_diff : x ∈ Finset.univ \ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_notY⟩
    have hpos : 0 < (Finset.univ \ Y).card := Finset.card_pos.mpr ⟨x, hx_diff⟩
    omega
  | succ k ih =>
    intro X Y hk hdisj hX2 hY2
    by_cases hadj_xy : ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y
    · -- Base case: an edge x ~ y joins X to Y!
      obtain ⟨x, hxX, y, hyY, hxy⟩ := hadj_xy
      have hxy_ne : x ≠ y := fun h => G.loopless.irrefl y (h ▸ hxy)
      let Pxy : SPath G := ⟨[x, y], by simp, by simp [hxy_ne], by simp [hxy]⟩
      have hPxy_XY : IsXYPath X Y Pxy := by
        refine ⟨by simp [Pxy, SPath.fst, hxX], by simp [Pxy, SPath.lst, hyY], ?_, ?_⟩
        · intro w hw; simp [Pxy] at hw; subst hw; exact Finset.disjoint_right.mp hdisj hyY
        · intro w hw; simp [Pxy] at hw; subst hw; exact Finset.disjoint_left.mp hdisj hxX
      -- Pick x' ∈ X \ {x} and y' ∈ Y \ {y}, connect in G \ {y}
      obtain ⟨x', hx'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxX]; omega : 0 < (X.erase x).card)
      obtain ⟨y', hy'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hyY]; omega : 0 < (Y.erase y).card)
      have hx'ne : x' ≠ x := (Finset.mem_erase.mp hx').1
      have hx'X : x' ∈ X := (Finset.mem_erase.mp hx').2
      have hy'ne : y' ≠ y := (Finset.mem_erase.mp hy').1
      have hy'Y : y' ∈ Y := (Finset.mem_erase.mp hy').2
      have hx'_ney : x' ≠ y := fun h => Finset.disjoint_left.mp hdisj hx'X (h ▸ hyY)
      obtain ⟨R0, hR0f, hR0l, hR0_noy⟩ := spath_of_reachable_induce hx'_ney hy'ne
        ((h2conn y).preconnected ⟨x', hx'_ney⟩ ⟨y', hy'ne⟩)
      obtain ⟨R, hR_XY, hR_sub⟩ := to_isXYPath hdisj R0 (hR0f ▸ hx'X) (hR0l ▸ hy'Y)
      have hR_noy : y ∉ R.vs := fun hyR => (hR0_noy y (hR_sub y hyR)) rfl
      by_cases hxR : x ∈ R.vs
      · -- Since R is IsXYPath X Y and x ∈ X, x MUST be R.fst!
        have hRfst_x : R.fst = x := by
          cases hRv : R.vs with
          | nil => exact absurd hRv R.ne_nil
          | cons r0 rt =>
            rw [hRv, List.mem_cons] at hxR
            rcases hxR with rfl | htail
            · simp [SPath.fst, hRv]
            · exact absurd hxX (hR_XY.2.2.1 x (by simpa [hRv] using htail))
        -- In G \ {x}, connect x' to y, trim to first hit w in (R.vs.toFinset \ {x}) ∪ {y}!
        have hynex : y ≠ x := hxy_ne.symm
        obtain ⟨Q0, hQ0f, hQ0l, hQ0_nox⟩ := spath_of_reachable_induce hx'ne hynex
          ((h2conn x).preconnected ⟨x', hx'ne⟩ ⟨y, hynex⟩)
        let Target : Finset V := (R.vs.toFinset.erase x) ∪ {y}
        have hyT : y ∈ Target := Finset.mem_union_right _ (Finset.mem_singleton_self y)
        obtain ⟨Q1, hQ1f, hQ1l, hQ1sub, hQ1drop⟩ :=
          spath_trim_first Q0 Target ⟨y, hQ0l ▸ List.getLast_mem Q0.ne_nil, hyT⟩
        obtain ⟨Q, hQf, hQl, hQsub, hQtail⟩ :=
          spath_trim_last Q1 X ⟨Q1.fst, List.head_mem Q1.ne_nil, hQ1f ▸ hQ0f ▸ hx'X⟩
        have hQ_nox : x ∉ Q.vs := fun hxQ => (hQ0_nox x (hQ1sub x (hQsub x hxQ))) rfl
        have hQ_dropT : ∀ w ∈ Q.vs.dropLast, w ∉ Target := by
          intro w hw hwT
          have hwQ1 : w ∈ Q1.vs := hQsub w (List.mem_of_mem_dropLast hw)
          have hw_ne : w ≠ Q1.lst := by
            intro heq; rw [← hQl] at heq
            obtain ⟨j, hj, hwj⟩ := List.getElem_of_mem hw
            simp only [List.length_dropLast] at hj
            have hj' : j < Q.vs.dropLast.length := by simp; omega
            have h1 : Q.vs[j] = Q.vs[Q.vs.length - 1] := by
              rw [← List.getElem_dropLast hj', hwj, heq, SPath.lst, List.getLast_eq_getElem]
            have := (List.Nodup.getElem_inj_iff Q.nodup).mp h1; omega
          have hw_d1 : w ∈ Q1.vs.dropLast := by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwQ1
            have : j < Q1.vs.length - 1 := by
              by_contra hge; apply hw_ne; simp [SPath.lst, List.getLast_eq_getElem, show j = Q1.vs.length - 1 by omega]
            rw [List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp [List.getElem_dropLast]⟩
          exact hQ1drop w hw_d1 hwT
        have hQlst_T : Q.lst ∈ Target := hQl ▸ hQ1l
        simp only [Target, Finset.mem_union, Finset.mem_erase, List.mem_toFinset, Finset.mem_singleton] at hQlst_T
        rcases hQlst_T with ⟨hw_nex, hwR⟩ | hwy
        · -- Q ends at w ∈ R.vs \ {x}! Concatenate Q with R_suffix from w to R.lst, avoiding both x and y!
          obtain ⟨R1, R2, hR1f, hR1l, hR2f, hR2l, hR1sub, hR2sub, hR12⟩ := spath_split_at R hwR
          have hdisj_QR2 : ∀ a ∈ Q.vs, a ∈ R2.vs → a = Q.lst := by
            intro a haQ haR2
            by_contra hne
            have ha_drop : a ∈ Q.vs.dropLast := by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem haQ
              have : j < Q.vs.length - 1 := by
                by_contra hge; apply hne; simp [SPath.lst, List.getLast_eq_getElem, show j = Q.vs.length - 1 by omega]
              rw [List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp [List.getElem_dropLast]⟩
            have ha_nex : a ≠ x := fun h => hQ_nox (h ▸ haQ)
            exact hQ_dropT a ha_drop (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ha_nex, List.mem_toFinset.mpr (hR2sub a haR2)⟩))
          obtain ⟨QR, hQRf, hQRl, _, hQRmem⟩ := spath_concat Q R2 hR2f.symm hdisj_QR2
          obtain ⟨P2, hP2_XY, hP2sub⟩ := to_isXYPath hdisj QR (hQRf ▸ hQf) (hQRl ▸ hR2l ▸ hR_XY.2.1)
          refine ⟨Pxy, P2, hPxy_XY, hP2_XY, ?_⟩
          intro w hwP1 hwP2
          have hwQR := (hQRmem w).mp (hP2sub w hwP2)
          simp only [Pxy, List.mem_cons, List.not_mem_nil, or_false] at hwP1
          rcases hwP1 with hwx | hwy
          · rw [hwx] at hwQR
            rcases hwQR with hxQ | hxR2
            · exact hQ_nox hxQ
            · have hxR1 : x ∈ R1.vs := by rw [← hRfst_x, ← hR1f]; exact List.head_mem R1.ne_nil
              exact hw_nex (hR12 x hxR1 hxR2).symm
          · rw [hwy] at hwQR
            rcases hwQR with hyQ | hyR2
            · by_cases hyeq : y = Q.lst
              · exact hR_noy (hyeq ▸ hwR)
              · have hy_drop : y ∈ Q.vs.dropLast := by
                  obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hyQ
                  have : j < Q.vs.length - 1 := by
                    by_contra hge; apply hyeq; rw [← hj_eq, SPath.lst, List.getLast_eq_getElem]
                    congr 1; omega
                  rw [List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp [List.getElem_dropLast, hj_eq]⟩
                exact hQ_dropT y hy_drop hyT
            · exact hR_noy (hR2sub y hyR2)
        · -- Q ends at y and is completely disjoint from R!
          obtain ⟨P2, hP2_XY, hP2sub⟩ := to_isXYPath hdisj Q hQf (hwy ▸ hyY)
          refine ⟨R, P2, hR_XY, hP2_XY, ?_⟩
          intro w hwR hwP2
          have hwQ := hP2sub w hwP2
          have hw_nex : w ≠ x := fun h => hQ_nox (h ▸ hwQ)
          have hw_ney : w ≠ y := fun h => hR_noy (h ▸ hwR)
          have hw_drop : w ∈ Q.vs.dropLast := by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwQ
            have : j < Q.vs.length - 1 := by
              by_contra hge; apply hw_ney; rw [← hwy]; simp [SPath.lst, List.getLast_eq_getElem, show j = Q.vs.length - 1 by omega]
            rw [List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp [List.getElem_dropLast]⟩
          exact hQ_dropT w hw_drop (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hw_nex, List.mem_toFinset.mpr hwR⟩))
      · -- x ∉ R.vs and y ∉ R.vs -> Pxy and R are vertex-disjoint!
        refine ⟨Pxy, R, hPxy_XY, hR_XY, ?_⟩
        intro w hw1 hw2
        simp only [Pxy, List.mem_cons, List.not_mem_nil, or_false] at hw1
        rcases hw1 with rfl | rfl
        · exact hxR hw2
        · exact hR_noy hw2
    · -- Inductive step: no edge joins X to Y!
      push Not at hadj_xy
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
      obtain ⟨w0⟩ := hconn x0 y0
      obtain ⟨P0, hP0f, hP0l, _⟩ := spath_of_walk w0
      obtain ⟨P, hP_XY, _⟩ := to_isXYPath hdisj P0 (hP0f ▸ hx0) (hP0l ▸ hy0)
      have hPlen : 3 ≤ P.vs.length := by
        by_contra hlt
        have hge2 : 2 ≤ P.vs.length := by
          cases hPv : P.vs with
          | nil => exact absurd hPv P.ne_nil
          | cons a t =>
            cases t with
            | nil =>
              have haX : a ∈ X := by simpa [SPath.fst, hPv] using hP_XY.1
              have haY : a ∈ Y := by simpa [SPath.lst, hPv] using hP_XY.2.1
              exact absurd haY (Finset.disjoint_left.mp hdisj haX)
            | cons b t' => simp
        have heq2 : P.vs.length = 2 := by omega
        have hch := List.isChain_iff_getElem.mp P.chain 0 (by omega)
        have h0 : P.vs[0] ∈ X := by simpa [SPath.fst, List.head_eq_getElem_zero] using hP_XY.1
        have h1 : P.vs[1] ∈ Y := by simpa [SPath.lst, List.getLast_eq_getElem, heq2] using hP_XY.2.1
        exact hadj_xy P.vs[0] h0 P.vs[1] h1 hch
      let p := P.vs[P.vs.length - 2]
      let y1 := P.lst
      have hy1Y : y1 ∈ Y := hP_XY.2.1
      have hpy1 : G.Adj p y1 := by
        have h1 := List.isChain_iff_getElem.mp P.chain (P.vs.length - 2) (by omega)
        have hidx : P.vs.length - 2 + 1 = P.vs.length - 1 := by omega
        simpa [p, y1, SPath.lst, List.getLast_eq_getElem, hidx] using h1
      have hp_notX : p ∉ X := by
        have hp_tail : p ∈ P.vs.tail := by
          rw [List.mem_iff_getElem]
          refine ⟨P.vs.length - 3, by simp; omega, ?_⟩
          simp [List.getElem_tail, p]; congr 1; omega
        exact hP_XY.2.2.1 p hp_tail
      have hp_notY : p ∉ Y := by
        have hp_drop : p ∈ P.vs.dropLast := by
          rw [List.mem_iff_getElem]
          refine ⟨P.vs.length - 2, by simp; omega, by simp [List.getElem_dropLast, p]⟩
        exact hP_XY.2.2.2 p hp_drop
      -- Apply IH to Y' = insert p Y!
      let Y' := insert p Y
      have hdisj' : Disjoint X Y' := Finset.disjoint_insert_right.mpr ⟨hp_notX, hdisj⟩
      have hY'2 : 2 ≤ Y'.card := by rw [Finset.card_insert_of_notMem hp_notY]; omega
      have hk' : (Finset.univ \ Y').card ≤ k := by
        have hsub : Finset.univ \ Y' = (Finset.univ \ Y).erase p := by
          ext v; simp [Y', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        rw [hsub, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp_notY⟩)]
        omega
      obtain ⟨Q1, Q2, hQ1_XY', hQ2_XY', hQdisj⟩ := ih X Y' hk' hdisj' hX2 hY'2
      -- Helper: if Q has IsXYPath X Y' and Q.lst ≠ p, then Q has IsXYPath X Y!
      have htoXY : ∀ Q : SPath G, IsXYPath X Y' Q → Q.lst ≠ p → IsXYPath X Y Q := by
        intro Q hQ hnep
        refine ⟨hQ.1, ?_, hQ.2.2.1, fun w hw hwY => hQ.2.2.2 w hw (Finset.mem_insert_of_mem hwY)⟩
        rcases Finset.mem_insert.mp hQ.2.1 with hp | hY
        · exact absurd hp hnep
        · exact hY
      -- Helper: extend a path Q ending at p by edge p ~ y1
      have hextend : ∀ Q : SPath G, IsXYPath X Y' Q → Q.lst = p →
          ∃ Q' : SPath G, Q'.fst = Q.fst ∧ Q'.lst = y1 ∧ IsXYPath X Y Q' ∧
            ∀ w, w ∈ Q'.vs ↔ w ∈ Q.vs ∨ w = y1 := by
        intro Q hQ hQp
        have hy1_notQ : y1 ∉ Q.vs := by
          intro hy1Q
          have hy1_nep : y1 ≠ p := fun h => hp_notY (h ▸ hy1Y)
          have hy1_drop : y1 ∈ Q.vs.dropLast := by
            obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hy1Q
            have : j < Q.vs.length - 1 := by
              by_contra hge; apply hy1_nep; rw [← hQp, ← hj_eq, SPath.lst, List.getLast_eq_getElem]
              congr 1; omega
            rw [List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp [List.getElem_dropLast, hj_eq]⟩
          exact hQ.2.2.2 y1 hy1_drop (Finset.mem_insert_of_mem hy1Y)
        have hp_ney1 : p ≠ y1 := fun h => hp_notY (h ▸ hy1Y)
        let Ppy : SPath G := ⟨[p, y1], by simp, by simp [hp_ney1], by simp [hpy1]⟩
        obtain ⟨Q', hQ'f, hQ'l, _, hQ'mem⟩ := spath_concat Q Ppy (by simpa [Ppy, SPath.fst] using hQp) (by
          intro a haQ haP
          simp only [Ppy, List.mem_cons, List.not_mem_nil, or_false] at haP
          rcases haP with rfl | rfl
          · exact hQp.symm
          · exact absurd haQ hy1_notQ)
        have hQ'_mem : ∀ w, w ∈ Q'.vs ↔ w ∈ Q.vs ∨ w = y1 := by
          intro w; rw [hQ'mem w]; simp only [Ppy, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (h | rfl | rfl); exact Or.inl h; exact Or.inl (hQp ▸ List.getLast_mem Q.ne_nil); exact Or.inr rfl
          · rintro (h | rfl); exact Or.inl h; exact Or.inr (Or.inr rfl)
        have hQ'XY : IsXYPath X Y Q' := by
          refine ⟨hQ'f ▸ hQ.1, by rw [hQ'l]; simpa [Ppy, SPath.lst] using hy1Y, ?_, ?_⟩
          · intro w hw hwX
            have hw' := (hQ'_mem w).mp (List.mem_of_mem_tail hw)
            rcases hw' with hwQ | rfl
            · cases hQv : Q.vs with
              | nil => exact absurd hQv Q.ne_nil
              | cons q0 qt =>
                rw [hQv, List.mem_cons] at hwQ
                rcases hwQ with hq0 | hqt
                · have hnd := Q'.nodup
                  cases hQ'v : Q'.vs with
                  | nil => exact absurd hQ'v Q'.ne_nil
                  | cons a t =>
                    rw [hQ'v, List.nodup_cons] at hnd
                    have ha : a = q0 := by simpa [SPath.fst, hQ'v, hQv] using hQ'f
                    rw [ha] at hnd; rw [hq0] at hw; simp [hQ'v] at hw; exact hnd.1 hw
                · exact hQ.2.2.1 w (by simpa [hQv] using hqt) hwX
            · exact Finset.disjoint_left.mp hdisj hwX hy1Y
          · intro w hw hwY
            have hw_ney1 : w ≠ y1 := by
              intro rfl
              have hnd := Q'.nodup
              obtain ⟨j, hj, hwj⟩ := List.getElem_of_mem hw
              simp only [List.length_dropLast] at hj
              have hj' : j < Q'.vs.dropLast.length := by simp; omega
              have h1 : Q'.vs[j] = Q'.vs[Q'.vs.length - 1] := by
                rw [← List.getElem_dropLast hj', hwj, ← show Q'.lst = y1 by simpa [Ppy, SPath.lst] using hQ'l,
                    SPath.lst, List.getLast_eq_getElem]
              have := (List.Nodup.getElem_inj_iff hnd).mp h1; omega
            have hwQ : w ∈ Q.vs := by
              rcases (hQ'_mem w).mp (List.mem_of_mem_dropLast hw) with h | h
              · exact h
              · exact absurd h hw_ney1
            have hw_nep : w ≠ p := fun h => hp_notY (h ▸ hwY)
            have hw_dropQ : w ∈ Q.vs.dropLast := by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwQ
              have : j < Q.vs.length - 1 := by
                by_contra hge; apply hw_nep; rw [← hQp]; simp [SPath.lst, List.getLast_eq_getElem, show j = Q.vs.length - 1 by omega]
              rw [List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp [List.getElem_dropLast]⟩
            exact hQ.2.2.2 w hw_dropQ (Finset.mem_insert_of_mem hwY)
        exact ⟨Q', hQ'f, by simpa [Ppy, SPath.lst] using hQ'l, hQ'XY, hQ'_mem⟩
      -- Helper to resolve the symmetric case where Q_a ends at p and Q_b ends in Y!
      have hresolve : ∀ (Qa Qb : SPath G), IsXYPath X Y' Qa → IsXYPath X Y' Qb →
          (∀ w, w ∈ Qa.vs → w ∉ Qb.vs) → Qa.lst = p →
          ∃ P1 P2 : SPath G, IsXYPath X Y P1 ∧ IsXYPath X Y P2 ∧ ∀ w, w ∈ P1.vs → w ∉ P2.vs := by
        intro Qa Qb hQa hQb hQab hQap
        have hQbp : Qb.lst ≠ p := fun h => hQab p (hQap ▸ List.getLast_mem Qa.ne_nil) (h ▸ List.getLast_mem Qb.ne_nil)
        have hQb_XY := htoXY Qb hQb hQbp
        obtain ⟨Qa', _, hQa'l, hQa'_XY, hQa'_mem⟩ := hextend Qa hQa hQap
        by_cases hQby1 : Qb.lst = y1
        · -- Both Qa' and Qb end at y1! Delete y1 via h2conn y1 and connect V(Qa) ∪ V(Qb \ {y1}) to Y \ {y1}!
          obtain ⟨y2, hy2'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy1Y]; omega : 0 < (Y.erase y1).card)
          have hy2_ne : y2 ≠ y1 := (Finset.mem_erase.mp hy2').1
          have hy2Y : y2 ∈ Y := (Finset.mem_erase.mp hy2').2
          have hp_ney1 : p ≠ y1 := fun h => hp_notY (h ▸ hy1Y)
          obtain ⟨R0, hR0f, hR0l, hR0_noy1⟩ := spath_of_reachable_induce hp_ney1 hy2_ne
            ((h2conn y1).preconnected ⟨p, hp_ney1⟩ ⟨y2, hy2_ne⟩)
          let Src : Finset V := Qa.vs.toFinset ∪ Qb.vs.toFinset.erase y1
          have hpSrc : p ∈ Src := Finset.mem_union_left _ (List.mem_toFinset.mpr (hQap ▸ List.getLast_mem Qa.ne_nil))
          obtain ⟨R1, hR1f, hR1l, hR1sub, hR1tail⟩ :=
            spath_trim_last R0 Src ⟨p, hR0f ▸ List.head_mem R0.ne_nil, hpSrc⟩
          obtain ⟨R, hRf, hRl, hRsub, hRdrop⟩ :=
            spath_trim_first R1 (Y.erase y1) ⟨y2, by rw [← hR0l, ← hR1l]; exact List.getLast_mem R1.ne_nil, hy2'⟩
          have hR_noy1 : y1 ∉ R.vs := fun h => hR0_noy1 y1 (hR1sub y1 (hRsub y1 h)) rfl
          have hR_tail_notSrc : ∀ w ∈ R.vs.tail, w ∉ Src := by
            intro w hw hwS
            have hw1 : w ∈ R1.vs.tail := by
              have hwR1 : w ∈ R1.vs := hRsub w (List.mem_of_mem_tail hw)
              have hne : w ≠ R1.fst := by
                intro heq; rw [← hRf] at heq
                cases hRv : R.vs with
                | nil => exact absurd hRv R.ne_nil
                | cons a t =>
                  have hnd := R.nodup; rw [hRv, List.nodup_cons] at hnd
                  have : a = w := by simpa [SPath.fst, hRv] using heq.symm
                  rw [this] at hnd; simp [hRv] at hw; exact hnd.1 hw
              cases hR1v : R1.vs with
              | nil => exact absurd hR1v R1.ne_nil
              | cons a t =>
                rw [hR1v, List.mem_cons] at hwR1
                rcases hwR1 with rfl | hqt
                · exact absurd (by simp [SPath.fst, hR1v]) hne
                · simpa [hR1v] using hqt
            exact hR1tail w hw1 hwS
          have hRz : R.fst ∈ Src := hRf ▸ hR1f
          have hRlY : R.lst ∈ Y := (Finset.mem_erase.mp hRl).2
          simp only [Src, Finset.mem_union, Finset.mem_erase, List.mem_toFinset] at hRz
          rcases hRz with hzQa | ⟨hz_ney1, hzQb⟩
          · -- R starts on Qa: Qa_prefix ++ R.tail and Qb are disjoint!
            obtain ⟨Qa1, _, hQa1f, hQa1l, _, _, hQa1sub, _, _⟩ := spath_split_at Qa hzQa
            have hdisj_Qa1R : ∀ w ∈ Qa1.vs, w ∈ R.vs → w = Qa1.lst := by
              intro w hw1 hwR
              by_contra hne
              have hw_tail : w ∈ R.vs.tail := by
                cases hRv : R.vs with
                | nil => exact absurd hRv R.ne_nil
                | cons a t =>
                  rw [hRv, List.mem_cons] at hwR
                  rcases hwR with rfl | hqt
                  · exact absurd (by simpa [SPath.fst, hRv] using hQa1l.symm) hne
                  · simpa [hRv] using hqt
              exact hR_tail_notSrc w hw_tail (Finset.mem_union_left _ (List.mem_toFinset.mpr (hQa1sub w hw1)))
            obtain ⟨P10, hP10f, hP10l, _, hP10mem⟩ := spath_concat Qa1 R hQa1l hdisj_Qa1R
            obtain ⟨P1, hP1_XY, hP1sub⟩ := to_isXYPath hdisj P10 (hP10f ▸ hQa1f ▸ hQa.1) (hP10l ▸ hRlY)
            refine ⟨P1, Qb, hP1_XY, hQb_XY, ?_⟩
            intro w hw1 hw2
            rcases (hP10mem w).mp (hP1sub w hw1) with hwQa1 | hwR
            · exact hQab w (hQa1sub w hwQa1) hw2
            · by_cases hwy : w = y1
              · exact hR_noy1 (hwy ▸ hwR)
              · have hw_tail : w ∈ R.vs.tail := by
                  cases hRv : R.vs with
                  | nil => exact absurd hRv R.ne_nil
                  | cons a t =>
                    rw [hRv, List.mem_cons] at hwR
                    rcases hwR with hwa | hqt
                    · have hwa' : w = R.fst := by simpa [SPath.fst, hRv] using hwa
                      exact False.elim (hQab w (hwa' ▸ hzQa) hw2)
                    · simpa [hRv] using hqt
                exact hR_tail_notSrc w hw_tail (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwy, List.mem_toFinset.mpr hw2⟩))
          · -- R starts on Qb \ {y1}: Qb_prefix ++ R.tail and Qa' are disjoint!
            obtain ⟨Qb1, Qb2, hQb1f, hQb1l, _, hQb2l, hQb1sub, _, hQb12⟩ := spath_split_at Qb hzQb
            have hy1_Qb2 : y1 ∈ Qb2.vs := by rw [← hQby1, ← hQb2l]; exact List.getLast_mem Qb2.ne_nil
            have hQb1_noy1 : y1 ∉ Qb1.vs := fun hy1Qb1 =>
              hz_ney1 (hQb12 y1 hy1Qb1 hy1_Qb2).symm
            have hdisj_Qb1R : ∀ w ∈ Qb1.vs, w ∈ R.vs → w = Qb1.lst := by
              intro w hw1 hwR
              by_contra hne
              have hw_tail : w ∈ R.vs.tail := by
                cases hRv : R.vs with
                | nil => exact absurd hRv R.ne_nil
                | cons a t =>
                  rw [hRv, List.mem_cons] at hwR
                  rcases hwR with rfl | hqt
                  · exact absurd (by simpa [SPath.fst, hRv] using hQb1l.symm) hne
                  · simpa [hRv] using hqt
              have hw_ney1 : w ≠ y1 := fun h => hQb1_noy1 (h ▸ hw1)
              exact hR_tail_notSrc w hw_tail (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hw_ney1, List.mem_toFinset.mpr (hQb1sub w hw1)⟩))
            obtain ⟨P20, hP20f, hP20l, _, hP20mem⟩ := spath_concat Qb1 R hQb1l hdisj_Qb1R
            obtain ⟨P2, hP2_XY, hP2sub⟩ := to_isXYPath hdisj P20 (hP20f ▸ hQb1f ▸ hQb.1) (hP20l ▸ hRlY)
            refine ⟨Qa', P2, hQa'_XY, hP2_XY, ?_⟩
            intro w hw1 hw2
            rcases (hQa'_mem w).mp hw1 with hwQa | rfl
            · rcases (hP20mem w).mp (hP2sub w hw2) with hwQb1 | hwR
              · exact hQab w hwQa (hQb1sub w hwQb1)
              · have hw_tail : w ∈ R.vs.tail := by
                  cases hRv : R.vs with
                  | nil => exact absurd hRv R.ne_nil
                  | cons a t =>
                    rw [hRv, List.mem_cons] at hwR
                    rcases hwR with hwa | hqt
                    · have hwa' : w = R.fst := by simpa [SPath.fst, hRv] using hwa
                      exact False.elim (hQab w hwQa (hwa' ▸ hzQb))
                    · simpa [hRv] using hqt
                exact hR_tail_notSrc w hw_tail (Finset.mem_union_left _ (List.mem_toFinset.mpr hwQa))
            · rcases (hP20mem y1).mp (hP2sub y1 hw2) with hy1Qb1 | hy1R
              · exact hQb1_noy1 hy1Qb1
              · exact hR_noy1 hy1R
        · -- Qb.lst ≠ y1, so Qa' (ending at y1) and Qb (ending at Qb.lst ≠ y1) are disjoint!
          refine ⟨Qa', Qb, hQa'_XY, hQb_XY, ?_⟩
          intro w hw1 hw2
          rcases (hQa'_mem w).mp hw1 with hwQa | rfl
          · exact hQab w hwQa hw2
          · -- y1 ∈ Qb.vs and y1 ≠ Qb.lst => y1 ∈ Qb.vs.dropLast, contradicting hQb_XY!
            have hy1_drop : y1 ∈ Qb.vs.dropLast := by
              obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hw2
              have : j < Qb.vs.length - 1 := by
                by_contra hge; apply hQby1; rw [← hj_eq, SPath.lst, List.getLast_eq_getElem]
                congr 1; omega
              rw [List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp [List.getElem_dropLast, hj_eq]⟩
            exact hQb_XY.2.2.2 y1 hy1_drop hy1Y
      by_cases h1p : Q1.lst = p
      · exact hresolve Q1 Q2 hQ1_XY' hQ2_XY' hQdisj h1p
      · by_cases h2p : Q2.lst = p
        · exact hresolve Q2 Q1 hQ2_XY' hQ1_XY' (fun w h2 h1 => hQdisj w h1 h2) h2p
        · exact ⟨Q1, Q2, htoXY Q1 hQ1_XY' h1p, htoXY Q2 hQ2_XY' h2p, hQdisj⟩


/- ### Section 3: Odd Cycle Extraction from Non-Bipartite Connected Graph -/

/-- Any cyclic odd walk (list `l` with `l.IsChain G.Adj` and `G.Adj l[l.length - 1] l[0]`)
contains a simple (`Nodup`) odd cycle of length `>= 3`. -/
private lemma simple_odd_cycle_of_cyclic_chain {V : Type*} {G : SimpleGraph V} :
    ∀ (n : ℕ) (l : List V), l.length ≤ n → (hne : l ≠ []) → Odd l.length →
      l.IsChain G.Adj →
      G.Adj (l[l.length - 1]'(by have := List.length_pos_iff_ne_nil.mpr hne; omega))
            (l[0]'(by have := List.length_pos_iff_ne_nil.mpr hne; omega)) →
      ∃ (C : List V) (hge : 3 ≤ C.length), Odd C.length ∧ C.Nodup ∧ C.IsChain G.Adj ∧
        G.Adj (C[C.length - 1]'(by omega)) (C[0]'(by omega)) := by
  intro n
  induction n with
  | zero => intro l hle hne; have := List.length_pos_iff_ne_nil.mpr hne; omega
  | succ n ih =>
    intro l hle hne hodd hch hwrap
    have hge3 : 3 ≤ l.length := by
      rcases hodd with ⟨m, hm⟩
      by_cases hm0 : m = 0
      · exfalso
        have hlen1 : l.length = 1 := by omega
        simp [hlen1] at hwrap
      · omega
    by_cases hnd : l.Nodup
    · exact ⟨l, hge3, hodd, hnd, hch, hwrap⟩
    · -- Find 0 <= i < j < l.length with l[i] = l[j]
      have hex : ∃ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j ∧ l[i] = l[j] := by
        by_contra hno
        push Not at hno
        apply hnd
        rw [List.nodup_iff_injective_getElem]
        intro a b hab
        rcases lt_trichotomy a.val b.val with hlt | heq | hgt
        · exact absurd hab (hno a.val b.val a.isLt b.isLt hlt)
        · exact Fin.ext heq
        · exact absurd hab.symm (hno b.val a.val b.isLt a.isLt hgt)
      obtain ⟨i, j, hi, hj, hij, hEq⟩ := hex
      let l1 := (l.drop i).take (j - i)
      let l2 := l.take i ++ l.drop j
      have hl1_len : l1.length = j - i := by simp [l1, List.length_take, List.length_drop]; omega
      have hl2_len : l2.length = l.length - (j - i) := by simp [l2, List.length_append, List.length_take, List.length_drop]; omega
      have hl1_ne : l1 ≠ [] := by intro h; have := congrArg List.length h; simp [hl1_len] at this; omega
      have hl2_ne : l2 ≠ [] := by intro h; have := congrArg List.length h; simp [hl2_len] at this; omega
      have hl1_ch : l1.IsChain G.Adj := isChain_take (isChain_drop hch i) (j - i)
      have hl1_wrap : G.Adj l1[l1.length - 1] l1[0] := by
        have h1 : l1[l1.length - 1] = l[j - 1] := by
          simp only [l1, List.getElem_take, List.getElem_drop, hl1_len]; congr 1; omega
        have h2 : l1[0] = l[i] := by simp [l1]
        rw [h1, h2, hEq]
        have hstep := List.isChain_iff_getElem.mp hch (j - 1) (by omega)
        convert hstep using 2; omega
      have hl2_ch : l2.IsChain G.Adj := by
        apply isChain_append (l.take i) (l.drop j) (isChain_take hch i) (isChain_drop hch j)
        intro hneA hneB
        have hi_pos : 0 < i := by
          by_contra h0; simp [show i = 0 by omega] at hneA
        rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
        simp only [List.length_take, List.getElem_take, List.getElem_drop, Nat.add_zero]
        have hmin : min i l.length - 1 = i - 1 := by omega
        rw [← hEq]
        have hstep := List.isChain_iff_getElem.mp hch (i - 1) (by omega)
        convert hstep using 2; omega
      have hl2_wrap : G.Adj l2[l2.length - 1] l2[0] := by
        have hlast : l2[l2.length - 1]'(by omega) = l[l.length - 1]'(by omega) := by
          have hl2l : (l.take i ++ l.drop j).length = l.length - (j - i) := hl2_len
          simp only [l2]
          rw [List.getElem_append_right (by simp [List.length_take]; omega)]
          simp only [List.getElem_drop, List.length_take]
          congr 1; omega
        have hfirst : l2[0]'(by omega) = l[0]'(by omega) := by
          by_cases hi0 : i = 0
          · simp only [l2, hi0, List.take_zero, List.nil_append, List.getElem_drop, Nat.add_zero]
            simp only [hi0] at hEq; exact hEq.symm
          · simp only [l2]
            rw [List.getElem_append_left (by simp [List.length_take]; omega)]
            simp
        rw [hlast, hfirst]; exact hwrap
      by_cases h1odd : Odd l1.length
      · exact ih l1 (by omega) hl1_ne h1odd hl1_ch hl1_wrap
      · have h2odd : Odd l2.length := by
          rcases hodd with ⟨m, hm⟩
          have h1ev : l1.length % 2 = 0 := by
            by_contra ho; exact h1odd ⟨l1.length / 2, by omega⟩
          exact ⟨l2.length / 2, by omega⟩
        exact ih l2 (by omega) hl2_ne h2odd hl2_ch hl2_wrap

/-- Any connected non-bipartite finite graph contains an explicit simple odd cycle. -/
private lemma exists_odd_cycle_of_not_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    ∃ (C : List V) (hge : 3 ≤ C.length), Odd C.length ∧ C.Nodup ∧ C.IsChain G.Adj ∧
      G.Adj (C[C.length - 1]'(by omega)) (C[0]'(by omega)) := by
  classical
  obtain ⟨r⟩ := hconn.nonempty
  have hex_edge : ∃ u v : V, G.Adj u v ∧ G.dist r u % 2 = G.dist r v % 2 := by
    by_contra hno
    push Not at hno
    apply hnb
    refine ⟨SimpleGraph.Coloring.mk (fun v => (⟨G.dist r v % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2)) ?_⟩
    intro u v huv hcol
    exact hno u v huv (congrArg Fin.val hcol)
  obtain ⟨u, v, huv, hpar⟩ := hex_edge
  obtain ⟨Pu, hPu_len⟩ := hconn.exists_walk_length_eq_dist r u
  obtain ⟨Qv, hQv_len⟩ := hconn.exists_walk_length_eq_dist r v
  let W : G.Walk r r := Pu.append (SimpleGraph.Walk.cons huv Qv.reverse)
  have hW_len : W.length = G.dist r u + 1 + G.dist r v := by
    simp [W, SimpleGraph.Walk.length_append, hPu_len, hQv_len]; omega
  let l := W.support.dropLast
  have hl_len : l.length = W.length := by
    simp [l, List.length_dropLast, SimpleGraph.Walk.length_support]
  have hl_ne : l ≠ [] := by intro h; have := congrArg List.length h; simp [hl_len, hW_len] at this
  have hl_odd : Odd l.length := ⟨(G.dist r u + G.dist r v) / 2, by omega⟩
  have hl_ch : l.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [l, List.length_dropLast] at hi
    simp only [l, List.getElem_dropLast]
    exact (List.isChain_iff_getElem.mp W.isChain_adj_support) i (by omega)
  have hl_wrap : G.Adj l[l.length - 1] l[0] := by
    have hstep := List.isChain_iff_getElem.mp W.isChain_adj_support (W.length - 1) (by
      rw [SimpleGraph.Walk.length_support]; omega)
    have h1 : l[l.length - 1] = W.support[W.length - 1] := by
      simp [l, List.getElem_dropLast, hl_len]
    have h2 : l[0] = W.support[W.length] := by
      have hfst : l[0] = r := by
        have h0 : l[0] = W.support[0] := by simp [l, List.getElem_dropLast]
        rw [h0, ← List.head_eq_getElem_zero (SimpleGraph.Walk.support_ne_nil W), SimpleGraph.Walk.head_support]
      have hlst : W.support[W.length] = r := by
        have hlen := SimpleGraph.Walk.length_support W
        have heq : W.support[W.length] = W.support.getLast (SimpleGraph.Walk.support_ne_nil W) := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        rw [heq, SimpleGraph.Walk.getLast_support]
      rw [hfst, hlst]
    rw [h1, h2]
    convert hstep using 2; omega
  exact simple_odd_cycle_of_cyclic_chain l.length l (le_refl _) hl_ne hl_odd hl_ch hl_wrap

/- ### Section 4: Killing Any `(k + 1)`-AsymDFLY Core in 2-Connected Non-Bipartite `C_{>= n}`-Odd-Free `G` -/

/-- Helper: cyclic rotation of a simple cycle `C` by offset `idx`. -/
private def rotCycle {V : Type*} (C : List V) (idx : ℕ) : List V :=
  C.drop idx ++ C.take idx

private lemma rotCycle_props {V : Type*} {G : SimpleGraph V} (C : List V)
    (hge : 3 ≤ C.length) (hnd : C.Nodup) (hch : C.IsChain G.Adj)
    (hwrap : G.Adj C[C.length - 1] C[0]) (idx : ℕ) (hidx : idx < C.length) :
    let R := rotCycle C idx
    R.length = C.length ∧ R.Nodup ∧ R.IsChain G.Adj ∧
    G.Adj (R[R.length - 1]'(by simp [R, rotCycle]; omega)) (R[0]'(by simp [R, rotCycle]; omega)) ∧
    (∀ x, x ∈ R ↔ x ∈ C) ∧ R[0]'(by simp [R, rotCycle]; omega) = C[idx] := by
  intro R
  have hlen : R.length = C.length := by simp [R, rotCycle, List.length_append, List.length_drop, List.length_take]; omega
  have hmem : ∀ x, x ∈ R ↔ x ∈ C := by
    intro x
    simp only [R, rotCycle, List.mem_append]
    constructor
    · rintro (h | h); exact List.mem_of_mem_drop h; exact List.mem_of_mem_take h
    · intro hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      by_cases hlt : j < idx
      · right; rw [List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp⟩
      · left; rw [List.mem_iff_getElem]; exact ⟨j - idx, by simp; omega, by simp; congr 1; omega⟩
  have hndR : R.Nodup := by
    dsimp only [R, rotCycle]
    rw [List.nodup_append]
    refine ⟨hnd.sublist (List.drop_sublist _ _), hnd.sublist (List.take_sublist _ _), ?_⟩
    intro a ha b hb hab; subst hab
    obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨i2, hi2, heq⟩ := List.getElem_of_mem hb
    simp only [List.length_drop] at hi1; simp only [List.length_take] at hi2
    simp only [List.getElem_drop, List.getElem_take] at heq
    have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
  have hchR : R.IsChain G.Adj := by
    apply isChain_append (C.drop idx) (C.take idx) (isChain_drop hch idx) (isChain_take hch idx)
    intro hne1 hne2
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    simp only [List.length_drop, List.getElem_drop, List.getElem_take]
    have hidx1 : idx + (C.length - idx - 1) = C.length - 1 := by omega
    simp only [hidx1]; exact hwrap
  have hwrapR : G.Adj (R[R.length - 1]'(by omega)) (R[0]'(by omega)) := by
    by_cases hi0 : idx = 0
    · have hReq : R = C := by simp [R, rotCycle, hi0]
      simpa [hReq] using hwrap
    · have h1 : R[R.length - 1]'(by omega) = C[idx - 1]'(by omega) := by
        have hRl : (C.drop idx ++ C.take idx).length = C.length := hlen
        simp only [R, rotCycle]
        rw [List.getElem_append_right (by simp [List.length_drop]; omega)]
        simp only [List.getElem_take, List.length_drop]; congr 1; omega
      have h2 : R[0] = C[idx] := by
        simp only [R, rotCycle]
        rw [List.getElem_append_left (by simp [List.length_drop]; omega)]
        simp
      rw [h1, h2]
      have hstep := List.isChain_iff_getElem.mp hch (idx - 1) (by omega)
      convert hstep using 2; omega
  have h0 : R[0]'(by rw [hlen]; omega) = C[idx] := by
    simp only [R, rotCycle]
    rw [List.getElem_append_left (by simp [List.length_drop]; omega)]
    simp
  exact ⟨hlen, hndR, hchR, hwrapR, hmem, h0⟩

/-- Main theorem for `H1.R1.H1.R1.H1`: no `(k + 1)`-AsymDFLY core exists in a 2-connected
non-bipartite `C_{>= n}`-odd-free graph (`n = 2*k + 1 >= 501`). -/
private lemma cycle_two_arcs {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (C : List V) (hge : 3 ≤ C.length) (hnd : C.Nodup) (hch : C.IsChain G.Adj)
    (hwrap : G.Adj (C[C.length - 1]'(by omega)) (C[0]'(by omega)))
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < C.length) :
    ∃ A1 A2 : SPath G,
      A1.fst = C[0] ∧ A1.lst = C[i] ∧ A1.vs.length = i + 1 ∧
      A2.fst = C[0] ∧ A2.lst = C[i] ∧ A2.vs.length = C.length - i + 1 ∧
      (∀ x ∈ A1.vs, x ∈ C) ∧ (∀ x ∈ A2.vs, x ∈ C) ∧
      (∀ x ∈ A1.vs.tail.dropLast, x ≠ C[0] ∧ x ≠ C[i]) ∧
      (∀ x ∈ A2.vs.tail.dropLast, x ≠ C[0] ∧ x ≠ C[i]) := by
  let l1 := C.take (i + 1)
  let l2 := C[0] :: (C.drop i).reverse
  have hl1_len : l1.length = i + 1 := by simp [l1, List.length_take]; omega
  have hl2_len : l2.length = C.length - i + 1 := by simp [l2, List.length_drop]
  have hl1_ne : l1 ≠ [] := by intro h; have := congrArg List.length h; simp [hl1_len] at this
  have hl2_ne : l2 ≠ [] := List.cons_ne_nil _ _
  have hl1_nd : l1.Nodup := hnd.sublist (List.take_sublist _ _)
  have hl2_nd : l2.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, List.nodup_reverse.mpr (hnd.sublist (List.drop_sublist _ _))⟩
    intro hmem
    rw [List.mem_reverse] at hmem
    obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
    simp only [List.length_drop] at hj; simp only [List.getElem_drop] at heq
    have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
  have hl1_ch : l1.IsChain G.Adj := isChain_take hch (i + 1)
  have hl2_ch : l2.IsChain G.Adj := by
    change ([C[0]] ++ (C.drop i).reverse).IsChain G.Adj
    apply isChain_append [C[0]] (C.drop i).reverse (List.isChain_singleton _)
      (isChain_reverse_symm (isChain_drop hch i))
    intro _ hneR
    simp only [List.getLast_singleton]
    rw [List.head_eq_getElem_zero]
    simp only [List.getElem_reverse, List.length_drop, List.getElem_drop]
    have : i + (C.length - i - 1 - 0) = C.length - 1 := by omega
    simp only [this]; exact hwrap.symm
  let A1 : SPath G := ⟨l1, hl1_ne, hl1_nd, hl1_ch⟩
  let A2 : SPath G := ⟨l2, hl2_ne, hl2_nd, hl2_ch⟩
  have hA1f : A1.fst = C[0] := by simp [A1, SPath.fst, List.head_eq_getElem_zero, l1]
  have hA1l : A1.lst = C[i] := by simp [A1, SPath.lst, List.getLast_eq_getElem, hl1_len, l1]
  have hA2f : A2.fst = C[0] := by simp [A2, SPath.fst, l2]
  have hA2l : A2.lst = C[i] := by
    have hneR : (C.drop i).reverse ≠ [] := by
      intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
    simp only [A2, SPath.lst, l2, List.getLast_cons hneR]
    rw [List.getLast_eq_getElem]
    simp only [List.length_reverse, List.getElem_reverse, List.length_drop, List.getElem_drop]
    congr 1; omega
  -- Internal vertices of any Nodup SPath avoid fst and lst!
  have hint_ne : ∀ (P : SPath G), ∀ x ∈ P.vs.tail.dropLast, x ≠ P.fst ∧ x ≠ P.lst := by
    intro P x hx
    refine ⟨?_, ?_⟩
    · intro rfl
      have h1 : P.fst ∈ P.vs.tail := List.mem_of_mem_dropLast hx
      cases hPv : P.vs with
      | nil => exact absurd hPv P.ne_nil
      | cons a t =>
        have hndP := P.nodup; rw [hPv, List.nodup_cons] at hndP
        simp [SPath.fst, hPv] at h1; exact hndP.1 h1
    · intro rfl
      cases hPv : P.vs with
      | nil => exact absurd hPv P.ne_nil
      | cons a t =>
        cases ht : t with
        | nil => simp [hPv, ht] at hx
        | cons b t' =>
          have hneT : t ≠ [] := by simp [ht]
          have hlst : P.lst = t.getLast hneT := by simp [SPath.lst, hPv, List.getLast_cons hneT]
          simp only [hPv, List.tail_cons, hlst] at hx
          have hndT : t.Nodup := (List.nodup_cons.mp (hPv ▸ P.nodup)).2
          obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hx
          simp only [List.length_dropLast] at hj
          have hj' : j < t.dropLast.length := by simp; omega
          have h1 : t[j] = t[t.length - 1] := by
            rw [← List.getElem_dropLast hj', hxj, List.getLast_eq_getElem]
          have := (List.Nodup.getElem_inj_iff hndT).mp h1; omega
  refine ⟨A1, A2, hA1f, hA1l, hl1_len, hA2f, hA2l, hl2_len,
    fun x hx => List.mem_of_mem_take hx,
    fun x hx => by
      simp only [A2, l2, List.mem_cons, List.mem_reverse] at hx
      rcases hx with rfl | h; exact List.getElem_mem _; exact List.mem_of_mem_drop h,
    fun x hx => by simpa [hA1f, hA1l] using hint_ne A1 x hx,
    fun x hx => by simpa [hA2f, hA2l] using hint_ne A2 x hx⟩

private lemma odd_cycle_cases_kill {m : ℕ} (hm3 : 3 ≤ m)
    {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    (h2conn : ∀ v : Fin m, (G.induce {u | u ≠ v}).Connected)
    (S : Finset (Fin m)) (hS_card : 2 ≤ S.card)
    (col : Fin m → Bool)
    (hno_wrong : ∀ (P : SPath G),
      P.fst ∈ S → P.lst ∈ S → P.fst ≠ P.lst →
      (∀ x ∈ P.vs.tail.dropLast, x ∉ S) →
      ((col P.fst = col P.lst ∧ (P.vs.length - 1) % 2 = 1) ∨
       (col P.fst ≠ col P.lst ∧ (P.vs.length - 1) % 2 = 0)) → False)
    (hkill_pair : ∀ (P1 P2 : SPath G),
      P1.fst ∈ S → P1.lst ∈ S → P1.fst ≠ P1.lst →
      P2.fst = P1.fst → P2.lst = P1.lst →
      (∀ x ∈ P1.vs.tail.dropLast, x ∉ S) → (∀ x ∈ P2.vs.tail.dropLast, x ∉ S) →
      Odd ((P1.vs.length - 1) + (P2.vs.length - 1)) → False)
    (C0 : List (Fin m)) (hC0_ge : 3 ≤ C0.length) (hC0_odd : Odd C0.length)
    (hC0_nd : C0.Nodup) (hC0_ch : C0.IsChain G.Adj)
    (hC0_wrap : G.Adj (C0[C0.length - 1]'(by omega)) (C0[0]'(by omega))) :
    False := by
  -- Step 4: Case split on |(C0.toFinset) ∩ S|!
  let CS := C0.toFinset ∩ S
  by_cases hCS0 : CS.card = 0
  · -- Case 3: C0 is completely disjoint from S! Apply two_disjoint_paths_of_twoConn!
    have hdisj_CS : Disjoint C0.toFinset S := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hCS0)
    have hC0_card : 2 ≤ C0.toFinset.card := by rw [List.toFinset_card_of_nodup hC0_nd]; omega
    obtain ⟨P1, P2, hP1_XY, hP2_XY, hP12⟩ :=
      two_disjoint_paths_of_twoConn (by rw [Fintype.card_fin]; omega : 3 ≤ Fintype.card (Fin m)) h2conn
        (Finset.univ \ S).card C0.toFinset S (le_refl _) hdisj_CS hC0_card (by omega)
    -- Rotate C0 to start at P1.fst!
    have hc1_mem : P1.fst ∈ C0 := List.mem_toFinset.mp hP1_XY.1
    obtain ⟨idx1, hidx1, hc1_eq⟩ := List.getElem_of_mem hc1_mem
    obtain ⟨hRlen, hRnd, hRch, hRwrap, hRmem, hR0⟩ := rotCycle_props C0 hC0_ge hC0_nd hC0_ch hC0_wrap idx1 hidx1
    let C := rotCycle C0 idx1
    have hClen : C.length = C0.length := hRlen
    have hC0_fst : C[0]'(by rw [hClen]; omega) = P1.fst := hR0.trans hc1_eq
    have hc2_mem : P2.fst ∈ C := (hRmem _).mpr (List.mem_toFinset.mp hP2_XY.1)
    obtain ⟨idx2, hidx2, hc2_eq⟩ := List.getElem_of_mem hc2_mem
    have hidx2_pos : 1 ≤ idx2 := by
      by_contra h0
      have hjeq : idx2 = 0 := by omega
      have hEq : P1.fst = P2.fst := by rw [← hC0_fst, ← hc2_eq]; simp only [hjeq]
      exact hP12 P1.fst (List.head_mem P1.ne_nil) (hEq ▸ List.head_mem P2.ne_nil)
    obtain ⟨A1, A2, hA1f, hA1l, hA1len, hA2f, hA2l, hA2len, hA1C, hA2C, _, _⟩ :=
      cycle_two_arcs C (by omega) hRnd hRch hRwrap idx2 hidx2_pos hidx2
    -- Build two paths from P1.lst to P2.lst: Q1 = P1.reverse ++ A1 ++ P2 and Q2 = P1.reverse ++ A2 ++ P2!
    have hbuild : ∀ (A : SPath G), A.fst = P1.fst → A.lst = P2.fst → (∀ x ∈ A.vs, x ∈ C) →
        ∃ Q : SPath G, Q.fst = P1.lst ∧ Q.lst = P2.lst ∧
          Q.vs.length - 1 = (P1.vs.length - 1) + (A.vs.length - 1) + (P2.vs.length - 1) ∧
          (∀ x ∈ Q.vs.tail.dropLast, x ∉ S) := by
      intro A hAf hAl hAC
      have hdisj1 : ∀ x ∈ P1.reverse.vs, x ∈ A.vs → x = P1.reverse.lst := by
        intro x hx1 hxA
        have hxP1 : x ∈ P1.vs := List.mem_reverse.mp hx1
        have hxC0 : x ∈ C0.toFinset := List.mem_toFinset.mpr ((hRmem x).mp (hAC x hxA))
        rw [P1.reverse_lst]
        cases hPv : P1.vs with
        | nil => exact absurd hPv P1.ne_nil
        | cons p0 pt =>
          rw [hPv, List.mem_cons] at hxP1
          rcases hxP1 with rfl | hpt
          · simp [SPath.fst, hPv]
          · exact absurd hxC0 (hP1_XY.2.2.1 x (by simpa [hPv] using hpt))
      obtain ⟨M, hMf, hMl, hMlen, hMmem⟩ := spath_concat P1.reverse A (by rw [P1.reverse_lst, hAf]) hdisj1
      have hdisj2 : ∀ x ∈ M.vs, x ∈ P2.vs → x = M.lst := by
        intro x hxM hxP2
        rcases (hMmem x).mp hxM with hxP1r | hxA
        · exact absurd hxP2 (hP12 x (List.mem_reverse.mp hxP1r))
        · have hxC0 : x ∈ C0.toFinset := List.mem_toFinset.mpr ((hRmem x).mp (hAC x hxA))
          rw [hMl, hAl]
          cases hPv : P2.vs with
          | nil => exact absurd hPv P2.ne_nil
          | cons p0 pt =>
            rw [hPv, List.mem_cons] at hxP2
            rcases hxP2 with rfl | hpt
            · simp [SPath.fst, hPv]
            · exact absurd hxC0 (hP2_XY.2.2.1 x (by simpa [hPv] using hpt))
      obtain ⟨Q, hQf, hQl, hQlen, hQmem⟩ := spath_concat M P2 (by rw [hMl, hAl]) hdisj2
      refine ⟨Q, by rw [hQf, hMf, P1.reverse_fst], by rw [hQl], ?_, ?_⟩
      · have h1 : 1 ≤ P1.vs.length := List.length_pos_iff_ne_nil.mpr P1.ne_nil
        have h2 : 1 ≤ A.vs.length := List.length_pos_iff_ne_nil.mpr A.ne_nil
        have h3 : 1 ≤ P2.vs.length := List.length_pos_iff_ne_nil.mpr P2.ne_nil
        have hrl : P1.reverse.vs.length = P1.vs.length := List.length_reverse
        omega
      · intro x hx hxS
        have hx_ne1 : x ≠ P1.lst := by
          intro rfl
          have h1 : P1.lst ∈ Q.vs.tail := List.mem_of_mem_dropLast hx
          cases hQv : Q.vs with
          | nil => exact absurd hQv Q.ne_nil
          | cons a t =>
            have hndQ := Q.nodup; rw [hQv, List.nodup_cons] at hndQ
            have ha : a = P1.lst := by simpa [SPath.fst, hQv] using hQf.trans (hMf.trans P1.reverse_fst)
            rw [ha] at hndQ; simp [hQv] at h1; exact hndQ.1 h1
        have hx_ne2 : x ≠ P2.lst := by
          intro rfl
          cases hQv : Q.vs with
          | nil => exact absurd hQv Q.ne_nil
          | cons a t =>
            cases ht : t with
            | nil => simp [hQv, ht] at hx
            | cons b t' =>
              have hneT : t ≠ [] := by simp [ht]
              have hlst : P2.lst = t.getLast hneT := by
                have := hQl; simp only [SPath.lst, hQv, List.getLast_cons hneT] at this; exact this.symm
              simp only [hQv, List.tail_cons, hlst] at hx
              have hndT : t.Nodup := (List.nodup_cons.mp (hQv ▸ Q.nodup)).2
              obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hx
              simp only [List.length_dropLast] at hj
              have hj' : j < t.dropLast.length := by simp; omega
              have h1 : t[j] = t[t.length - 1] := by rw [← List.getElem_dropLast hj', hxj, List.getLast_eq_getElem]
              have := (List.Nodup.getElem_inj_iff hndT).mp h1; omega
        have hxQ : x ∈ Q.vs := List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)
        rcases (hQmem x).mp hxQ with hxM | hxP2
        · rcases (hMmem x).mp hxM with hxP1r | hxA
          · have hxP1 : x ∈ P1.vs := List.mem_reverse.mp hxP1r
            have hx_drop : x ∈ P1.vs.dropLast := by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxP1
              have : j < P1.vs.length - 1 := by
                by_contra hge; apply hx_ne1; simp [SPath.lst, List.getLast_eq_getElem, show j = P1.vs.length - 1 by omega]
              rw [List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp [List.getElem_dropLast]⟩
            exact hP1_XY.2.2.2 x hx_drop hxS
          · exact Finset.disjoint_left.mp hdisj_CS (List.mem_toFinset.mpr ((hRmem x).mp (hAC x hxA))) hxS
        · have hx_drop : x ∈ P2.vs.dropLast := by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxP2
            have : j < P2.vs.length - 1 := by
              by_contra hge; apply hx_ne2; simp [SPath.lst, List.getLast_eq_getElem, show j = P2.vs.length - 1 by omega]
            rw [List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp [List.getElem_dropLast]⟩
          exact hP2_XY.2.2.2 x hx_drop hxS
    obtain ⟨Q1, hQ1f, hQ1l, hQ1len, hQ1int⟩ := hbuild A1 (hA1f.trans hC0_fst) (hA1l.trans hc2_eq) hA1C
    obtain ⟨Q2, hQ2f, hQ2l, hQ2len, hQ2int⟩ := hbuild A2 (hA2f.trans hC0_fst) (hA2l.trans hc2_eq) hA2C
    have hne12 : P1.lst ≠ P2.lst := fun h => hP12 P1.lst (List.getLast_mem P1.ne_nil) (h ▸ List.getLast_mem P2.ne_nil)
    have hodd_sum : Odd ((Q1.vs.length - 1) + (Q2.vs.length - 1)) := by
      rcases hC0_odd with ⟨t, ht⟩
      refine ⟨(P1.vs.length - 1) + (P2.vs.length - 1) + t, ?_⟩
      omega
    exact hkill_pair Q1 Q2 (hQ1f ▸ hP1_XY.2.1) (hQ1l ▸ hP2_XY.2.1) (by rwa [hQ1f, hQ1l])
      (hQ2f.trans hQ1f.symm) (hQ2l.trans hQ1l.symm) hQ1int hQ2int hodd_sum
  · by_cases hCS1 : CS.card = 1
    · -- Case 2: C0 meets S at exactly ONE vertex s1! Delete s1 via h2conn s1!
      obtain ⟨s1, hs1_eq⟩ := Finset.card_eq_one.mp hCS1
      have hs1_in : s1 ∈ CS := hs1_eq ▸ Finset.mem_singleton_self s1
      have hs1C0 : s1 ∈ C0 := List.mem_toFinset.mp (Finset.mem_inter.mp hs1_in).1
      have hs1S : s1 ∈ S := (Finset.mem_inter.mp hs1_in).2
      obtain ⟨idx1, hidx1, hs1_get⟩ := List.getElem_of_mem hs1C0
      obtain ⟨hRlen, hRnd, hRch, hRwrap, hRmem, hR0⟩ := rotCycle_props C0 hC0_ge hC0_nd hC0_ch hC0_wrap idx1 hidx1
      let C := rotCycle C0 idx1
      have hClen : C.length = C0.length := hRlen
      have hC0_s1 : C[0]'(by rw [hClen]; omega) = s1 := hR0.trans hs1_get
      -- Pick s2 ∈ S \ {s1}, connect C[1] (≠ s1) to s2 in G \ {s1}!
      obtain ⟨s2, hs2'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hs1S]; omega : 0 < (S.erase s1).card)
      have hs2_ne : s2 ≠ s1 := (Finset.mem_erase.mp hs2').1
      have hs2S : s2 ∈ S := (Finset.mem_erase.mp hs2').2
      let c1 := C[1]'(by rw [hRlen]; omega)
      have hc1_ne : c1 ≠ s1 := by
        intro h; rw [← hC0_s1] at h
        have := (List.Nodup.getElem_inj_iff hRnd).mp h; omega
      obtain ⟨Q0, hQ0f, hQ0l, hQ0_nos1⟩ := spath_of_reachable_induce hc1_ne hs2_ne
        ((h2conn s1).preconnected ⟨c1, hc1_ne⟩ ⟨s2, hs2_ne⟩)
      -- Trim Q0 to LAST hit in C \ {s1} and FIRST hit in S \ {s1}
      let C' : Finset (Fin m) := C.toFinset.erase s1
      let S' : Finset (Fin m) := S.erase s1
      have hdisj_CS' : Disjoint C' S' := by
        rw [Finset.disjoint_left]; intro x hxC hxS
        have hxne : x ≠ s1 := (Finset.mem_erase.mp hxC).1
        have hxCS : x ∈ CS := Finset.mem_inter.mpr
          ⟨List.mem_toFinset.mpr ((hRmem x).mp (List.mem_toFinset.mp (Finset.mem_erase.mp hxC).2)),
           (Finset.mem_erase.mp hxS).2⟩
        rw [hs1_eq, Finset.mem_singleton] at hxCS; exact hxne hxCS
      have hc1C' : c1 ∈ C' := Finset.mem_erase.mpr ⟨hc1_ne, List.mem_toFinset.mpr (List.getElem_mem _)⟩
      obtain ⟨Q, hQ_XY, hQsub⟩ := to_isXYPath hdisj_CS' Q0 (hQ0f ▸ hc1C') (hQ0l ▸ hs2')
      have hQ_nos1 : s1 ∉ Q.vs := fun h => hQ0_nos1 s1 (hQsub s1 h) rfl
      have hQfst_C : Q.fst ∈ C := List.mem_toFinset.mp (Finset.mem_erase.mp hQ_XY.1).2
      obtain ⟨idx2, hidx2, hQf_eq⟩ := List.getElem_of_mem hQfst_C
      have hidx2_pos : 1 ≤ idx2 := by
        by_contra h0
        have hidx2_0 : idx2 = 0 := by omega
        have : Q.fst = s1 := by rw [← hQf_eq, ← hC0_s1]; simp only [hidx2_0]
        exact (Finset.mem_erase.mp hQ_XY.1).1 this
      obtain ⟨A1, A2, hA1f, hA1l, hA1len, hA2f, hA2l, hA2len, hA1C, hA2C, hA1int, hA2int⟩ :=
        cycle_two_arcs C (by omega) hRnd hRch hRwrap idx2 hidx2_pos hidx2
      have hbuild : ∀ (A : SPath G), A.fst = s1 → A.lst = Q.fst → (∀ x ∈ A.vs, x ∈ C) →
          ∃ R : SPath G, R.fst = s1 ∧ R.lst = Q.lst ∧
            R.vs.length - 1 = (A.vs.length - 1) + (Q.vs.length - 1) ∧
            (∀ x ∈ R.vs.tail.dropLast, x ∉ S) := by
        intro A hAf hAl hAC
        have hdisjAQ : ∀ x ∈ A.vs, x ∈ Q.vs → x = A.lst := by
          intro x hxA hxQ
          have hx_nes1 : x ≠ s1 := fun h => hQ_nos1 (h ▸ hxQ)
          have hxC' : x ∈ C' := Finset.mem_erase.mpr ⟨hx_nes1, List.mem_toFinset.mpr (hAC x hxA)⟩
          rw [hAl]
          cases hQv : Q.vs with
          | nil => exact absurd hQv Q.ne_nil
          | cons q0 qt =>
            rw [hQv, List.mem_cons] at hxQ
            rcases hxQ with rfl | hqt
            · simp [SPath.fst, hQv]
            · exact absurd hxC' (hQ_XY.2.2.1 x (by simpa [hQv] using hqt))
        obtain ⟨R, hRf, hRl, hRlen', hRmem'⟩ := spath_concat A Q hAl hdisjAQ
        refine ⟨R, hRf.trans hAf, hRl, ?_, ?_⟩
        · have h1 : 1 ≤ A.vs.length := List.length_pos_iff_ne_nil.mpr A.ne_nil
          have h2 : 1 ≤ Q.vs.length := List.length_pos_iff_ne_nil.mpr Q.ne_nil
          omega
        · intro x hx hxS
          have hx_nes1 : x ≠ s1 := by
            intro hx_eq
            have h1 : s1 ∈ R.vs.tail := hx_eq ▸ List.mem_of_mem_dropLast hx
            cases hRv : R.vs with
            | nil => exact absurd hRv R.ne_nil
            | cons a t =>
              have hndR := R.nodup; rw [hRv, List.nodup_cons] at hndR
              have ha : a = s1 := by simpa [SPath.fst, hRv] using hRf.trans hAf
              rw [ha] at hndR; simp [hRv] at h1; exact hndR.1 h1
          have hx_nelst : x ≠ Q.lst := by
            intro rfl
            cases hRv : R.vs with
            | nil => exact absurd hRv R.ne_nil
            | cons a t =>
              cases ht : t with
              | nil => simp [hRv, ht] at hx
              | cons b t' =>
                have hneT : t ≠ [] := by simp [ht]
                have hlst : Q.lst = t.getLast hneT := by
                  have := hRl; simp only [SPath.lst, hRv, List.getLast_cons hneT] at this; exact this.symm
                simp only [hRv, List.tail_cons, hlst] at hx
                have hndT : t.Nodup := (List.nodup_cons.mp (hRv ▸ R.nodup)).2
                obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hx
                simp only [List.length_dropLast] at hj
                have hj' : j < t.dropLast.length := by simp; omega
                have h1 : t[j] = t[t.length - 1] := by rw [← List.getElem_dropLast hj', hxj, List.getLast_eq_getElem]
                have := (List.Nodup.getElem_inj_iff hndT).mp h1; omega
          have hxR : x ∈ R.vs := List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)
          rcases (hRmem' x).mp hxR with hxA | hxQ
          · have hxCS : x ∈ CS := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ((hRmem x).mp (hAC x hxA)), hxS⟩
            rw [hs1_eq, Finset.mem_singleton] at hxCS; exact hx_nes1 hxCS
          · have hx_drop : x ∈ Q.vs.dropLast := by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxQ
              have : j < Q.vs.length - 1 := by
                by_contra hge; apply hx_nelst; simp [SPath.lst, List.getLast_eq_getElem, show j = Q.vs.length - 1 by omega]
              rw [List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp [List.getElem_dropLast]⟩
            exact hQ_XY.2.2.2 x hx_drop (Finset.mem_erase.mpr ⟨hx_nes1, hxS⟩)
      obtain ⟨R1, hR1f, hR1l, hR1len, hR1int⟩ := hbuild A1 (hA1f.trans hC0_s1) (hA1l.trans hQf_eq) hA1C
      obtain ⟨R2, hR2f, hR2l, hR2len, hR2int⟩ := hbuild A2 (hA2f.trans hC0_s1) (hA2l.trans hQf_eq) hA2C
      have hne_s1Q : s1 ≠ Q.lst := (Finset.mem_erase.mp hQ_XY.2.1).1.symm
      have hodd_sum : Odd ((R1.vs.length - 1) + (R2.vs.length - 1)) := by
        rcases hC0_odd with ⟨t, ht⟩
        refine ⟨(Q.vs.length - 1) + t, ?_⟩; omega
      exact hkill_pair R1 R2 (hR1f ▸ hs1S) (hR1l ▸ (Finset.mem_erase.mp hQ_XY.2.1).2) (by rwa [hR1f, hR1l])
        (hR2f.trans hR1f.symm) (hR2l.trans hR1l.symm) hR1int hR2int hodd_sum
    · -- Case 1: |V(C0) ∩ S| >= 2! Rotate C0 to start at s0 ∈ V(C0) ∩ S and walk along C0!
      have hCS2 : 2 ≤ CS.card := by omega
      obtain ⟨s0, hs0⟩ := Finset.card_pos.mp (by omega : 0 < CS.card)
      have hs0C0 : s0 ∈ C0 := List.mem_toFinset.mp (Finset.mem_inter.mp hs0).1
      obtain ⟨idx0, hidx0, hs0_get⟩ := List.getElem_of_mem hs0C0
      obtain ⟨hRlen, hRnd, hRch, hRwrap, hRmem, hR0⟩ := rotCycle_props C0 hC0_ge hC0_nd hC0_ch hC0_wrap idx0 hidx0
      let C := rotCycle C0 idx0
      have hClen : C.length = C0.length := hRlen
      -- Prove by contradiction: if every S-to-S segment of C has GOOD parity (col u = col v <-> len even),
      -- then col(C[i]) = col(C[0]) ⊕ (i % 2) for EVERY index i with C[i] ∈ S — wait:
      -- even simpler! Track the list of indices 0 = j_0 < j_1 < ... < j_{r-1} < C.length where C[j] ∈ S!
      -- By induction on t, `col C[j_t] = xor (col C[0]) (j_t % 2 == 1)`!
      -- Then on the wrap-around segment from j_{r-1} to C.length (ending at C[0]),
      -- length is `C.length - j_{r-1}`, and since C.length is ODD, that last segment MUST have WRONG parity!
      let Idxs := (Finset.range C.length).filter (fun i => ∃ hi : i < C.length, C[i] ∈ S)
      have hC_ge : 3 ≤ C.length := by rw [hRlen]; omega
      have h0_in : 0 ∈ Idxs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, by
        rw [hR0, hs0_get]; exact (Finset.mem_inter.mp hs0).2⟩⟩
      have hIdxs_ge2 : 2 ≤ Idxs.card := by
        have hmaps : Set.MapsTo (fun v : Fin m => if hv : v ∈ C then C.idxOf v else 0) (CS : Set (Fin m)) (Idxs : Set ℕ) := by
          intro v hv
          have hvC : v ∈ C := (hRmem v).mpr (List.mem_toFinset.mp (Finset.mem_inter.mp hv).1)
          have hvS : v ∈ S := (Finset.mem_inter.mp hv).2
          simp only [Finset.mem_coe, hvC, ↓reduceDIte, Idxs, Finset.mem_filter, Finset.mem_range]
          exact ⟨List.idxOf_lt_length_iff.mpr hvC, List.idxOf_lt_length_iff.mpr hvC, by simpa using hvS⟩
        have hinj : Set.InjOn (fun v : Fin m => if hv : v ∈ C then C.idxOf v else 0) (CS : Set (Fin m)) := by
          intro a ha b hb hab
          have haC : a ∈ C := (hRmem a).mpr (List.mem_toFinset.mp (Finset.mem_inter.mp ha).1)
          have hbC : b ∈ C := (hRmem b).mpr (List.mem_toFinset.mp (Finset.mem_inter.mp hb).1)
          simp only [haC, hbC, ↓reduceDIte] at hab
          have h1 : C[C.idxOf a]'(List.idxOf_lt_length_iff.mpr haC) = a := List.getElem_idxOf _
          have h2 : C[C.idxOf b]'(List.idxOf_lt_length_iff.mpr hbC) = b := List.getElem_idxOf _
          rw [← h1, ← h2]; congr 1
        exact le_trans hCS2 (Finset.card_le_card_of_injOn _ hmaps hinj)
      let e := Idxs.orderEmbOfFin rfl
      have he_mem : ∀ r : Fin Idxs.card, e r ∈ Idxs := fun r => Finset.orderEmbOfFin_mem Idxs rfl r
      have he_lt : ∀ r : Fin Idxs.card, e r < C.length := fun r => Finset.mem_range.mp (Finset.mem_filter.mp (he_mem r)).1
      have he_S : ∀ r : Fin Idxs.card, C[e r]'(he_lt r) ∈ S := fun r => (Finset.mem_filter.mp (he_mem r)).2.2
      have he_surj : ∀ x ∈ Idxs, ∃ idx : Fin Idxs.card, e idx = x := by
        intro x hx
        obtain ⟨idx, hidx⟩ := (Idxs.orderIsoOfFin rfl).surjective ⟨x, hx⟩
        exact ⟨idx, congrArg Subtype.val hidx⟩
      have he0 : e ⟨0, by omega⟩ = 0 := by
        have hle0 : e ⟨0, by omega⟩ ≤ 0 := by
          obtain ⟨j, hj⟩ := he_surj 0 h0_in
          have hle : e ⟨0, by omega⟩ ≤ e j := e.monotone (Nat.zero_le j.val)
          omega
        omega
      -- Adjacent indices e r and e (r + 1) have NO element of S strictly between them!
      have hseg_good : ∀ (r : ℕ) (hr : r + 1 < Idxs.card),
          (col (C[e ⟨r, by omega⟩]'(he_lt _)) = col (C[e ⟨r + 1, hr⟩]'(he_lt _)) ↔
            (e ⟨r + 1, hr⟩ - e ⟨r, by omega⟩) % 2 = 0) := by
        intro r hr
        let a := e ⟨r, by omega⟩
        let b := e ⟨r + 1, hr⟩
        have hab : a < b := e.strictMono (by show r < r + 1; omega)
        have hbL : b < C.length := he_lt ⟨r + 1, hr⟩
        let seg := (C.drop a).take (b - a + 1)
        have hseg_len : seg.length = b - a + 1 := by simp [seg, List.length_take, List.length_drop]; omega
        have hseg_ne : seg ≠ [] := by intro h; have := congrArg List.length h; simp [hseg_len] at this
        let P : SPath G := ⟨seg, hseg_ne, hRnd.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _)),
          isChain_take (isChain_drop hRch a) _⟩
        have hPf : P.fst = C[a]'(he_lt ⟨r, by omega⟩) := by simp [P, SPath.fst, List.head_eq_getElem_zero, seg]
        have hPl : P.lst = C[b]'hbL := by
          simp only [P, SPath.lst, List.getLast_eq_getElem, hseg_len, seg, List.getElem_take, List.getElem_drop]
          congr 1; omega
        have hPne : P.fst ≠ P.lst := by
          rw [hPf, hPl]; intro h; have := (List.Nodup.getElem_inj_iff hRnd).mp h; omega
        have hPint : ∀ x ∈ P.vs.tail.dropLast, x ∉ S := by
          intro x hx hxS
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          simp only [List.length_dropLast, List.length_tail, P, hseg_len] at hj
          have hget : P.vs.tail.dropLast[j] = C[a + 1 + j]'(by omega) := by
            simp only [List.getElem_dropLast, List.getElem_tail, P, seg, List.getElem_take, List.getElem_drop]
            congr 1; omega
          rw [hget] at hxS
          have hin : a + 1 + j ∈ Idxs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hxS⟩⟩
          obtain ⟨idx, hidx⟩ := he_surj (a + 1 + j) hin
          have hgt_r : r < idx.val := by
            by_contra hle; have : e idx ≤ a := e.monotone (by show idx.val ≤ r; omega); omega
          have hlt_r1 : idx.val < r + 1 := by
            by_contra hge; have : b ≤ e idx := e.monotone (by show r + 1 ≤ idx.val; omega); omega
          omega
        have h1 : col (C[a]'(he_lt ⟨r, by omega⟩)) = col (C[b]'hbL) → (b - a) % 2 = 1 → False :=
          fun hc ho => hno_wrong P (hPf ▸ he_S ⟨r, by omega⟩) (hPl ▸ he_S ⟨r + 1, hr⟩) hPne hPint
            (Or.inl ⟨by rwa [hPf, hPl], by simp only [P, hseg_len]; omega⟩)
        have h2 : col (C[a]'(he_lt ⟨r, by omega⟩)) ≠ col (C[b]'hbL) → (b - a) % 2 = 0 → False :=
          fun hc he => hno_wrong P (hPf ▸ he_S ⟨r, by omega⟩) (hPl ▸ he_S ⟨r + 1, hr⟩) hPne hPint
            (Or.inr ⟨by rwa [hPf, hPl], by simp only [P, hseg_len]; omega⟩)
        constructor
        · intro hc; by_contra hne0; exact h1 hc (by omega)
        · intro he; by_contra hnc; exact h2 hnc he
      -- By induction on r, col(C[e r]) = col(C[0]) ↔ e r % 2 = 0!
      have hpar_ind : ∀ (r : ℕ) (hr : r < Idxs.card),
          (col (C[e ⟨r, hr⟩]'(he_lt _)) = col (C[0]'(by omega)) ↔ e ⟨r, hr⟩ % 2 = 0) := by
        intro r
        induction r with
        | zero => intro hr; simp [he0]
        | succ r ih =>
          intro hr
          have hprev := ih (by omega)
          have hstep := hseg_good r hr
          have hlt_e : e ⟨r, by omega⟩ < e ⟨r + 1, hr⟩ := e.strictMono (by show r < r + 1; omega)
          cases h0 : col (C[0]'(by omega)) <;>
          cases h1 : col (C[e ⟨r, by omega⟩]'(he_lt _)) <;>
          cases h2 : col (C[e ⟨r + 1, hr⟩]'(he_lt _)) <;>
          simp only [h0, h1, h2, reduceCtorEq, true_iff, false_iff] at hprev hstep ⊢ <;> omega
      -- Now apply hno_wrong to the WRAP-AROUND segment from a = e(last) to C[0]!
      let lastIdx : Fin Idxs.card := ⟨Idxs.card - 1, by omega⟩
      let a := e lastIdx
      have ha_pos : 1 ≤ a := by
        have h01 : e ⟨0, by omega⟩ < a := e.strictMono (by show 0 < Idxs.card - 1; omega)
        rw [he0] at h01; omega
      have ha_lt : a < C.length := he_lt lastIdx
      let wseg := C.drop a ++ [C[0]'(by omega)]
      have hwseg_len : wseg.length = C.length - a + 1 := by simp [wseg, List.length_drop]
      have hwseg_ne : wseg ≠ [] := by intro h; have := congrArg List.length h; simp [hwseg_len] at this
      have hwseg_nd : wseg.Nodup := by
        dsimp only [wseg]
        rw [List.nodup_append]
        refine ⟨hRnd.sublist (List.drop_sublist _ _), List.nodup_singleton _, ?_⟩
        intro x hx y hy hxy; subst hxy
        simp only [List.mem_singleton] at hy; subst hy
        obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hx
        simp only [List.length_drop] at hj; simp only [List.getElem_drop] at heq
        have := (List.Nodup.getElem_inj_iff hRnd).mp heq; omega
      have hwseg_ch : wseg.IsChain G.Adj := by
        apply isChain_append (C.drop a) [C[0]'(by omega)] (isChain_drop hRch a) (List.isChain_singleton _)
        intro hneD _
        rw [List.getLast_eq_getElem]
        simp only [List.length_drop, List.getElem_drop, List.head_cons]
        have : a + (C.length - a - 1) = C.length - 1 := by omega
        simp only [this]; exact hRwrap
      let Pw : SPath G := ⟨wseg, hwseg_ne, hwseg_nd, hwseg_ch⟩
      have hPwf : Pw.fst = C[a]'ha_lt := by
        have hneD : C.drop a ≠ [] := by intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
        simp [Pw, SPath.fst, wseg, List.head_append_of_ne_nil hneD, List.head_eq_getElem_zero]
      have hPwl : Pw.lst = C[0]'(by omega) := by
        simp [Pw, SPath.lst, wseg]
      have hPwne : Pw.fst ≠ Pw.lst := by
        rw [hPwf, hPwl]; intro h; have := (List.Nodup.getElem_inj_iff hRnd).mp h; omega
      have hPwint : ∀ x ∈ Pw.vs.tail.dropLast, x ∉ S := by
        intro x hx hxS
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        simp only [List.length_dropLast, List.length_tail, Pw, hwseg_len] at hj
        have hget : Pw.vs.tail.dropLast[j] = C[a + 1 + j]'(by omega) := by
          simp only [List.getElem_dropLast, List.getElem_tail, Pw, wseg]
          rw [List.getElem_append_left (by simp [List.length_drop]; omega)]
          simp only [List.getElem_drop]; congr 1; omega
        rw [hget] at hxS
        have hin : a + 1 + j ∈ Idxs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hxS⟩⟩
        obtain ⟨idx, hidx⟩ := he_surj (a + 1 + j) hin
        have hle_last : e idx ≤ a := e.monotone (by show idx.val ≤ Idxs.card - 1; have := idx.isLt; omega)
        omega
      have hlast_par := hpar_ind (Idxs.card - 1) (by omega)
      rcases hC0_odd with ⟨t, ht⟩
      have hCw_odd : C.length = 2 * t + 1 := by omega
      by_cases hsame : col Pw.fst = col Pw.lst
      · have ha_ev : a % 2 = 0 := hlast_par.mp (by rwa [hPwf, hPwl] at hsame)
        exact hno_wrong Pw (hPwf ▸ he_S lastIdx) (hPwl ▸ by rw [hR0, hs0_get]; exact (Finset.mem_inter.mp hs0).2)
          hPwne hPwint (Or.inl ⟨hsame, by simp only [Pw, hwseg_len]; omega⟩)
      · have ha_odd : a % 2 = 1 := by
          have : ¬ (a % 2 = 0) := fun h => hsame (by rw [hPwf, hPwl]; exact hlast_par.mpr h)
          omega
        exact hno_wrong Pw (hPwf ▸ he_S lastIdx) (hPwl ▸ by rw [hR0, hs0_get]; exact (Finset.mem_inter.mp hs0).2)
          hPwne hPwint (Or.inr ⟨hsame, by simp only [Pw, hwseg_len]; omega⟩)


theorem no_asym_dfly_core_of_twoConn_nonbip
    {n m : ℕ} (hn : 11 ≤ n) (hodd : Odd n) (hm_lo : 2 * n + 1 ≤ m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (h2conn : ∀ v : Fin m, (G.induce {u | u ≠ v}).Connected)
    (hnb : ¬ G.IsBipartite)
    (hno : ∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ G))
    (A B : Finset (Fin m)) (hdisj : Disjoint A B)
    (hA_lo : (n + 1) / 2 ≤ A.card) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) :
    False := by
  rcases hodd with ⟨k, rfl⟩
  have hk : 5 ≤ k := by omega
  have hk1 : k + 1 ≤ A.card := by omega
  let S : Finset (Fin m) := A ∪ B
  have hS_card : 2 * k + 2 ≤ S.card := by
    rw [Finset.card_union_of_disjoint hdisj]; omega
  -- Step 1: Build bipartite subgraph H on ↑S keeping only A-B edges, and apply AsymDFLY!
  let H : SimpleGraph (↑S) :=
    { Adj := fun x y => G.Adj x.val y.val ∧ ((x.val ∈ A ∧ y.val ∈ B) ∨ (x.val ∈ B ∧ y.val ∈ A))
      symm := ⟨fun _ _ ⟨hadj, hside⟩ => ⟨hadj.symm, hside.symm.imp (fun ⟨h1, h2⟩ => ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => ⟨h2, h1⟩)⟩⟩
      loopless := ⟨fun x ⟨hadj, _⟩ => G.loopless.irrefl _ hadj⟩ }
  let Xh : Finset (↑S) := (Finset.univ : Finset (↑S)).filter (fun x => x.val ∈ A)
  let Yh : Finset (↑S) := (Finset.univ : Finset (↑S)).filter (fun x => x.val ∈ B)
  have hXh_card : Xh.card = A.card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro a _ b _ h; exact Subtype.ext h
    · intro a ha; exact ⟨⟨a, Finset.mem_union_left B ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
  have hYh_card : Yh.card = B.card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro a _ b _ h; exact Subtype.ext h
    · intro b hb; exact ⟨⟨b, Finset.mem_union_right A hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  let Bip : GraphLib.Bipartition H :=
    { X := Xh
      Y := Yh
      hdisj := Finset.disjoint_left.mpr (fun x hx hy =>
        Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
      hcover := by
        ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Xh, Yh, Finset.mem_filter, true_and]
        exact Finset.mem_union.mp x.2
      hedge := fun u v ⟨_, hside⟩ => by
        rcases hside with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
        · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩⟩
        · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA⟩⟩ }
  have hdegX : ∀ x ∈ Bip.X, (Bip.Y.card + 1) / 2 + 1 ≤ H.degree x := by
    intro x hx
    have hxA : x.val ∈ A := (Finset.mem_filter.mp hx).2
    rw [← H.card_neighborFinset_eq_degree, show Bip.Y.card = B.card from hYh_card]
    have hcard_nb : (B.filter (G.Adj x.val)).card ≤ (H.neighborFinset x).card := by
      refine Finset.card_le_card_of_injOn (fun b => if hb : b ∈ B then ⟨b, Finset.mem_union_right A hb⟩ else x) ?_ ?_
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_filter] at hb
        simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, hb.1, ↓reduceDIte]
        exact ⟨hb.2, Or.inl ⟨hxA, hb.1⟩⟩
      · intro b1 hb1 b2 hb2 heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hb1 hb2
        simp only [hb1.1, hb2.1, ↓reduceDIte] at heq
        exact congrArg Subtype.val heq
    exact le_trans (hdegA x.val hxA) hcard_nb
  have hdegY : ∀ y ∈ Bip.Y, (Bip.X.card + 1) / 2 + 1 ≤ H.degree y := by
    intro y hy
    have hyB : y.val ∈ B := (Finset.mem_filter.mp hy).2
    rw [← H.card_neighborFinset_eq_degree, show Bip.X.card = A.card from hXh_card]
    have hcard_nb : (A.filter (G.Adj y.val)).card ≤ (H.neighborFinset y).card := by
      refine Finset.card_le_card_of_injOn (fun a => if ha : a ∈ A then ⟨a, Finset.mem_union_left B ha⟩ else y) ?_ ?_
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter] at ha
        simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, ha.1, ↓reduceDIte]
        exact ⟨ha.2, Or.inr ⟨hyB, ha.1⟩⟩
      · intro a1 ha1 a2 ha2 heq
        simp only [Finset.mem_coe, Finset.mem_filter] at ha1 ha2
        simp only [ha1.1, ha2.1, ↓reduceDIte] at heq
        exact congrArg Subtype.val heq
    exact le_trans (hdegB y.val hyB) hcard_nb
  have hdfly := GraphLib.asym_dfly_bipanconnected Bip (by rw [show Bip.X.card = A.card from hXh_card]; omega)
    (by rw [show Bip.X.card = A.card from hXh_card, show Bip.Y.card = B.card from hYh_card]; exact hAB)
    hdegX hdegY
  -- Helper: extract an SPath in G staying inside S from GraphLib.HasPath H u v l
  have hpath_S : ∀ {u v : ↑S} {l : ℕ}, GraphLib.HasPath H u v l →
      ∃ Q : SPath G, Q.fst = u.val ∧ Q.lst = v.val ∧ Q.vs.length = l + 1 ∧ ∀ x ∈ Q.vs, x ∈ S := by
    intro u v l ⟨p, hp, hlen⟩
    let vs := p.support.map Subtype.val
    have hne : vs ≠ [] := by intro h; have hl := congrArg List.length h; simp [vs] at hl
    have hnd : vs.Nodup := hp.support_nodup.map Subtype.val_injective
    have hch : vs.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [vs, List.length_map] at hi
      simp only [vs, List.getElem_map]
      exact ((List.isChain_iff_getElem.mp p.isChain_adj_support) i hi).1
    refine ⟨⟨vs, hne, hnd, hch⟩, ?_, ?_, ?_, ?_⟩
    · rw [SPath.fst, List.head_eq_getElem_zero]
      simp only [vs, List.getElem_map]
      rw [← List.head_eq_getElem_zero (SimpleGraph.Walk.support_ne_nil p), SimpleGraph.Walk.head_support]
    · rw [SPath.lst, List.getLast_eq_getElem]
      simp only [vs, List.length_map, List.getElem_map]
      rw [← List.getLast_eq_getElem (SimpleGraph.Walk.support_ne_nil p), SimpleGraph.Walk.getLast_support]
    · simp [vs, SimpleGraph.Walk.length_support, hlen]
    · intro x hx; simp only [vs, List.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; exact y.2
  -- Step 2: Key kill lemma: NO internally-S-disjoint simple path of WRONG parity exists!
  let col : Fin m → Bool := fun v => decide (v ∈ A)
  have hno_wrong : ∀ (P : SPath G),
      P.fst ∈ S → P.lst ∈ S → P.fst ≠ P.lst →
      (∀ x ∈ P.vs.tail.dropLast, x ∉ S) →
      ((col P.fst = col P.lst ∧ (P.vs.length - 1) % 2 = 1) ∨
       (col P.fst ≠ col P.lst ∧ (P.vs.length - 1) % 2 = 0)) → False := by
    intro P hPf hPl hPne hPint hwrong
    have hPlen2 : 2 ≤ P.vs.length := by
      cases hPv : P.vs with
      | nil => exact absurd hPv P.ne_nil
      | cons a t =>
        cases t with
        | nil => exfalso; apply hPne; simp [SPath.fst, SPath.lst, hPv]
        | cons b t' => simp
    let ell := P.vs.length - 1
    have hell_pos : 1 ≤ ell := by omega
    -- Choose AsymDFLY return path Q from P.lst to P.fst of length lH so ell + lH >= 2*k + 1 is ODD!
    have hexQ : ∃ Q : SPath G, Q.fst = P.lst ∧ Q.lst = P.fst ∧
        2 * k + 1 ≤ ell + (Q.vs.length - 1) ∧ Odd (ell + (Q.vs.length - 1)) ∧
        (∀ x ∈ Q.vs, x ∈ S) := by
      let uS : ↑S := ⟨P.lst, hPl⟩
      let vS : ↑S := ⟨P.fst, hPf⟩
      have huvS : uS ≠ vS := fun h => hPne (congrArg Subtype.val h).symm
      rcases hwrong with ⟨hsame, hodd_e⟩ | ⟨hdiff, hev_e⟩
      · -- Same side (both in A or both in B) and ell is ODD: pick even lH ∈ [2, 2*k]
        let lH := if ell ≤ 2 * k - 1 then 2 * k + 1 - ell else 2
        have hlH_lo : 2 ≤ lH := by dsimp only [lH]; split_ifs <;> omega
        have hlH_hi : lH ≤ 2 * k := by dsimp only [lH]; split_ifs <;> omega
        have hlH_ev : lH % 2 = 0 := by dsimp only [lH]; split_ifs <;> omega
        have htot_ge : 2 * k + 1 ≤ ell + lH := by dsimp only [lH]; split_ifs <;> omega
        have htot_odd : Odd (ell + lH) := ⟨(ell + lH - 1) / 2, by omega⟩
        have hHas : GraphLib.HasPath H uS vS lH := by
          by_cases huA : P.lst ∈ A
          · have hvA : P.fst ∈ A := by
              have hc1 : col P.lst = true := by simp [col, huA]
              have hc2 : col P.fst = true := hsame.trans hc1
              simpa [col] using hc2
            exact hdfly.1 uS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩)
              vS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA⟩) huvS lH hlH_lo
              (by rw [show Bip.X.card = A.card from hXh_card]; omega) hlH_ev
          · have huB : P.lst ∈ B := (Finset.mem_union.mp hPl).resolve_left huA
            have hvB : P.fst ∈ B := by
              have hc1 : col P.lst = false := by simp [col, huA]
              have hc2 : col P.fst = false := hsame.trans hc1
              have hvnotA : P.fst ∉ A := by simpa [col] using hc2
              exact (Finset.mem_union.mp hPf).resolve_left hvnotA
            exact hdfly.2.2.2 uS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩)
              vS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩) huvS lH hlH_lo
              (by rw [show Bip.X.card = A.card from hXh_card, show Bip.Y.card = B.card from hYh_card]; omega) hlH_ev
        obtain ⟨Q, hQf, hQl, hQlen, hQS⟩ := hpath_S hHas
        exact ⟨Q, hQf, hQl, by omega, by rwa [show Q.vs.length - 1 = lH by omega], hQS⟩
      · -- Opposite sides and ell is EVEN (so ell >= 2): pick odd lH ∈ [3, 2*k + 1]
        have hell_ge2 : 2 ≤ ell := by omega
        let lH := if ell ≤ 2 * k - 2 then 2 * k + 1 - ell else 3
        have hlH_lo : 3 ≤ lH := by dsimp only [lH]; split_ifs <;> omega
        have hlH_hi : lH ≤ 2 * k + 1 := by dsimp only [lH]; split_ifs <;> omega
        have hlH_odd : lH % 2 = 1 := by dsimp only [lH]; split_ifs <;> omega
        have htot_ge : 2 * k + 1 ≤ ell + lH := by dsimp only [lH]; split_ifs <;> omega
        have htot_odd : Odd (ell + lH) := ⟨(ell + lH - 1) / 2, by omega⟩
        have hHas : GraphLib.HasPath H uS vS lH := by
          by_cases huA : P.lst ∈ A
          · have hvB : P.fst ∈ B := by
              have hc1 : col P.lst = true := by simp [col, huA]
              have hc2 : col P.fst = false := by
                cases h : col P.fst; rfl; exact absurd (h.trans hc1.symm) hdiff
              exact (Finset.mem_union.mp hPf).resolve_left (by simpa [col] using hc2)
            exact hdfly.2.1 uS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩)
              vS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩) lH hlH_lo
              (by rw [show Bip.X.card = A.card from hXh_card]; omega) hlH_odd
          · have huB : P.lst ∈ B := (Finset.mem_union.mp hPl).resolve_left huA
            have hvA : P.fst ∈ A := by
              have hc1 : col P.lst = false := by simp [col, huA]
              have hc2 : col P.fst = true := by
                cases h : col P.fst; exact absurd (h.trans hc1.symm) hdiff; rfl
              simpa [col] using hc2
            exact hdfly.2.2.1 uS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩)
              vS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA⟩) lH hlH_lo
              (by rw [show Bip.X.card = A.card from hXh_card]; omega) hlH_odd
        obtain ⟨Q, hQf, hQl, hQlen, hQS⟩ := hpath_S hHas
        exact ⟨Q, hQf, hQl, by omega, by rwa [show Q.vs.length - 1 = lH by omega], hQS⟩
    obtain ⟨Q, hQf, hQl, htot_ge, htot_odd, hQS⟩ := hexQ
    have hQlen2 : 2 ≤ Q.vs.length := by
      cases hQv : Q.vs with
      | nil => exact absurd hQv Q.ne_nil
      | cons a t =>
        cases t with
        | nil => exfalso; apply hPne; simp [SPath.fst, SPath.lst, hQv] at hQf hQl; exact hQl.symm.trans hQf
        | cons b t' => simp
    -- Combine P.vs.dropLast ++ Q.vs.dropLast into a simple odd cycle of length ell + (Q.vs.length - 1)!
    let vs := P.vs.dropLast ++ Q.vs.dropLast
    have hvs_len : vs.length = ell + (Q.vs.length - 1) := by
      simp [vs, List.length_append, List.length_dropLast, ell]
    have hvs_nd : vs.Nodup := by
      rw [List.nodup_append]
      refine ⟨P.nodup.sublist (List.dropLast_sublist _), Q.nodup.sublist (List.dropLast_sublist _), ?_⟩
      intro a ha b hb hab; subst hab
      have haS : a ∈ S := hQS a (List.mem_of_mem_dropLast hb)
      -- Since a ∈ P.vs.dropLast and a ∈ S, a must be P.fst (all internal vertices of P are ∉ S!)
      have ha_fst : a = P.fst := by
        cases hPv : P.vs with
        | nil => exact absurd hPv P.ne_nil
        | cons p0 pt =>
          have hdl : P.vs.dropLast = p0 :: pt.dropLast := by
            have hpt : pt ≠ [] := by intro h; simp [hPv, h] at hPlen2
            rw [hPv, List.dropLast_cons_of_ne_nil hpt]
          rw [hdl, List.mem_cons] at ha
          rcases ha with rfl | htail
          · simp [SPath.fst, hPv]
          · exfalso; exact hPint a (by simpa [hPv] using htail) haS
      -- But a = P.fst = Q.lst, impossible since a ∈ Q.vs.dropLast and Q.nodup!
      rw [ha_fst, ← hQl] at hb
      obtain ⟨j, hj, hbj⟩ := List.getElem_of_mem hb
      simp only [List.length_dropLast] at hj
      have hj' : j < Q.vs.dropLast.length := by simp; omega
      have h1 : Q.vs[j] = Q.vs[Q.vs.length - 1] := by
        rw [← List.getElem_dropLast hj', hbj, SPath.lst, List.getLast_eq_getElem]
      have := (List.Nodup.getElem_inj_iff Q.nodup).mp h1; omega
    have hPdl_ne : P.vs.dropLast ≠ [] := by intro h; have := congrArg List.length h; simp [List.length_dropLast] at this; omega
    have hQdl_ne : Q.vs.dropLast ≠ [] := by intro h; have := congrArg List.length h; simp [List.length_dropLast] at this; omega
    have hvs_ch : vs.IsChain G.Adj := by
      dsimp only [vs]
      apply isChain_append P.vs.dropLast Q.vs.dropLast
        (by rw [List.dropLast_eq_take]; exact isChain_take P.chain _)
        (by rw [List.dropLast_eq_take]; exact isChain_take Q.chain _)
      intro _ _
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
      simp only [List.length_dropLast, List.getElem_dropLast]
      have hQ0 : Q.vs[0] = P.vs[P.vs.length - 1] := by
        rw [← List.head_eq_getElem_zero Q.ne_nil, show Q.vs.head Q.ne_nil = Q.fst from rfl, hQf,
            SPath.lst, List.getLast_eq_getElem]
      rw [hQ0]
      have hstep := List.isChain_iff_getElem.mp P.chain (P.vs.length - 2) (by omega)
      convert hstep using 2 <;> omega
    have hvs_wrap : G.Adj vs[vs.length - 1] vs[0] := by
      have h1 : vs[vs.length - 1] = Q.vs[Q.vs.length - 2] := by
        have hvsl : (P.vs.dropLast ++ Q.vs.dropLast).length = ell + (Q.vs.length - 1) := hvs_len
        simp only [vs]
        rw [List.getElem_append_right (by simp [List.length_dropLast]; omega)]
        simp only [List.getElem_dropLast, List.length_dropLast]; congr 1; omega
      have h2 : vs[0] = Q.vs[Q.vs.length - 1] := by
        simp only [vs]
        rw [List.getElem_append_left (by simp [List.length_dropLast]; omega)]
        simp only [List.getElem_dropLast]
        rw [← List.head_eq_getElem_zero P.ne_nil, show P.vs.head P.ne_nil = P.fst from rfl, ← hQl,
            SPath.lst, List.getLast_eq_getElem]
      rw [h1, h2]
      have hstep := List.isChain_iff_getElem.mp Q.chain (Q.vs.length - 2) (by omega)
      convert hstep using 2; omega
    have hcyc := cycleGraph_of_nodup_list vs (by omega) hvs_nd hvs_ch hvs_wrap
    rw [hvs_len] at hcyc
    exact hno (ell + (Q.vs.length - 1)) htot_ge htot_odd hcyc
  -- Helper: if TWO internally-S-disjoint simple paths P1, P2 between the SAME endpoints s1 ≠ s2 ∈ S
  -- have opposite parities, one of them contradicts hno_wrong!
  have hkill_pair : ∀ (P1 P2 : SPath G),
      P1.fst ∈ S → P1.lst ∈ S → P1.fst ≠ P1.lst →
      P2.fst = P1.fst → P2.lst = P1.lst →
      (∀ x ∈ P1.vs.tail.dropLast, x ∉ S) → (∀ x ∈ P2.vs.tail.dropLast, x ∉ S) →
      Odd ((P1.vs.length - 1) + (P2.vs.length - 1)) → False := by
    intro P1 P2 h1f h1l hne h2f h2l h1int h2int hodd_sum
    rcases hodd_sum with ⟨t, ht⟩
    by_cases hsame : col P1.fst = col P1.lst
    · by_cases h1o : (P1.vs.length - 1) % 2 = 1
      · exact hno_wrong P1 h1f h1l hne h1int (Or.inl ⟨hsame, h1o⟩)
      · exact hno_wrong P2 (h2f ▸ h1f) (h2l ▸ h1l) (by rwa [h2f, h2l]) h2int (Or.inl ⟨by rwa [h2f, h2l], by omega⟩)
    · by_cases h1e : (P1.vs.length - 1) % 2 = 0
      · exact hno_wrong P1 h1f h1l hne h1int (Or.inr ⟨hsame, h1e⟩)
      · exact hno_wrong P2 (h2f ▸ h1f) (h2l ▸ h1l) (by rwa [h2f, h2l]) h2int (Or.inr ⟨by rwa [h2f, h2l], by omega⟩)
  -- Step 3: Extract an explicit simple odd cycle C from h2conn + hnb!
  have hconn : G.Connected := by
    have hm3 : 3 ≤ m := by omega
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun u v => ?_⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl u
    · have hlt : ({u, v} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
        have := Finset.card_le_two (a := u) (b := v); rw [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      obtain ⟨p⟩ := (h2conn w).preconnected ⟨u, Ne.symm hw.1⟩ ⟨v, Ne.symm hw.2⟩
      exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩
  obtain ⟨C0, hC0_ge, hC0_odd, hC0_nd, hC0_ch, hC0_wrap⟩ := exists_odd_cycle_of_not_bipartite hconn hnb
  exact odd_cycle_cases_kill (by omega) h2conn S (by omega) col hno_wrong hkill_pair C0 hC0_ge hC0_odd hC0_nd hC0_ch hC0_wrap

end OddNoDFLYCore

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro n m hn hodd hm_lo _hm_hi G _ h2conn hnb hno A B hdisj hA_lo hAB hdegA hdegB
  exact OddNoDFLYCore.no_asym_dfly_core_of_twoConn_nonbip hn hodd hm_lo G h2conn hnb hno A B hdisj hA_lo hAB hdegA hdegB
