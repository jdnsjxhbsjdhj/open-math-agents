import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

/-!
# Proof `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2`

Proves the Williamson panconnected cross-edge oracle (`williamson_cross_edge_bound_cap`,
`will_sym_1shift_bound`, `will_L19_tge5`) from `DiracBondy`, `Williamson`, and `OddWillCross`.
-/


/-!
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

/-! ### Section 1: Fin Arithmetic, Cycle and Path Bridges -/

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

/-! ### Section 2: Reversal Helpers -/

/-- Reverse a suffix `[k, n-1]` of `Fin n`: fixes `j < k` and maps `j >= k` to `n - 1 + k - j`. -/
def revSuffix (n k : ℕ) (_hk : k ≤ n) (j : Fin n) : Fin n :=
  if _h : j.val < k then j
  else ⟨n - 1 + k - j.val, by omega⟩

theorem revSuffix_involutive (n k : ℕ) (hk : k ≤ n) (j : Fin n) :
    revSuffix n k hk (revSuffix n k hk j) = j := by
  have hj := j.isLt
  unfold revSuffix
  by_cases h1 : j.val < k
  · rw [dif_pos h1, dif_pos h1]
  · rw [dif_neg h1]
    have h2 : ¬ (n - 1 + k - j.val < k) := by omega
    rw [dif_neg h2]
    apply Fin.ext; dsimp; omega

theorem revSuffix_injective (n k : ℕ) (hk : k ≤ n) :
    Function.Injective (revSuffix n k hk) :=
  Function.Involutive.injective (revSuffix_involutive n k hk)

/-- Reverse an interior segment `[a, b]` of `Fin n` (`a <= b < n`). -/
def revSeg (n a b : ℕ) (_hab : a ≤ b) (hb : b < n) (j : Fin n) : Fin n :=
  if _h : a ≤ j.val ∧ j.val ≤ b then ⟨a + b - j.val, by omega⟩
  else j

theorem revSeg_involutive (n a b : ℕ) (hab : a ≤ b) (hb : b < n) (j : Fin n) :
    revSeg n a b hab hb (revSeg n a b hab hb j) = j := by
  unfold revSeg
  by_cases h1 : a ≤ j.val ∧ j.val ≤ b
  · rw [dif_pos h1]
    have h2 : a ≤ a + b - j.val ∧ a + b - j.val ≤ b := by omega
    rw [dif_pos h2]
    apply Fin.ext; dsimp; omega
  · rw [dif_neg h1, dif_neg h1]

theorem revSeg_injective (n a b : ℕ) (hab : a ≤ b) (hb : b < n) :
    Function.Injective (revSeg n a b hab hb) :=
  Function.Involutive.injective (revSeg_involutive n a b hab hb)

/-! ### Section 3: Ore Theorem (1960) and Dirac Theorem (1952) -/

/-- Core Ore closure step: if `G` has a Hamiltonian path from `g 0` to `g (n-1)` with
`d(g 0) + d(g (n-1)) >= n`, then `cycleGraph n ⊑ G`. -/
theorem cycleGraph_of_hamPath_ore {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} [NeZero n] (hcard : Fintype.card V = n) (hn : 3 ≤ n)
    (g : Fin n → V) (hginj : Function.Injective g)
    (hpath : ∀ i : Fin (n - 1), G.Adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩))
    (hore : n ≤ G.degree (g ⟨0, by omega⟩) + G.degree (g ⟨n - 1, by omega⟩)) :
    cycleGraph n ⊑ G := by
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by simp [hcard]⟩
  let e : Fin n ≃ V := Equiv.ofBijective g hbij
  let A : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun i => G.Adj (g ⟨0, by omega⟩) (g ⟨i.val + 1, by omega⟩))
  let B : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun i => G.Adj (g ⟨n - 1, by omega⟩) (g ⟨i.val, by omega⟩))
  have hAcard : A.card = G.degree (g ⟨0, by omega⟩) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun i _ => g ⟨i.val + 1, by omega⟩)
    · intro i hi
      exact (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2
    · intro a _ b _ h
      have h1 := Fin.mk.inj (hginj h)
      exact Fin.ext (by omega)
    · intro x hx
      have hadj : G.Adj (g ⟨0, by omega⟩) x := (SimpleGraph.mem_neighborFinset G _ _).mp hx
      let j := e.symm x
      have hj_lt := j.isLt
      have hj : g j = x := e.apply_symm_apply x
      have hj0 : 0 < j.val := by
        by_contra h0
        have hj_eq : j = ⟨0, by omega⟩ := Fin.ext (by (try dsimp); omega)
        rw [← hj, hj_eq] at hadj
        exact G.ne_of_adj hadj rfl
      refine ⟨⟨j.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hjeq : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by (try dsimp); omega)
        rw [hjeq, hj]; exact hadj
      · have hjeq : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by (try dsimp); omega)
        rw [hjeq, hj]
  have hBcard : B.card = G.degree (g ⟨n - 1, by omega⟩) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun i _ => g ⟨i.val, by omega⟩)
    · intro i hi
      exact (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2
    · intro a _ b _ h
      exact Fin.ext (Fin.mk.inj (hginj h))
    · intro x hx
      have hadj : G.Adj (g ⟨n - 1, by omega⟩) x := (SimpleGraph.mem_neighborFinset G _ _).mp hx
      let j := e.symm x
      have hj_lt := j.isLt
      have hj : g j = x := e.apply_symm_apply x
      have hjn : j.val < n - 1 := by
        by_contra hge
        have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by (try dsimp); omega)
        rw [← hj, hj_eq] at hadj
        exact G.ne_of_adj hadj rfl
      refine ⟨⟨j.val, hjn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hjeq : (⟨j.val, by omega⟩ : Fin n) = j := Fin.ext rfl
        rw [hjeq, hj]; exact hadj
      · have hjeq : (⟨j.val, by omega⟩ : Fin n) = j := Fin.ext rfl
        rw [hjeq, hj]
  have hinter : (A ∩ B).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hsum : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
    have hle : (A ∪ B).card ≤ n - 1 := by
      calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_le_univ _
        _ = n - 1 := by simp
    omega
  obtain ⟨k, hk⟩ := hinter
  rw [Finset.mem_inter] at hk
  have hk_lt := k.isLt
  have hkA : G.Adj (g ⟨0, by omega⟩) (g ⟨k.val + 1, by omega⟩) := (Finset.mem_filter.mp hk.1).2
  have hkB : G.Adj (g ⟨n - 1, by omega⟩) (g ⟨k.val, by omega⟩) := (Finset.mem_filter.mp hk.2).2
  have hk1 : k.val + 1 ≤ n := by omega
  let f : Fin n → V := fun j => g (revSuffix n (k.val + 1) hk1 j)
  apply cycleGraph_of_fin_adj hn f (hginj.comp (revSuffix_injective n (k.val + 1) hk1))
  intro j
  have hj_lt := j.isLt
  have hmod := fin_val_add_one (by omega : 2 ≤ n) j
  dsimp only [f]
  by_cases hj1 : j.val < k.val
  · have h1 : revSuffix n (k.val + 1) hk1 j = ⟨j.val, by omega⟩ := by
      unfold revSuffix; rw [dif_pos (by omega)]
    have h2 : revSuffix n (k.val + 1) hk1 (j + 1) = ⟨j.val + 1, by omega⟩ := by
      unfold revSuffix
      have hj1v : (j + 1).val = j.val + 1 := by rw [hmod, if_pos (by omega)]
      rw [dif_pos (by omega)]
      exact Fin.ext hj1v
    rw [h1, h2]
    exact hpath ⟨j.val, by omega⟩
  · by_cases hj2 : j.val = k.val
    · have h1 : revSuffix n (k.val + 1) hk1 j = ⟨k.val, by omega⟩ := by
        unfold revSuffix; rw [dif_pos (by omega)]; exact Fin.ext hj2
      have h2 : revSuffix n (k.val + 1) hk1 (j + 1) = ⟨n - 1, by omega⟩ := by
        unfold revSuffix
        have hj1v : (j + 1).val = k.val + 1 := by rw [hmod, if_pos (by omega)]; omega
        rw [dif_neg (by omega)]
        apply Fin.ext; dsimp; omega
      rw [h1, h2]
      exact hkB.symm
    · by_cases hj3 : j.val + 1 < n
      · have h1 : revSuffix n (k.val + 1) hk1 j = ⟨n - 1 + (k.val + 1) - j.val, by omega⟩ := by
          unfold revSuffix; rw [dif_neg (by omega)]
        have h2 : revSuffix n (k.val + 1) hk1 (j + 1) = ⟨n - 1 + (k.val + 1) - (j.val + 1), by omega⟩ := by
          unfold revSuffix
          have hj1v : (j + 1).val = j.val + 1 := by rw [hmod, if_pos hj3]
          rw [dif_neg (by omega)]
          apply Fin.ext; dsimp; omega
        rw [h1, h2]
        have hidx : n - 1 + (k.val + 1) - (j.val + 1) < n - 1 := by omega
        have heq1 : (⟨n - 1 + (k.val + 1) - j.val, by omega⟩ : Fin n) =
            ⟨(n - 1 + (k.val + 1) - (j.val + 1)) + 1, by omega⟩ := Fin.ext (by (try dsimp); omega)
        rw [heq1]
        exact (hpath ⟨n - 1 + (k.val + 1) - (j.val + 1), hidx⟩).symm
      · have hjn : j.val = n - 1 := by omega
        have h1 : revSuffix n (k.val + 1) hk1 j = ⟨k.val + 1, by omega⟩ := by
          unfold revSuffix; rw [dif_neg (by omega)]
          apply Fin.ext; dsimp; omega
        have h2 : revSuffix n (k.val + 1) hk1 (j + 1) = ⟨0, by omega⟩ := by
          unfold revSuffix
          have hj1v : (j + 1).val = 0 := by rw [hmod, if_neg hj3]
          rw [dif_pos (by omega)]
          exact Fin.ext hj1v
        rw [h1, h2]
        exact hkA.symm

/-- Ore theorem (1960): if `n >= 3` and every non-adjacent pair has degree sum `>= n`,
then `G` contains a Hamiltonian cycle `cycleGraph n ⊑ G`. -/
theorem ore_hamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V)
    (hore : ∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    cycleGraph (Fintype.card V) ⊑ G := by
  classical
  obtain ⟨n, hcard⟩ : ∃ n, Fintype.card V = n := ⟨Fintype.card V, rfl⟩
  rw [hcard] at hn hore ⊢
  have : NeZero n := ⟨by omega⟩
  suffices h : ∀ m : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (⊤ : SimpleGraph V).edgeFinset.card - H.edgeFinset.card ≤ m →
      (∀ u v : V, u ≠ v → ¬ H.Adj u v → n ≤ H.degree u + H.degree v) →
      cycleGraph n ⊑ H by
    exact h ((⊤ : SimpleGraph V).edgeFinset.card - G.edgeFinset.card) G le_rfl hore
  intro m
  induction m with
  | zero =>
    intro H _ hmiss _
    have hsub : H.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeFinset, mem_edgeSet] at he ⊢
        exact H.ne_of_adj he
    have heq : H.edgeFinset = (⊤ : SimpleGraph V).edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have htop : H = ⊤ := by
      ext u v
      have := Finset.ext_iff.mp heq s(u, v)
      simpa [mem_edgeFinset, mem_edgeSet] using this
    rw [htop]
    let e : Fin n ≃ V := (Fintype.equivFinOfCardEq hcard).symm
    apply cycleGraph_of_fin_adj hn e e.injective
    intro i
    have hi := i.isLt
    simp only [top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    intro h1
    have hval := congrArg Fin.val h1
    rw [fin_val_add_one (by omega : 2 ≤ n)] at hval
    split_ifs at hval <;> omega
  | succ m ih =>
    intro H _ hmiss hHore
    by_cases hall : ∀ u v : V, u ≠ v → H.Adj u v
    · have hedg : H.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [mem_edgeFinset, mem_edgeSet, top_adj]
          exact ⟨fun h => H.ne_of_adj h, hall x y⟩
      exact ih H (by rw [hedg]; omega) hHore
    · push Not at hall
      obtain ⟨u, v, hne, hnuv⟩ := hall
      let H' := addEdge H u v
      have hcard' : H'.edgeFinset.card = H.edgeFinset.card + 1 :=
        card_edgeFinset_addEdge H hne hnuv
      have hle_top : H'.edgeFinset.card ≤ (⊤ : SimpleGraph V).edgeFinset.card := by
        apply Finset.card_le_card
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeFinset, mem_edgeSet] at he ⊢
          exact H'.ne_of_adj he
      have hmiss' : (⊤ : SimpleGraph V).edgeFinset.card - H'.edgeFinset.card ≤ m := by omega
      have hHore' : ∀ x y : V, x ≠ y → ¬ H'.Adj x y → n ≤ H'.degree x + H'.degree y := by
        intro x y hxy hnxy
        have hnxyH : ¬ H.Adj x y := fun h => hnxy ((le_addEdge H u v) h)
        have h1 : H.degree x ≤ H'.degree x := degree_le_addEdge H u v x
        have h2 : H.degree y ≤ H'.degree y := degree_le_addEdge H u v y
        have := hHore x y hxy hnxyH
        omega
      have hc' : cycleGraph n ⊑ H' := ih H' hmiss' hHore'
      obtain ⟨f, hfinj, hfadj⟩ := exists_fin_adj_of_cycleGraph hn hc'
      by_cases huses : ∀ i : Fin n, H.Adj (f i) (f (i + 1))
      · exact cycleGraph_of_fin_adj hn f hfinj huses
      · push Not at huses
        obtain ⟨i₀, hi₀⟩ := huses
        have hfi₀ := hfadj i₀
        rw [adj_addEdge] at hfi₀
        rcases hfi₀ with hH | ⟨huv, _⟩
        · exact absurd hH hi₀
        let g : Fin n → V := fun j => f (j + (i₀ + 1))
        have hginj : Function.Injective g := fun a b hab => add_right_cancel (hfinj hab)
        have hpath : ∀ j : Fin (n - 1),
            H.Adj (g ⟨j.val, by omega⟩) (g ⟨j.val + 1, by omega⟩) := by
          intro j
          have hj_lt := j.isLt
          have hstep : (⟨j.val + 1, by omega⟩ : Fin n) = ⟨j.val, by omega⟩ + 1 :=
            (fin_mk_add_one (by omega : 2 ≤ n) (by omega)).symm
          have hne_i0 : (⟨j.val, by omega⟩ : Fin n) + (i₀ + 1) ≠ i₀ := by
            intro heq
            have h1 : (⟨j.val, by omega⟩ : Fin n) + 1 = 0 := by
              have : (⟨j.val, by omega⟩ : Fin n) + 1 + i₀ = 0 + i₀ := by
                calc (⟨j.val, by omega⟩ : Fin n) + 1 + i₀
                    = (⟨j.val, by omega⟩ : Fin n) + (i₀ + 1) := by abel
                  _ = i₀ := heq
                  _ = 0 + i₀ := by abel
              exact add_right_cancel this
            rw [← hstep] at h1
            have := congrArg Fin.val h1
            simp at this
          have hfi := hfadj ((⟨j.val, by omega⟩ : Fin n) + (i₀ + 1))
          have hshift : (⟨j.val, by omega⟩ : Fin n) + (i₀ + 1) + 1 =
              (⟨j.val + 1, by omega⟩ : Fin n) + (i₀ + 1) := by
            rw [hstep]; abel
          rw [hshift] at hfi
          rw [adj_addEdge] at hfi
          rcases hfi with hH | ⟨huv2, _⟩
          · exact hH
          · exfalso
            have hne_swap : ¬ ((⟨j.val, by omega⟩ : Fin n) + (i₀ + 1) = i₀ + 1 ∧
                (⟨j.val + 1, by omega⟩ : Fin n) + (i₀ + 1) = i₀) := by
              rintro ⟨h1, h2⟩
              have hj0 : (⟨j.val, by omega⟩ : Fin n) = 0 :=
                add_right_cancel (h1.trans (zero_add (i₀ + 1)).symm)
              have hjv : j.val = 0 := congrArg Fin.val hj0
              have h3 : (⟨j.val + 1, by omega⟩ : Fin n) + 1 = 0 := by
                have : (⟨j.val + 1, by omega⟩ : Fin n) + 1 + i₀ = 0 + i₀ := by
                  calc (⟨j.val + 1, by omega⟩ : Fin n) + 1 + i₀
                      = (⟨j.val + 1, by omega⟩ : Fin n) + (i₀ + 1) := by abel
                    _ = i₀ := h2
                    _ = 0 + i₀ := by abel
                exact add_right_cancel this
              have hval := congrArg Fin.val h3
              rw [fin_val_add_one (by omega : 2 ≤ n)] at hval
              dsimp at hval; rw [if_pos (by omega)] at hval; omega
            rcases huv with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases huv2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
            · exact hne_i0 (hfinj (hu2.trans hu1.symm))
            · exact hne_swap ⟨hfinj (hu2.trans hv1.symm), hfinj (hv2.trans hu1.symm)⟩
            · exact hne_swap ⟨hfinj (hu2.trans hv1.symm), hfinj (hv2.trans hu1.symm)⟩
            · exact hne_i0 (hfinj (hu2.trans hu1.symm))
        have hg0 : g ⟨0, by omega⟩ = f (i₀ + 1) := by simp [g]
        have hgn : g ⟨n - 1, by omega⟩ = f i₀ := by
          dsimp only [g]
          congr 1
          have h1 : (⟨n - 1, by omega⟩ : Fin n) + 1 = 0 := by
            apply Fin.ext
            rw [fin_val_add_one (by omega : 2 ≤ n)]; dsimp; rw [if_neg (by omega)]
          calc (⟨n - 1, by omega⟩ : Fin n) + (i₀ + 1)
              = ((⟨n - 1, by omega⟩ : Fin n) + 1) + i₀ := by abel
            _ = 0 + i₀ := by rw [h1]
            _ = i₀ := zero_add i₀
        have hore_uv : n ≤ H.degree (g ⟨0, by omega⟩) + H.degree (g ⟨n - 1, by omega⟩) := by
          rw [hg0, hgn]
          rcases huv with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
          · rw [hu1, hv1, add_comm]; exact hHore u v hne hnuv
          · rw [hu1, hv1]; exact hHore u v hne hnuv
        exact cycleGraph_of_hamPath_ore hcard hn g hginj hpath hore_uv

/-- Dirac theorem (1952): if `n >= 3` and every vertex has degree `>= n / 2` (`n <= 2 * deg`),
then `G` contains a Hamiltonian cycle `cycleGraph n ⊑ G`. -/
theorem dirac_hamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V)
    (hdirac : ∀ v : V, Fintype.card V ≤ 2 * G.degree v) :
    cycleGraph (Fintype.card V) ⊑ G := by
  apply ore_hamiltonian G hn
  intro u v _ _
  have hu := hdirac u
  have hv := hdirac v
  omega

/-! ### Section 4: Ore Hamilton-Connected Theorem (1963) -/

/-- Core Bondy-Chvatal `n+1`-closure step for Hamilton-connectivity. -/
theorem hamPath_of_addEdge_ore {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hcard : Fintype.card V = n) (hn : 3 ≤ n)
    {a b : V} (hore : n + 1 ≤ G.degree a + G.degree b)
    (g : Fin n → V) (hginj : Function.Injective g)
    (k : Fin (n - 1))
    (hga : g ⟨k.val, by omega⟩ = a) (hgb : g ⟨k.val + 1, by omega⟩ = b)
    (hpath : ∀ i : Fin (n - 1), i ≠ k →
      G.Adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩)) :
    HasPath G (g ⟨0, by omega⟩) (g ⟨n - 1, by omega⟩) (n - 1) := by
  have hk_lt := k.isLt
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by simp [hcard]⟩
  let A : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun i => G.Adj a (g ⟨i.val, by omega⟩))
  let B : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun i => G.Adj b (g ⟨i.val + 1, by omega⟩))
  have hknotA : k ∉ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hga]
    exact fun h => G.ne_of_adj h rfl
  have hknotB : k ∉ B := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hgb]
    exact fun h => G.ne_of_adj h rfl
  have hAcard : G.degree a ≤ A.card + 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (G.neighborFinset a).erase (g ⟨n - 1, by omega⟩) ⊆
        A.image (fun i => g ⟨i.val, by omega⟩) := by
      intro x hx
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
      obtain ⟨j, rfl⟩ := hbij.2 x
      have hj_lt := j.isLt
      have hjn : j.val < n - 1 := by
        by_contra hge
        apply hx.1
        congr 1; exact Fin.ext (by (try dsimp); omega)
      refine Finset.mem_image.mpr ⟨⟨j.val, hjn⟩, ?_, rfl⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx.2
    have h1 := Finset.card_le_card hsub
    have h2 : (A.image (fun i : Fin (n - 1) => g ⟨i.val, by omega⟩)).card ≤ A.card :=
      Finset.card_image_le
    have h3 : (G.neighborFinset a).card - 1 ≤ ((G.neighborFinset a).erase (g ⟨n - 1, by omega⟩)).card :=
      Finset.pred_card_le_card_erase
    omega
  have hBcard : G.degree b ≤ B.card + 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (G.neighborFinset b).erase (g ⟨0, by omega⟩) ⊆
        B.image (fun i => g ⟨i.val + 1, by omega⟩) := by
      intro x hx
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
      obtain ⟨j, rfl⟩ := hbij.2 x
      have hj_lt := j.isLt
      have hj0 : 0 < j.val := by
        by_contra h0
        apply hx.1
        congr 1; exact Fin.ext (by (try dsimp); omega)
      refine Finset.mem_image.mpr ⟨⟨j.val - 1, by omega⟩, ?_, by congr 1; exact Fin.ext (by (try dsimp); omega)⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by (try dsimp); omega)
      rw [heq]; exact hx.2
    have h1 := Finset.card_le_card hsub
    have h2 : (B.image (fun i : Fin (n - 1) => g ⟨i.val + 1, by omega⟩)).card ≤ B.card :=
      Finset.card_image_le
    have h3 : (G.neighborFinset b).card - 1 ≤ ((G.neighborFinset b).erase (g ⟨0, by omega⟩)).card :=
      Finset.pred_card_le_card_erase
    omega
  have hinter : (A ∩ B).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hsum : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
    have hsub : A ∪ B ⊆ Finset.univ.erase k := by
      intro x hx
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ x⟩
      rintro rfl
      rcases Finset.mem_union.mp hx with h | h
      · exact hknotA h
      · exact hknotB h
    have hle : (A ∪ B).card ≤ n - 2 := by
      calc (A ∪ B).card ≤ (Finset.univ.erase k).card := Finset.card_le_card hsub
        _ = n - 2 := by simp; omega
    omega
  obtain ⟨m, hm⟩ := hinter
  rw [Finset.mem_inter] at hm
  have hm_lt := m.isLt
  have hmA : G.Adj a (g ⟨m.val, by omega⟩) := (Finset.mem_filter.mp hm.1).2
  have hmB : G.Adj b (g ⟨m.val + 1, by omega⟩) := (Finset.mem_filter.mp hm.2).2
  have hmk : m ≠ k := fun h => hknotA (h ▸ hm.1)
  have hmk_val : m.val ≠ k.val := fun h => hmk (Fin.ext h)
  by_cases hlt : m.val < k.val
  · have hab : m.val + 1 ≤ k.val := by omega
    have hb : k.val < n := by omega
    let perm := revSeg n (m.val + 1) k.val hab hb
    let f : Fin (n - 1 + 1) → V := fun j => g (perm ⟨j.val, by omega⟩)
    have hfinj : Function.Injective f := fun x y hxy => by
      have h1 := revSeg_injective n (m.val + 1) k.val hab hb (hginj hxy)
      exact Fin.ext (Fin.mk.inj h1)
    have hf0 : f 0 = g ⟨0, by omega⟩ := by
      dsimp only [f, perm, revSeg]; rw [dif_neg (by simp)]; rfl
    have hflast : f (Fin.last (n - 1)) = g ⟨n - 1, by omega⟩ := by
      dsimp only [f, perm, revSeg]; rw [dif_neg (by simp [Fin.last]; omega)]; rfl
    rw [← hf0, ← hflast]
    apply hasPath_of_fin_adj f hfinj
    intro i
    have hi_lt := i.isLt
    dsimp only [f, perm]
    have hci : (⟨i.castSucc.val, by omega⟩ : Fin n) = ⟨i.val, by omega⟩ := rfl
    have hsi : (⟨i.succ.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := rfl
    rw [hci, hsi]
    by_cases hi1 : i.val < m.val
    · have h1 : revSeg n (m.val + 1) k.val hab hb ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
        unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
      have h2 : revSeg n (m.val + 1) k.val hab hb ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
        unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
      rw [h1, h2]
      exact hpath i (fun h => by have := congrArg Fin.val h; omega)
    · by_cases hi2 : i.val = m.val
      · have h1 : revSeg n (m.val + 1) k.val hab hb ⟨i.val, by omega⟩ = ⟨m.val, by omega⟩ := by
          unfold revSeg; rw [dif_neg (by (try dsimp); omega)]; exact Fin.ext hi2
        have h2 : revSeg n (m.val + 1) k.val hab hb ⟨i.val + 1, by omega⟩ = ⟨k.val, by omega⟩ := by
          unfold revSeg; rw [dif_pos (by (try dsimp); omega)]; apply Fin.ext; dsimp; omega
        rw [h1, h2, hga]
        exact hmA.symm
      · by_cases hi3 : i.val < k.val
        · have h1 : revSeg n (m.val + 1) k.val hab hb ⟨i.val, by omega⟩ =
              ⟨m.val + 1 + k.val - i.val, by omega⟩ := by
            unfold revSeg; rw [dif_pos (by (try dsimp); omega)]
          have h2 : revSeg n (m.val + 1) k.val hab hb ⟨i.val + 1, by omega⟩ =
              ⟨m.val + 1 + k.val - (i.val + 1), by omega⟩ := by
            unfold revSeg; rw [dif_pos (by (try dsimp); omega)]
          rw [h1, h2]
          set p := m.val + 1 + k.val - (i.val + 1)
          have hp_lt : p < n - 1 := by omega
          have hp_ne : (⟨p, hp_lt⟩ : Fin (n - 1)) ≠ k := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have heq1 : (⟨m.val + 1 + k.val - i.val, by omega⟩ : Fin n) = ⟨p + 1, by omega⟩ :=
            Fin.ext (by (try dsimp); omega)
          rw [heq1]
          exact (hpath ⟨p, hp_lt⟩ hp_ne).symm
        · by_cases hi4 : i.val = k.val
          · have h1 : revSeg n (m.val + 1) k.val hab hb ⟨i.val, by omega⟩ = ⟨m.val + 1, by omega⟩ := by
              unfold revSeg; rw [dif_pos (by (try dsimp); omega)]; apply Fin.ext; dsimp; omega
            have h2 : revSeg n (m.val + 1) k.val hab hb ⟨i.val + 1, by omega⟩ = ⟨k.val + 1, by omega⟩ := by
              unfold revSeg; rw [dif_neg (by (try dsimp); omega)]; exact Fin.ext (by (try dsimp); omega)
            rw [h1, h2, hgb]
            exact hmB.symm
          · have h1 : revSeg n (m.val + 1) k.val hab hb ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
              unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
            have h2 : revSeg n (m.val + 1) k.val hab hb ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
              unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
            rw [h1, h2]
            exact hpath i (fun h => by have := congrArg Fin.val h; omega)
  · have hab : k.val + 1 ≤ m.val := by omega
    have hb : m.val < n := by omega
    let perm := revSeg n (k.val + 1) m.val hab hb
    let f : Fin (n - 1 + 1) → V := fun j => g (perm ⟨j.val, by omega⟩)
    have hfinj : Function.Injective f := fun x y hxy => by
      have h1 := revSeg_injective n (k.val + 1) m.val hab hb (hginj hxy)
      exact Fin.ext (Fin.mk.inj h1)
    have hf0 : f 0 = g ⟨0, by omega⟩ := by
      dsimp only [f, perm, revSeg]; rw [dif_neg (by simp)]; rfl
    have hflast : f (Fin.last (n - 1)) = g ⟨n - 1, by omega⟩ := by
      dsimp only [f, perm, revSeg]; rw [dif_neg (by simp [Fin.last]; omega)]; rfl
    rw [← hf0, ← hflast]
    apply hasPath_of_fin_adj f hfinj
    intro i
    have hi_lt := i.isLt
    dsimp only [f, perm]
    have hci : (⟨i.castSucc.val, by omega⟩ : Fin n) = ⟨i.val, by omega⟩ := rfl
    have hsi : (⟨i.succ.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := rfl
    rw [hci, hsi]
    by_cases hi1 : i.val < k.val
    · have h1 : revSeg n (k.val + 1) m.val hab hb ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
        unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
      have h2 : revSeg n (k.val + 1) m.val hab hb ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
        unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
      rw [h1, h2]
      exact hpath i (fun h => by have := congrArg Fin.val h; omega)
    · by_cases hi2 : i.val = k.val
      · have h1 : revSeg n (k.val + 1) m.val hab hb ⟨i.val, by omega⟩ = ⟨k.val, by omega⟩ := by
          unfold revSeg; rw [dif_neg (by (try dsimp); omega)]; exact Fin.ext hi2
        have h2 : revSeg n (k.val + 1) m.val hab hb ⟨i.val + 1, by omega⟩ = ⟨m.val, by omega⟩ := by
          unfold revSeg; rw [dif_pos (by (try dsimp); omega)]; apply Fin.ext; dsimp; omega
        rw [h1, h2, hga]
        exact hmA
      · by_cases hi3 : i.val < m.val
        · have h1 : revSeg n (k.val + 1) m.val hab hb ⟨i.val, by omega⟩ =
              ⟨k.val + 1 + m.val - i.val, by omega⟩ := by
            unfold revSeg; rw [dif_pos (by (try dsimp); omega)]
          have h2 : revSeg n (k.val + 1) m.val hab hb ⟨i.val + 1, by omega⟩ =
              ⟨k.val + 1 + m.val - (i.val + 1), by omega⟩ := by
            unfold revSeg; rw [dif_pos (by (try dsimp); omega)]
          rw [h1, h2]
          set p := k.val + 1 + m.val - (i.val + 1)
          have hp_lt : p < n - 1 := by omega
          have hp_ne : (⟨p, hp_lt⟩ : Fin (n - 1)) ≠ k := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have heq1 : (⟨k.val + 1 + m.val - i.val, by omega⟩ : Fin n) = ⟨p + 1, by omega⟩ :=
            Fin.ext (by (try dsimp); omega)
          rw [heq1]
          exact (hpath ⟨p, hp_lt⟩ hp_ne).symm
        · by_cases hi4 : i.val = m.val
          · have h1 : revSeg n (k.val + 1) m.val hab hb ⟨i.val, by omega⟩ = ⟨k.val + 1, by omega⟩ := by
              unfold revSeg; rw [dif_pos (by (try dsimp); omega)]; apply Fin.ext; dsimp; omega
            have h2 : revSeg n (k.val + 1) m.val hab hb ⟨i.val + 1, by omega⟩ = ⟨m.val + 1, by omega⟩ := by
              unfold revSeg; rw [dif_neg (by (try dsimp); omega)]; exact Fin.ext (by (try dsimp); omega)
            rw [h1, h2, hgb]
            exact hmB
          · have h1 : revSeg n (k.val + 1) m.val hab hb ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
              unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
            have h2 : revSeg n (k.val + 1) m.val hab hb ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
              unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
            rw [h1, h2]
            exact hpath i (fun h => by have := congrArg Fin.val h; omega)

/-- Ore Hamilton-connected theorem (1963): if `n >= 3` and every non-adjacent pair has
degree sum `>= n + 1`, then every pair `u != v` is joined by a Hamiltonian path. -/
theorem ore_hamilton_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V)
    (hore : ∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V + 1 ≤ G.degree u + G.degree v) :
    ∀ u v : V, u ≠ v → HasPath G u v (Fintype.card V - 1) := by
  classical
  obtain ⟨n, hcard⟩ : ∃ n, Fintype.card V = n := ⟨Fintype.card V, rfl⟩
  rw [hcard] at hn hore ⊢
  suffices h : ∀ m : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (⊤ : SimpleGraph V).edgeFinset.card - H.edgeFinset.card ≤ m →
      (∀ x y : V, x ≠ y → ¬ H.Adj x y → n + 1 ≤ H.degree x + H.degree y) →
      ∀ u v : V, u ≠ v → HasPath H u v (n - 1) by
    exact h ((⊤ : SimpleGraph V).edgeFinset.card - G.edgeFinset.card) G le_rfl hore
  intro m
  induction m with
  | zero =>
    intro H _ hmiss _ u v huv
    have hsub : H.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeFinset, mem_edgeSet] at he ⊢
        exact H.ne_of_adj he
    have heq : H.edgeFinset = (⊤ : SimpleGraph V).edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have htop : H = ⊤ := by
      ext x y
      have := Finset.ext_iff.mp heq s(x, y)
      simpa [mem_edgeFinset, mem_edgeSet] using this
    rw [htop]
    let e0 : Fin (n - 1 + 1) ≃ V := (Fintype.equivFinOfCardEq (by omega : Fintype.card V = n - 1 + 1)).symm
    let e1 : Fin (n - 1 + 1) ≃ V := e0.trans (Equiv.swap (e0 0) u)
    have he10 : e1 0 = u := by simp [e1]
    have hne_swap : e1 (Fin.last (n - 1)) ≠ u := by
      rw [← he10]
      exact e1.injective.ne (by intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega)
    let e2 : Fin (n - 1 + 1) ≃ V := e1.trans (Equiv.swap (e1 (Fin.last (n - 1))) v)
    have he20 : e2 0 = u := by
      simp only [e2, Equiv.trans_apply, he10]
      exact Equiv.swap_apply_of_ne_of_ne hne_swap.symm huv
    have he2last : e2 (Fin.last (n - 1)) = v := by simp [e2]
    rw [← he20, ← he2last]
    apply hasPath_of_fin_adj e2 e2.injective
    intro i
    simp only [top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    intro h1
    have := congrArg Fin.val h1
    simp at this
  | succ m ih =>
    intro H _ hmiss hHore u v huv
    by_cases hall : ∀ x y : V, x ≠ y → H.Adj x y
    · have hedg : H.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [mem_edgeFinset, mem_edgeSet, top_adj]
          exact ⟨fun h => H.ne_of_adj h, hall x y⟩
      exact ih H (by rw [hedg]; omega) hHore u v huv
    · push Not at hall
      obtain ⟨a, b, hab_ne, hnab⟩ := hall
      let H' := addEdge H a b
      have hcard' : H'.edgeFinset.card = H.edgeFinset.card + 1 :=
        card_edgeFinset_addEdge H hab_ne hnab
      have hle_top : H'.edgeFinset.card ≤ (⊤ : SimpleGraph V).edgeFinset.card := by
        apply Finset.card_le_card
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeFinset, mem_edgeSet] at he ⊢
          exact H'.ne_of_adj he
      have hmiss' : (⊤ : SimpleGraph V).edgeFinset.card - H'.edgeFinset.card ≤ m := by omega
      have hHore' : ∀ x y : V, x ≠ y → ¬ H'.Adj x y → n + 1 ≤ H'.degree x + H'.degree y := by
        intro x y hxy hnxy
        have hnxyH : ¬ H.Adj x y := fun h => hnxy ((le_addEdge H a b) h)
        have h1 : H.degree x ≤ H'.degree x := degree_le_addEdge H a b x
        have h2 : H.degree y ≤ H'.degree y := degree_le_addEdge H a b y
        have := hHore x y hxy hnxyH
        omega
      have hp' := ih H' hmiss' hHore' u v huv
      obtain ⟨g0, hg0inj, hg0u, hg0v, hg0adj⟩ := exists_fin_of_hasPath hp'
      by_cases huses : ∀ i : Fin (n - 1), H.Adj (g0 i.castSucc) (g0 i.succ)
      · rw [← hg0u, ← hg0v]
        exact hasPath_of_fin_adj g0 hg0inj huses
      · push Not at huses
        obtain ⟨k, hk⟩ := huses
        have hgk := hg0adj k
        rw [adj_addEdge] at hgk
        rcases hgk with hH | ⟨hab_eq, _⟩
        · exact absurd hH hk
        have hpath_other : ∀ i : Fin (n - 1), i ≠ k → H.Adj (g0 i.castSucc) (g0 i.succ) := by
          intro i hik
          have hi := hg0adj i
          rw [adj_addEdge] at hi
          rcases hi with hH | ⟨hab2, _⟩
          · exact hH
          · exfalso
            have hne1 : i.castSucc ≠ k.castSucc := fun h => hik (Fin.ext (by have := congrArg Fin.val h; simpa using this))
            have hne2 : i.succ ≠ k.succ := fun h => hik (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
            have hne3 : i.castSucc ≠ k.succ ∨ i.succ ≠ k.castSucc := by
              by_contra hboth; push Not at hboth
              have h1 := congrArg Fin.val hboth.1
              have h2 := congrArg Fin.val hboth.2
              simp at h1 h2; omega
            rcases hab_eq with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hab2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
            · exact hne1 (hg0inj (ha2.trans ha1.symm))
            · rcases hne3 with h | h
              · exact h (hg0inj (ha2.trans hb1.symm))
              · exact h (hg0inj (hb2.trans ha1.symm))
            · rcases hne3 with h | h
              · exact h (hg0inj (ha2.trans hb1.symm))
              · exact h (hg0inj (hb2.trans ha1.symm))
            · exact hne1 (hg0inj (ha2.trans ha1.symm))
        let g : Fin n → V := fun j => g0 ⟨j.val, by omega⟩
        have hginj : Function.Injective g := fun x y hxy =>
          Fin.ext (Fin.mk.inj (hg0inj hxy))
        have hgu : g ⟨0, by omega⟩ = u := hg0u
        have hgv : g ⟨n - 1, by omega⟩ = v := by
          dsimp only [g]
          have hlast : (⟨n - 1, by omega⟩ : Fin (n - 1 + 1)) = Fin.last (n - 1) :=
            Fin.ext (by simp [Fin.last])
          rw [hlast]; exact hg0v
        have hpath_g : ∀ i : Fin (n - 1), i ≠ k →
            H.Adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩) := fun i hik => hpath_other i hik
        rw [← hgu, ← hgv]
        rcases hab_eq with ⟨hga, hgb⟩ | ⟨hgb, hga⟩
        · exact hamPath_of_addEdge_ore hcard hn (hHore a b hab_ne hnab) g hginj k hga hgb hpath_g
        · exact hamPath_of_addEdge_ore hcard hn
            (by rw [add_comm (H.degree b) (H.degree a)]; exact hHore a b hab_ne hnab) g hginj k hgb hga hpath_g

/-! ### Section 5: Bondy Pancyclicity Theorem (1971) -/

/-- Step 1 of Bondy (1971): If `G` on `n >= 4` vertices has a Hamiltonian cycle and no `(n-1)`-cycle,
then `4 * e(G) <= n^2`. -/
theorem bondy_no_pred_cycle_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hcard : Fintype.card V = n) (hn : 4 ≤ n)
    (hc : cycleGraph n ⊑ G)
    (hno : ¬ (cycleGraph (n - 1) ⊑ G)) :
    4 * G.edgeFinset.card ≤ n * n := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n - 1) := ⟨by omega⟩
  obtain ⟨f, hfinj, hfadj⟩ := exists_fin_adj_of_cycleGraph (by omega : 3 ≤ n) hc
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [hcard]⟩
  have hforb : ∀ i j : Fin n, ¬ (G.Adj (f i) (f j) ∧ G.Adj (f (i + 1)) (f (j + 2))) := by
    intro i j ⟨h1, h2⟩
    let g : Fin n → V := fun t => f (t + i)
    have hginj : Function.Injective g := fun a b hab => add_right_cancel (hfinj hab)
    have hgadj : ∀ t : Fin n, G.Adj (g t) (g (t + 1)) := fun t => by
      dsimp only [g]
      have : t + 1 + i = (t + i) + 1 := by abel
      rw [this]; exact hfadj (t + i)
    set d := (j - i).val
    have hd_lt : d < n := (j - i).isLt
    have hgd : g ⟨d, hd_lt⟩ = f j := by
      dsimp only [g, d]; congr 1; simp
    have hgd2 : g ⟨(d + 2) % n, Nat.mod_lt _ (by omega)⟩ = f (j + 2) := by
      dsimp only [g, d]; congr 1
      have hfin : (⟨((j - i).val + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = (j - i) + 2 := by
        apply Fin.ext; simp [Fin.val_add, Nat.add_mod]
      rw [hfin]; abel
    have hg0 : g ⟨0, by omega⟩ = f i := by simp [g]
    have hg1 : g ⟨1, by omega⟩ = f (i + 1) := by
      dsimp only [g]; congr 1; rw [add_comm]
      congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
    have h1' : G.Adj (g ⟨0, by omega⟩) (g ⟨d, hd_lt⟩) := by rw [hg0, hgd]; exact h1
    have h2' : G.Adj (g ⟨1, by omega⟩) (g ⟨(d + 2) % n, Nat.mod_lt _ (by omega)⟩) := by
      rw [hg1, hgd2]; exact h2
    have hskip : ∀ s : Fin n, G.Adj (g (s - 1)) (g (s + 1)) → False := by
      intro s hs
      apply hno
      let q : Fin (n - 1) → V := fun t => g (s + 1 + ⟨t.val, by omega⟩)
      apply cycleGraph_of_fin_adj (by omega : 3 ≤ n - 1) q
      · intro a b hab
        have h1 := add_left_cancel (hginj hab)
        exact Fin.ext (Fin.mk.inj h1)
      · intro t
        have ht_lt := t.isLt
        dsimp only [q]
        by_cases hlt : t.val + 1 < n - 1
        · have ht1 : (t + 1).val = t.val + 1 := by
            rw [fin_val_add_one (by omega : 2 ≤ n - 1), if_pos hlt]
          have hfin_eq : (⟨(t + 1).val, by omega⟩ : Fin n) = ⟨t.val, by omega⟩ + 1 := by
            apply Fin.ext; rw [ht1, fin_val_add_one (by omega : 2 ≤ n)]; simp [show t.val + 1 < n by omega]
          have heq : s + 1 + (⟨(t + 1).val, by omega⟩ : Fin n) =
              (s + 1 + ⟨t.val, by omega⟩) + 1 := by
            rw [hfin_eq]; abel
          rw [heq]; exact hgadj _
        · have ht_last : t.val = n - 2 := by omega
          have ht1 : (t + 1).val = 0 := by
            rw [fin_val_add_one (by omega : 2 ≤ n - 1), if_neg hlt]
          have heq1 : s + 1 + (⟨t.val, by omega⟩ : Fin n) = s - 1 := by
            have hsum : (1 : Fin n) + ⟨t.val, by omega⟩ = -1 := by
              apply Fin.ext
              rw [Fin.val_add, Fin.val_one', Fin.val_neg',
                Nat.mod_eq_of_lt (by omega : 1 < n)]
              dsimp; rw [ht_last, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 1 + (n - 2) < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
            calc s + 1 + ⟨t.val, by omega⟩ = s + (1 + ⟨t.val, by omega⟩) := by abel
              _ = s + (-1) := by rw [hsum]
              _ = s - 1 := (sub_eq_add_neg s 1).symm
          have hzero : (⟨(t + 1).val, by omega⟩ : Fin n) = 0 := Fin.ext ht1
          have heq2 : s + 1 + (⟨(t + 1).val, by omega⟩ : Fin n) = s + 1 := by
            rw [hzero]; simp
          rw [heq1, heq2]; exact hs
    by_cases hd0 : d = 0
    · have h0eq : (⟨d, hd_lt⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hd0
      rw [h0eq] at h1'; exact G.ne_of_adj h1' rfl
    · by_cases hd1 : d = 1
      · apply hskip ⟨2, by omega⟩
        have hsub : (⟨2, by omega⟩ : Fin n) - 1 = ⟨1, by omega⟩ := by
          apply Fin.ext; simp [Fin.val_sub_one_of_ne_zero]
        have hadd : (⟨2, by omega⟩ : Fin n) + 1 = ⟨(d + 2) % n, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext
          rw [fin_val_add_one (by omega : 2 ≤ n)]; dsimp; rw [if_pos (by omega), hd1, Nat.mod_eq_of_lt (by omega)]
        rw [hsub, hadd]; exact h2'
      · by_cases hdn1 : d = n - 1
        · have hmod1 : (⟨(d + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨1, by omega⟩ := by
            apply Fin.ext; dsimp
            rw [hdn1, show n - 1 + 2 = n + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod1] at h2'
          exact G.ne_of_adj h2' rfl
        · by_cases hdn2 : d = n - 2
          · apply hskip ⟨n - 1, by omega⟩
            have hsub : (⟨n - 1, by omega⟩ : Fin n) - 1 = ⟨d, hd_lt⟩ := by
              apply Fin.ext
              have hne0 : (⟨n - 1, by omega⟩ : Fin n) ≠ 0 := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              rw [Fin.val_sub_one_of_ne_zero hne0]; dsimp; omega
            have hadd : (⟨n - 1, by omega⟩ : Fin n) + 1 = ⟨0, by omega⟩ := by
              apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ n)]; dsimp; rw [if_neg (by omega)]
            rw [hsub, hadd]; exact h1'.symm
          · apply hno
            let q : Fin (n - 1) → V := fun t =>
              if t.val = 0 then g ⟨0, by omega⟩
              else if _h : t.val ≤ d then g ⟨d + 1 - t.val, by omega⟩
              else g ⟨t.val + 1, by omega⟩
            apply cycleGraph_of_fin_adj (by omega : 3 ≤ n - 1) q
            · intro a b hab
              have ha_lt := a.isLt; have hb_lt := b.isLt
              dsimp only [q] at hab
              by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
              · exact Fin.ext (by omega)
              · simp only [ha0, hb0, ↓reduceIte] at hab
                split_ifs at hab with hb1
                · have := Fin.mk.inj (hginj hab); omega
                · have := Fin.mk.inj (hginj hab); omega
              · simp only [ha0, hb0, ↓reduceIte] at hab
                split_ifs at hab with ha1
                · have := Fin.mk.inj (hginj hab); omega
                · have := Fin.mk.inj (hginj hab); omega
              · simp only [ha0, hb0, ↓reduceIte] at hab
                split_ifs at hab with ha1 hb1 hb1
                · have := Fin.mk.inj (hginj hab); exact Fin.ext (by omega)
                · have := Fin.mk.inj (hginj hab); omega
                · have := Fin.mk.inj (hginj hab); omega
                · have := Fin.mk.inj (hginj hab); exact Fin.ext (by omega)
            · intro t
              have ht_lt := t.isLt
              dsimp only [q]
              have htmod := fin_val_add_one (by omega : 2 ≤ n - 1) t
              by_cases ht0 : t.val = 0
              · have ht1 : (t + 1).val = 1 := by rw [htmod, if_pos (by omega)]; omega
                simp only [ht0, ↓reduceIte, ↓reduceDIte, ht1, show ¬ (1 = 0) by omega, show 1 ≤ d by omega]
                simpa [show d + 1 - 1 = d by omega] using h1'
              · by_cases htd : t.val < d
                · have ht1 : (t + 1).val = t.val + 1 := by rw [htmod, if_pos (by omega)]
                  simp only [ht0, ↓reduceIte, ↓reduceDIte, show t.val ≤ d by omega, ht1,
                    show ¬ (t.val + 1 = 0) by omega, show t.val + 1 ≤ d by omega]
                  have heq : (⟨d + 1 - t.val, by omega⟩ : Fin n) =
                      ⟨d + 1 - (t.val + 1), by omega⟩ + 1 := by
                    apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ n)]; dsimp; rw [if_pos (by omega)]; omega
                  rw [heq]
                  exact (hgadj _).symm
                · by_cases hteq : t.val = d
                  · have ht1 : (t + 1).val = d + 1 := by rw [htmod, if_pos (by omega)]; omega
                    simp only [ht0, ↓reduceIte, ↓reduceDIte, show t.val ≤ d by omega, ht1,
                      show ¬ (d + 1 = 0) by omega, show ¬ (d + 1 ≤ d) by omega]
                    have heq1 : (⟨d + 1 - t.val, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
                      Fin.ext (by (try dsimp); omega)
                    have heq2 : (⟨d + 1 + 1, by omega⟩ : Fin n) = ⟨(d + 2) % n, Nat.mod_lt _ (by omega)⟩ := by
                      apply Fin.ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
                    rw [heq1, heq2]; exact h2'
                  · by_cases htlast : t.val + 1 < n - 1
                    · have ht1 : (t + 1).val = t.val + 1 := by rw [htmod, if_pos htlast]
                      simp only [ht0, ↓reduceIte, ↓reduceDIte, show ¬ (t.val ≤ d) by omega, ht1,
                        show ¬ (t.val + 1 = 0) by omega, show ¬ (t.val + 1 ≤ d) by omega]
                      have heq : (⟨t.val + 1 + 1, by omega⟩ : Fin n) =
                          ⟨t.val + 1, by omega⟩ + 1 :=
                        (fin_mk_add_one (by omega : 2 ≤ n) (by omega)).symm
                      rw [heq]; exact hgadj _
                    · have htn : t.val = n - 2 := by omega
                      have ht1 : (t + 1).val = 0 := by rw [htmod, if_neg htlast]
                      simp only [ht0, ↓reduceIte, ↓reduceDIte, show ¬ (t.val ≤ d) by omega, ht1]
                      have heq1 : (⟨t.val + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
                        Fin.ext (by (try dsimp); omega)
                      have heq2 : (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ + 1 := by
                        apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ n)]; dsimp; rw [if_neg (by omega)]
                      rw [heq1, heq2]; exact hgadj _
  have hpair : ∀ i : Fin n, G.degree (f i) + G.degree (f (i + 1)) ≤ n := by
    intro i
    let A : Finset (Fin n) := Finset.univ.filter (fun j => G.Adj (f i) (f j))
    let B : Finset (Fin n) := Finset.univ.filter (fun j => G.Adj (f (i + 1)) (f (j + 2)))
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro j hjA hjB
      exact hforb i j ⟨(Finset.mem_filter.mp hjA).2, (Finset.mem_filter.mp hjB).2⟩
    have hA : A.card = G.degree (f i) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      apply Finset.card_bij (fun j _ => f j)
      · intro j hj; exact (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hj).2
      · intro a _ b _ h; exact hfinj h
      · intro x hx
        obtain ⟨j, rfl⟩ := hbij.2 x
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset G _ _).mp hx⟩, rfl⟩
    have hB : B.card = G.degree (f (i + 1)) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      apply Finset.card_bij (fun j _ => f (j + 2))
      · intro j hj; exact (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hj).2
      · intro a _ b _ h; exact add_right_cancel (hfinj h)
      · intro x hx
        obtain ⟨j, rfl⟩ := hbij.2 x
        refine ⟨j - 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [sub_add_cancel]; exact (SimpleGraph.mem_neighborFinset G _ _).mp hx
        · rw [sub_add_cancel]
    have hle : (A ∪ B).card ≤ n := by
      calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    rw [Finset.card_union_of_disjoint hdisj, hA, hB] at hle
    exact hle
  have hsum_le : ∑ i : Fin n, (G.degree (f i) + G.degree (f (i + 1))) ≤ n * n := by
    calc ∑ i : Fin n, (G.degree (f i) + G.degree (f (i + 1)))
        ≤ ∑ _ : Fin n, n := Finset.sum_le_sum (fun i _ => hpair i)
      _ = n * n := by simp
  have hsum1 : ∑ i : Fin n, G.degree (f i) = ∑ v : V, G.degree v :=
    Fintype.sum_bijective f hbij _ _ (fun _ => rfl)
  have hsum2 : ∑ i : Fin n, G.degree (f (i + 1)) = ∑ i : Fin n, G.degree (f i) :=
    Fintype.sum_bijective (fun i : Fin n => i + 1)
      ⟨fun a b h => add_right_cancel h, fun b => ⟨b - 1, sub_add_cancel b 1⟩⟩ _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib, hsum2, hsum1, SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum_le
  omega

/-- Bondy pancyclicity theorem (1971): if `G` on `n >= 3` vertices is Hamiltonian and
`n^2 < 4 * e(G)`, then `G` contains a cycle of every length `L` with `3 <= L <= n`. -/
theorem bondy_pancyclic :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 3 ≤ n →
      cycleGraph n ⊑ G →
      n * n < 4 * G.edgeFinset.card →
      ∀ L : ℕ, 3 ≤ L → L ≤ n → cycleGraph L ⊑ G := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ hn; omega
  | succ n ih =>
    intro V _ _ G _ hcard hn hc hedges L hL3 hLn
    by_cases hLeq : L = n + 1
    · rw [hLeq]; exact hc
    have hLle : L ≤ n := by omega
    have hn4 : 4 ≤ n + 1 := by omega
    have : NeZero n := ⟨by omega⟩
    have : NeZero L := ⟨by omega⟩
    have hcn : cycleGraph n ⊑ G := by
      by_contra hno
      have hle := bondy_no_pred_cycle_edges G hcard hn4 hc (by simpa using hno)
      omega
    obtain ⟨f, hfinj, hfadj⟩ := exists_fin_adj_of_cycleGraph (by omega : 3 ≤ n) hcn
    let S : Finset V := Finset.univ.image f
    have hScard : S.card = n := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    have hcompl : (Finset.univ \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hScard]
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcompl
    have hxnotS : x ∉ S := by
      have : x ∈ Finset.univ \ S := by rw [hx]; simp
      exact (Finset.mem_sdiff.mp this).2
    have hS_eq : S = Finset.univ.erase x := by
      ext v
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hv hvx; subst hvx; exact hxnotS hv
      · intro hvx
        by_contra hvnot
        have : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvnot⟩
        rw [hx, Finset.mem_singleton] at this
        exact hvx this
    classical
    let G' : SimpleGraph {v : V // v ≠ x} := G.induce {v : V | v ≠ x}
    have hcard' : Fintype.card {v : V // v ≠ x} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      omega
    have hcn' : cycleGraph n ⊑ G' := by
      apply cycleGraph_of_fin_adj (by omega : 3 ≤ n)
        (fun i => ⟨f i, fun h => hxnotS (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))⟩)
      · intro a b hab
        exact hfinj (congrArg Subtype.val hab)
      · intro i; exact hfadj i
    have hedge_eq : G.edgeFinset.card = G'.edgeFinset.card + G.degree x := by
      have hpart : G.edgeFinset =
          (G.edgeFinset.filter (fun e => x ∉ e)) ∪ (G.edgeFinset.filter (fun e => x ∈ e)) := by
        ext e
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      have hdisj : Disjoint (G.edgeFinset.filter (fun e => x ∉ e))
          (G.edgeFinset.filter (fun e => x ∈ e)) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [hpart, Finset.card_union_of_disjoint hdisj]
      congr 1
      · symm
        apply Finset.card_bij (fun e _ => e.map Subtype.val)
        · intro e he
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Sym2.map_mk, Finset.mem_filter, mem_edgeFinset, mem_edgeSet,
              Sym2.mem_iff, not_or]
            refine ⟨?_, a.2.symm, b.2.symm⟩
            simpa [G', mem_edgeFinset, mem_edgeSet] using he
        · intro e₁ _ e₂ _ heq
          exact Sym2.map.injective Subtype.val_injective heq
        · intro e he
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff, not_or] at he
            have ha : a ≠ x := fun h => he.2.1 h.symm
            have hb : b ≠ x := fun h => he.2.2 h.symm
            refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, by simp⟩
            simpa [G', mem_edgeFinset, mem_edgeSet] using he.1
      · rw [← SimpleGraph.card_neighborFinset_eq_degree]
        symm
        apply Finset.card_bij (fun y _ => s(x, y))
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hy, Sym2.mem_mk_left x y⟩
        · intro y₁ _ y₂ hy₂ heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨h1, _⟩
          · exact h
          · exfalso
            rw [SimpleGraph.mem_neighborFinset] at hy₂
            exact G.ne_of_adj hy₂ h1
        · intro e he
          have h1 := Finset.mem_filter.mp he
          have heq := Sym2.other_spec h1.2
          refine ⟨Sym2.Mem.other h1.2, ?_, heq⟩
          rw [SimpleGraph.mem_neighborFinset]
          have hmem : s(x, Sym2.Mem.other h1.2) ∈ G.edgeSet := by
            rw [heq]; exact SimpleGraph.mem_edgeFinset.mp h1.1
          exact hmem
    by_cases hG' : n * n < 4 * G'.edgeFinset.card
    · have hL' : cycleGraph L ⊑ G' := ih G' hcard' (by omega) hcn' hG' L hL3 hLle
      obtain ⟨c⟩ := hL'
      exact ⟨⟨⟨fun i => (c.toHom i).val, fun hab => c.toHom.map_rel hab⟩,
        Subtype.val_injective.comp c.injective⟩⟩
    · have hdegx : n < 2 * G.degree x := by nlinarith
      let r : Fin n := ⟨L - 2, by omega⟩
      let A : Finset (Fin n) := Finset.univ.filter (fun i => G.Adj x (f i))
      let B : Finset (Fin n) := Finset.univ.filter (fun i => G.Adj x (f (i + r)))
      have hA : A.card = G.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        apply Finset.card_bij (fun i _ => f i)
        · intro i hi; exact (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2
        · intro a _ b _ h; exact hfinj h
        · intro y hy
          have hynex : y ≠ x := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G _ _).mp hy)).symm
          have hyS : y ∈ S := by rw [hS_eq]; exact Finset.mem_erase.mpr ⟨hynex, Finset.mem_univ _⟩
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyS
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset G _ _).mp hy⟩, rfl⟩
      have hB : B.card = A.card := by
        apply Finset.card_bij (fun i _ => i + r)
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro a _ b _ h; exact add_right_cancel h
        · intro j hj
          refine ⟨j - r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel j r⟩
          rw [sub_add_cancel]; exact (Finset.mem_filter.mp hj).2
      have hinter : (A ∩ B).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hempty
        have hsum := Finset.card_union_of_disjoint hdisj
        have hle : (A ∪ B).card ≤ n := by
          calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            _ = n := by simp
        omega
      obtain ⟨i₀, hi₀⟩ := hinter
      rw [Finset.mem_inter] at hi₀
      have hx1 : G.Adj x (f i₀) := (Finset.mem_filter.mp hi₀.1).2
      have hx2 : G.Adj x (f (i₀ + r)) := (Finset.mem_filter.mp hi₀.2).2
      let q : Fin L → V := fun t =>
        if t.val = 0 then x
        else f (i₀ + ⟨t.val - 1, by omega⟩)
      apply cycleGraph_of_fin_adj hL3 q
      · intro a b hab
        have ha_lt := a.isLt; have hb_lt := b.isLt
        dsimp only [q] at hab
        by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
        · exact Fin.ext (by omega)
        · simp only [ha0, hb0, ↓reduceIte] at hab
          exfalso; exact hxnotS (hab ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
        · simp only [ha0, hb0, ↓reduceIte] at hab
          exfalso; exact hxnotS (hab.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
        · simp only [ha0, hb0, ↓reduceIte] at hab
          have h1 := Fin.mk.inj (add_left_cancel (hfinj hab))
          exact Fin.ext (by omega)
      · intro t
        have ht_lt := t.isLt
        dsimp only [q]
        have htmod := fin_val_add_one (by omega : 2 ≤ L) t
        by_cases ht0 : t.val = 0
        · have ht1 : (t + 1).val = 1 := by rw [htmod, if_pos (by omega)]; omega
          simp only [ht0, ↓reduceIte, ht1, show ¬ (1 = 0) by omega]
          have : i₀ + (⟨1 - 1, by omega⟩ : Fin n) = i₀ := by simp
          rw [this]; exact hx1
        · by_cases htlast : t.val + 1 < L
          · have ht1 : (t + 1).val = t.val + 1 := by rw [htmod, if_pos htlast]
            simp only [ht0, ↓reduceIte, ht1, show ¬ (t.val + 1 = 0) by omega]
            have heq : i₀ + (⟨t.val + 1 - 1, by omega⟩ : Fin n) =
                (i₀ + ⟨t.val - 1, by omega⟩) + 1 := by
              have hstep : (⟨t.val + 1 - 1, by omega⟩ : Fin n) = ⟨t.val - 1, by omega⟩ + 1 := by
                apply Fin.ext
                rw [fin_val_add_one (by omega : 2 ≤ n)]; dsimp; rw [if_pos (by omega)]; omega
              rw [hstep]; abel
            rw [heq]; exact hfadj _
          · have htn : t.val = L - 1 := by omega
            have ht1 : (t + 1).val = 0 := by rw [htmod, if_neg htlast]
            simp only [ht0, ↓reduceIte, ht1]
            have heq : i₀ + (⟨t.val - 1, by omega⟩ : Fin n) = i₀ + r := by
              congr 1; apply Fin.ext; dsimp [r]; omega
            rw [heq]; exact hx2.symm

end GraphLib


/-!
# Shared Classical Extremal Cycle Backbone — Part 2: Williamson (1977) Panconnectivity

Self-contained, lint.py-compliant Lean 4.33.1 formalization of:
  Williamson (1977): If `G` is a simple graph on `n >= 4` vertices with
  `forall v, (n + 1) / 2 + 1 <= G.degree v`, then for every `u != v` and every `L`
  with `2 <= L <= n - 1`, `HasPath G u v L`.

Proof uses ONLY `ore_hamilton_connected` (from `DiracBondy`) and elementary Finset
combinatorics (`indep_interval_card_le`, `indep_odd_max_eq_evens`, `forbidden_shift_sum_le`).
-/

namespace GraphLib

open SimpleGraph Finset

/-! ### Section 1: Elementary Independent-Set Lemmas on Intervals -/

/-- A subset `S ⊆ Ico a b` with no consecutive integers has `|S| <= (b - a + 1) / 2`. -/
theorem indep_interval_card_le :
    ∀ (d a b : ℕ) (S : Finset ℕ),
      b - a ≤ d → S ⊆ Finset.Ico a b →
      (∀ x ∈ S, x + 1 ∉ S) →
      S.card ≤ (b - a + 1) / 2 := by
  intro d
  induction d with
  | zero =>
    intro a b S hle hsub _
    have hempty : S = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have h1 := Finset.mem_Ico.mp (hsub hx)
      omega
    rw [hempty]; simp
  | succ d ih =>
    intro a b S hle hsub hind
    by_cases hab : b ≤ a
    · have hempty : S = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx; have h1 := Finset.mem_Ico.mp (hsub hx); omega
      rw [hempty]; simp
    by_cases hba1 : b = a + 1
    · have hcard : S.card ≤ (Finset.Ico a b).card := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hcard
      omega
    -- b >= a + 2: split off {a, a + 1}
    let S' : Finset ℕ := S.filter (fun x => a + 2 ≤ x)
    have hsub' : S' ⊆ Finset.Ico (a + 2) b := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have h1 := Finset.mem_Ico.mp (hsub hx.1)
      exact Finset.mem_Ico.mpr ⟨hx.2, h1.2⟩
    have hind' : ∀ x ∈ S', x + 1 ∉ S' := by
      intro x hx hx1
      exact hind x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx1).1
    have hba2 : a + 2 ≤ b := by omega
    have hih : S'.card ≤ (b - (a + 2) + 1) / 2 := ih (a + 2) b S' (by omega) hsub' hind'
    have hsplit : S = S' ∪ S.filter (fun x => x < a + 2) := by
      ext x; simp only [S', Finset.mem_union, Finset.mem_filter]; by_cases h : a + 2 ≤ x <;> simp [h, show x < a + 2 ↔ ¬ (a + 2 ≤ x) by omega]
    have hsmall : (S.filter (fun x => x < a + 2)).card ≤ 1 := by
      by_contra hgt
      have h1 : 1 < (S.filter (fun x => x < a + 2)).card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
      have hxS := (Finset.mem_filter.mp hx).1
      have hyS := (Finset.mem_filter.mp hy).1
      have hxI := Finset.mem_Ico.mp (hsub hxS)
      have hyI := Finset.mem_Ico.mp (hsub hyS)
      have hxlt := (Finset.mem_filter.mp hx).2
      have hylt := (Finset.mem_filter.mp hy).2
      by_cases hxa : x = a
      · have hya : y = a + 1 := by omega
        rw [hxa] at hxS; rw [hya] at hyS
        exact hind a hxS hyS
      · have hya : y = a := by omega
        have hxa1 : x = a + 1 := by omega
        rw [hya] at hyS; rw [hxa1] at hxS
        exact hind a hyS hxS
    have hle_sum : S.card ≤ S'.card + (S.filter (fun x => x < a + 2)).card := by
      calc S.card = (S' ∪ S.filter (fun x => x < a + 2)).card := congrArg Finset.card hsplit
        _ ≤ S'.card + (S.filter (fun x => x < a + 2)).card := Finset.card_union_le _ _
    omega

/-- If `S ⊆ range (2*a + 1)` has no consecutive elements and `|S| = a + 1`, then every
even integer `2*j` (`j <= a`) lies in `S`. -/
theorem indep_odd_max_evens :
    ∀ (a : ℕ) (S : Finset ℕ),
      S ⊆ Finset.range (2 * a + 1) →
      (∀ x ∈ S, x + 1 ∉ S) →
      S.card = a + 1 →
      ∀ j : ℕ, j ≤ a → 2 * j ∈ S := by
  intro a
  induction a with
  | zero =>
    intro S hsub _ hcard j hj
    have hj0 : j = 0 := by omega
    subst hj0
    have hsub1 : S ⊆ {0} := by
      intro x hx; have := Finset.mem_range.mp (hsub hx); simp; omega
    have heq : S = {0} := Finset.eq_of_subset_of_card_le hsub1 (by simp [hcard])
    rw [heq]; simp
  | succ a ih =>
    intro S hsub hind hcard j hj
    -- First show 2*(a+1) ∈ S (otherwise S ⊆ range (2*a+2) has size <= a+1, contradiction!)
    have htop : 2 * (a + 1) ∈ S := by
      by_contra hnot
      have hsub1 : S ⊆ Finset.Ico 0 (2 * a + 2) := by
        intro x hx
        have h1 := Finset.mem_range.mp (hsub hx)
        have hne : x ≠ 2 * (a + 1) := fun h => hnot (h ▸ hx)
        exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
      have hle := indep_interval_card_le (2 * a + 2) 0 (2 * a + 2) S le_rfl hsub1 hind
      omega
    by_cases hjeq : j = a + 1
    · rw [hjeq]; exact htop
    have hnot_prev : 2 * a + 1 ∉ S := by
      intro hmem
      exact hind (2 * a + 1) hmem (by simpa [show 2 * a + 1 + 1 = 2 * (a + 1) by omega] using htop)
    let S' := S.erase (2 * (a + 1))
    have hsub' : S' ⊆ Finset.range (2 * a + 1) := by
      intro x hx
      rw [Finset.mem_erase] at hx
      have h1 := Finset.mem_range.mp (hsub hx.2)
      have h2 : x ≠ 2 * a + 1 := fun h => hnot_prev (h ▸ hx.2)
      exact Finset.mem_range.mpr (by omega)
    have hind' : ∀ x ∈ S', x + 1 ∉ S' := by
      intro x hx hx1
      exact hind x (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hx1)
    have hcard' : S'.card = a + 1 := by
      rw [Finset.card_erase_of_mem htop, hcard]; omega
    exact Finset.mem_of_mem_erase (ih S' hsub' hind' hcard' j (by omega))

/-- Forbidden-Shift Sum Lemma: If `A, B ⊆ range L` are nonempty, have no consecutive elements,
and forbid every `|x - y| ∈ [2, r]` (`3 <= r`, `r + 1 <= L`), then `|A| + |B| <= L - r + 2`. -/
theorem forbidden_shift_sum_le {L r : ℕ} (hr : 3 ≤ r) (hrL : r + 1 ≤ L)
    (A B : Finset ℕ) (hAsub : A ⊆ Finset.range L) (hBsub : B ⊆ Finset.range L)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAind : ∀ x ∈ A, x + 1 ∉ A) (hBind : ∀ y ∈ B, y + 1 ∉ B)
    (hforb : ∀ x ∈ A, ∀ y ∈ B, ¬ (2 ≤ Int.natAbs ((x : ℤ) - y) ∧ Int.natAbs ((x : ℤ) - y) ≤ r)) :
    A.card + B.card ≤ L - r + 2 := by
  -- Helper: symmetric bound when min A <= min B
  suffices hsym : ∀ (P Q : Finset ℕ),
      P ⊆ Finset.range L → Q ⊆ Finset.range L →
      (hPne : P.Nonempty) → (hQne : Q.Nonempty) →
      (∀ x ∈ P, x + 1 ∉ P) → (∀ y ∈ Q, y + 1 ∉ Q) →
      (∀ x ∈ P, ∀ y ∈ Q, ¬ (2 ≤ Int.natAbs ((x : ℤ) - y) ∧ Int.natAbs ((x : ℤ) - y) ≤ r)) →
      P.min' hPne ≤ Q.min' hQne →
      P.card + Q.card ≤ L - r + 2 by
    by_cases hle : A.min' hAne ≤ B.min' hBne
    · exact hsym A B hAsub hBsub hAne hBne hAind hBind hforb hle
    · rw [add_comm]
      apply hsym B A hBsub hAsub hBne hAne hBind hAind _ (by omega)
      intro y hy x hx
      have h1 := hforb x hx y hy
      rwa [show Int.natAbs ((y : ℤ) - x) = Int.natAbs ((x : ℤ) - y) by
        rw [← Int.natAbs_neg]; congr 1; ring]
  intro P Q hPsub hQsub hPne hQne hPind hQind hPQ hmin_le
  set p0 := P.min' hPne
  set q0 := Q.min' hQne
  have hp0P : p0 ∈ P := Finset.min'_mem P hPne
  have hq0Q : q0 ∈ Q := Finset.min'_mem Q hQne
  have hp0L : p0 < L := Finset.mem_range.mp (hPsub hp0P)
  have hq0L : q0 < L := Finset.mem_range.mp (hQsub hq0Q)
  have hPQ_forb : ∀ x ∈ P, ∀ y ∈ Q,
      (x ≤ y → y - x < 2 ∨ r < y - x) ∧ (y ≤ x → x - y < 2 ∨ r < x - y) := by
    intro x hx y hy
    have h := hPQ x hx y hy
    constructor
    · intro hxy
      have habs : Int.natAbs ((x : ℤ) - y) = y - x := by omega
      rw [habs] at h; omega
    · intro hyx
      have habs : Int.natAbs ((x : ℤ) - y) = x - y := by omega
      rw [habs] at h; omega
  -- Case 1: q0 = p0
  by_cases hc1 : q0 = p0
  · -- On [0, p0 + r], P ∩ [0, p0 + r] = {p0} and Q ∩ [0, p0 + r] = {p0}
    let Ptail := P.filter (fun x => p0 + r + 1 ≤ x)
    let Qtail := Q.filter (fun y => p0 + r + 1 ≤ y)
    have hPsplit : P ⊆ insert p0 Ptail := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_filter]
      have hge : p0 ≤ x := Finset.min'_le P x hx
      by_cases hx0 : x = p0
      · exact Or.inl hx0
      · right; refine ⟨hx, ?_⟩
        have hne1 : x ≠ p0 + 1 := fun h => hPind p0 hp0P (h ▸ hx)
        have h2 := (hPQ_forb x hx q0 hq0Q).2 (by omega)
        omega
    have hQsplit : Q ⊆ insert p0 Qtail := by
      intro y hy
      rw [Finset.mem_insert, Finset.mem_filter]
      have hge : q0 ≤ y := Finset.min'_le Q y hy
      by_cases hy0 : y = p0
      · exact Or.inl hy0
      · right; refine ⟨hy, ?_⟩
        have hne1 : y ≠ p0 + 1 := fun h => hQind q0 hq0Q (by rw [hc1, ← h]; exact hy)
        have h2 := (hPQ_forb p0 hp0P y hy).1 (by omega)
        omega
    have hPt : Ptail.card ≤ (L - (p0 + r + 1) + 1) / 2 := by
      apply indep_interval_card_le L (p0 + r + 1) L Ptail (by omega)
      · intro x hx; rw [Finset.mem_filter] at hx
        exact Finset.mem_Ico.mpr ⟨hx.2, Finset.mem_range.mp (hPsub hx.1)⟩
      · intro x hx hx1; exact hPind x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx1).1
    have hQt : Qtail.card ≤ (L - (p0 + r + 1) + 1) / 2 := by
      apply indep_interval_card_le L (p0 + r + 1) L Qtail (by omega)
      · intro y hy; rw [Finset.mem_filter] at hy
        exact Finset.mem_Ico.mpr ⟨hy.2, Finset.mem_range.mp (hQsub hy.1)⟩
      · intro y hy hy1; exact hQind y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy1).1
    have hPcard : P.card ≤ 1 + Ptail.card :=
      (Finset.card_le_card hPsplit).trans (Finset.card_insert_le _ _) |> fun h => by omega
    have hQcard : Q.card ≤ 1 + Qtail.card :=
      (Finset.card_le_card hQsplit).trans (Finset.card_insert_le _ _) |> fun h => by omega
    omega
  -- Case 2: p0 < q0; let a* = max (P ∩ [0, q0 - 1])
  have hp0_lt_q0 : p0 < q0 := by omega
  let Ppre := P.filter (fun x => x < q0)
  have hPpre_ne : Ppre.Nonempty := ⟨p0, Finset.mem_filter.mpr ⟨hp0P, hp0_lt_q0⟩⟩
  set a := Ppre.max' hPpre_ne
  have ha_mem : a ∈ Ppre := Finset.max'_mem Ppre hPpre_ne
  have haP : a ∈ P := (Finset.mem_filter.mp ha_mem).1
  have ha_lt : a < q0 := (Finset.mem_filter.mp ha_mem).2
  -- Subcase 2a: q0 = a + 1
  by_cases hc2 : q0 = a + 1
  · -- Check whether a + r + 1 <= L or L <= a + r
    by_cases htail_ok : a + r + 1 ≤ L
    · -- Q ∩ [0, a + r] = {a + 1}; P ∩ [a, a + r + 1] ⊆ {a, a + 2};
      -- P ∩ [0, a - 2] has <= a / 2; tails Q on [a+r+1, L) and P on [a+r+2, L) sum to <= L - a - r - 1!
      let Pleft := P.filter (fun x => x < a)
      let Pright := P.filter (fun x => a + r + 2 ≤ x)
      let Qright := Q.filter (fun y => a + r + 1 ≤ y)
      have hPsub_all : P ⊆ Pleft ∪ ({a, a + 2} : Finset ℕ) ∪ Pright := by
        intro x hx
        simp only [Pleft, Pright, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases h1 : x < a
        · exact Or.inl (Or.inl ⟨hx, h1⟩)
        · by_cases h2 : x = a
          · exact Or.inl (Or.inr (Or.inl h2))
          · by_cases h3 : x = a + 2
            · exact Or.inl (Or.inr (Or.inr h3))
            · right; refine ⟨hx, ?_⟩
              have hne1 : x ≠ a + 1 := fun h => hPind a haP (h ▸ hx)
              have h4 := (hPQ_forb x hx q0 hq0Q).1
              have h5 := (hPQ_forb x hx q0 hq0Q).2 (by omega)
              omega
      have hQsub_all : Q ⊆ insert q0 Qright := by
        intro y hy
        rw [Finset.mem_insert, Finset.mem_filter]
        have hge : q0 ≤ y := Finset.min'_le Q y hy
        by_cases hy0 : y = q0
        · exact Or.inl hy0
        · right; refine ⟨hy, ?_⟩
          have h2 := (hPQ_forb a haP y hy).1 (by omega)
          omega
      -- Note a - 1 ∉ Pleft since a ∈ P and hPind! So Pleft ⊆ Ico 0 (a - 1)
      have hPl : Pleft.card ≤ a / 2 := by
        by_cases ha0 : a = 0
        · have hempty : Pleft = ∅ := by
            ext x; simp only [Pleft, Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
          rw [hempty]; simp
        · have hsub : Pleft ⊆ Finset.Ico 0 (a - 1) := by
            intro x hx
            rw [Finset.mem_filter] at hx
            have hne : x ≠ a - 1 := by
              intro h; apply hPind x hx.1; convert haP using 1; omega
            exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
          have h1 := indep_interval_card_le (a - 1) 0 (a - 1) Pleft le_rfl hsub
            (fun x hx hx1 => hPind x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx1).1)
          omega
      have hPr : Pright.card ≤ (L - (a + r + 2) + 1) / 2 := by
        apply indep_interval_card_le L (a + r + 2) L Pright (by omega)
        · intro x hx; rw [Finset.mem_filter] at hx
          exact Finset.mem_Ico.mpr ⟨hx.2, Finset.mem_range.mp (hPsub hx.1)⟩
        · intro x hx hx1; exact hPind x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx1).1
      have hQr : Qright.card ≤ (L - (a + r + 1) + 1) / 2 := by
        apply indep_interval_card_le L (a + r + 1) L Qright (by omega)
        · intro y hy; rw [Finset.mem_filter] at hy
          exact Finset.mem_Ico.mpr ⟨hy.2, Finset.mem_range.mp (hQsub hy.1)⟩
        · intro y hy hy1; exact hQind y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy1).1
      have hPcard : P.card ≤ Pleft.card + 2 + Pright.card := by
        have h1 := Finset.card_le_card hPsub_all
        have h2 := Finset.card_union_le (Pleft ∪ ({a, a + 2} : Finset ℕ)) Pright
        have h3 := Finset.card_union_le Pleft ({a, a + 2} : Finset ℕ)
        have h4 : ({a, a + 2} : Finset ℕ).card ≤ 2 := Finset.card_le_two
        omega
      have hQcard : Q.card ≤ 1 + Qright.card := by
        have h1 := (Finset.card_le_card hQsub_all).trans (Finset.card_insert_le _ _)
        omega
      omega
    · -- L <= a + r: Q = {q0} (card 1), and P avoids [a + 1 - r, a - 1] and [a + 3, L - 1]!
      have hQeq : Q ⊆ {q0} := by
        intro y hy
        rw [Finset.mem_singleton]
        have hge : q0 ≤ y := Finset.min'_le Q y hy
        have hyL : y < L := Finset.mem_range.mp (hQsub hy)
        by_contra hne
        have h2 := (hPQ_forb a haP y hy).1 (by omega)
        omega
      have hQcard : Q.card ≤ 1 := (Finset.card_le_card hQeq).trans (by simp)
      let Pfar := P.filter (fun x => x + r ≤ a)
      have hPsub_all : P ⊆ Pfar ∪ ({a, a + 2} : Finset ℕ) := by
        intro x hx
        simp only [Pfar, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton]
        have hxL : x < L := Finset.mem_range.mp (hPsub hx)
        by_cases h1 : x + r ≤ a
        · exact Or.inl ⟨hx, h1⟩
        · by_cases h2 : x = a
          · exact Or.inr (Or.inl h2)
          · by_cases h3 : x = a + 2
            · exact Or.inr (Or.inr h3)
            · exfalso
              have hne1 : x ≠ a + 1 := fun h => hPind a haP (h ▸ hx)
              by_cases hlt : x < q0
              · have h4 := (hPQ_forb x hx q0 hq0Q).1 (by omega)
                omega
              · have h4 := (hPQ_forb x hx q0 hq0Q).2 (by omega)
                omega
      have hPfar_card : Pfar.card ≤ a + 1 - r := by
        by_cases har : a < r
        · have hempty : Pfar = ∅ := by
            ext x; simp only [Pfar, Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
          rw [hempty]; simp
        · have hsub : Pfar ⊆ Finset.range (a + 1 - r) := by
            intro x hx; rw [Finset.mem_filter] at hx
            exact Finset.mem_range.mpr (by omega)
          exact (Finset.card_le_card hsub).trans (by simp)
      have hPcard : P.card ≤ Pfar.card + 2 := by
        have h1 := (Finset.card_le_card hPsub_all).trans (Finset.card_union_le _ _)
        have h2 : ({a, a + 2} : Finset ℕ).card ≤ 2 := Finset.card_le_two
        omega
      omega
  · -- Subcase 2b: q0 >= a + 2, hence q0 >= a + r + 1!
    have hgap : a + r + 1 ≤ q0 := by
      have h1 := (hPQ_forb a haP q0 hq0Q).1 (by omega)
      omega
    -- P ∩ [0, q0 - 1] ⊆ [0, a] (size <= a + 1); Q ∩ [0, q0 - 1] = ∅;
    -- on [q0, L - 1], P and Q each have <= (L - q0 + 1) / 2!
    let Pleft := P.filter (fun x => x < q0)
    let Pright := P.filter (fun x => q0 ≤ x)
    have hPsplit : P = Pleft ∪ Pright := by
      ext x; simp only [Pleft, Pright, Finset.mem_union, Finset.mem_filter]; by_cases h : x < q0 <;> simp [h, show q0 ≤ x ↔ ¬ (x < q0) by omega]
    have hPl : Pleft.card ≤ a + 1 := by
      have hsub : Pleft ⊆ Finset.range (a + 1) := by
        intro x hx
        have hle : x ≤ a := Finset.le_max' Ppre x hx
        exact Finset.mem_range.mpr (by omega)
      exact (Finset.card_le_card hsub).trans (by simp)
    have hPr : Pright.card ≤ (L - q0 + 1) / 2 := by
      apply indep_interval_card_le L q0 L Pright (Nat.sub_le L q0)
      · intro x hx; rw [Finset.mem_filter] at hx
        exact Finset.mem_Ico.mpr ⟨hx.2, Finset.mem_range.mp (hPsub hx.1)⟩
      · intro x hx hx1; exact hPind x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx1).1
    have hQr : Q.card ≤ (L - q0 + 1) / 2 := by
      apply indep_interval_card_le L q0 L Q (Nat.sub_le L q0)
      · intro y hy
        exact Finset.mem_Ico.mpr ⟨Finset.min'_le Q y hy, Finset.mem_range.mp (hQsub hy)⟩
      · exact hQind
    have hPcard : P.card ≤ Pleft.card + Pright.card := by
      calc P.card = (Pleft ∪ Pright).card := by rw [hPsplit]
        _ ≤ Pleft.card + Pright.card := Finset.card_union_le _ _
    have hq_le : q0 ≤ L := by omega
    omega

/-! ### Section 2: Path Surgery Helpers -/

/-- Replace the subpath `f i .. f (i + s + 1)` of a `u`-`v` path `f : Fin L -> V` by a disjoint
path `q : Fin (s + 1) -> V` (length `s`), producing a `u`-`v` path of length `L`. -/
theorem hasPath_replace_subpath {V : Type*} {G : SimpleGraph V} {u v : V} {L s : ℕ}
    (hL : 2 ≤ L)
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hf0 : f ⟨0, by omega⟩ = u) (hflast : f ⟨L - 1, by omega⟩ = v)
    (hfadj : ∀ j : Fin (L - 1), G.Adj (f ⟨j.val, by omega⟩) (f ⟨j.val + 1, by omega⟩))
    (q : Fin (s + 1) → V) (hqinj : Function.Injective q)
    (hdisj : ∀ a : Fin (s + 1), ∀ b : Fin L, q a ≠ f b)
    (i : ℕ) (hi : i + s + 1 < L)
    (hleft : G.Adj (f ⟨i, by omega⟩) (q ⟨0, by omega⟩))
    (hright : G.Adj (q ⟨s, by omega⟩) (f ⟨i + s + 1, hi⟩))
    (hqadj : ∀ j : Fin s, G.Adj (q ⟨j.val, by omega⟩) (q ⟨j.val + 1, by omega⟩)) :
    HasPath G u v L := by
  let g : Fin (L + 1) → V := fun t =>
    if h1 : t.val ≤ i then f ⟨t.val, by omega⟩
    else if h2 : t.val ≤ i + s + 1 then q ⟨t.val - (i + 1), by omega⟩
    else f ⟨t.val - 1, by omega⟩
  have hg0 : g 0 = u := by
    dsimp only [g]; rw [dif_pos (by simp)]; exact hf0
  have hglast : g (Fin.last L) = v := by
    dsimp only [g]
    have h1 : ¬ ((Fin.last L).val ≤ i) := by simp [Fin.last]; omega
    have h2 : ¬ ((Fin.last L).val ≤ i + s + 1) := by simp [Fin.last]; omega
    rw [dif_neg h1, dif_neg h2]
    simpa [Fin.last] using hflast
  rw [← hg0, ← hglast]
  apply hasPath_of_fin_adj g
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [g] at hab
    split_ifs at hab with ha1 hb1 hb2 ha2 hb1' hb2' hb1'' hb2''
    · exact Fin.ext (Fin.mk.inj (hfinj hab))
    · exact absurd hab.symm (hdisj _ _)
    · have := Fin.mk.inj (hfinj hab); omega
    · exact absurd hab (hdisj _ _)
    · have := Fin.mk.inj (hqinj hab); exact Fin.ext (by omega)
    · exact absurd hab (hdisj _ _)
    · have := Fin.mk.inj (hfinj hab); omega
    · exact absurd hab.symm (hdisj _ _)
    · have := Fin.mk.inj (hfinj hab); exact Fin.ext (by omega)
  · intro t
    have ht := t.isLt
    dsimp only [g]
    have htc : t.castSucc.val = t.val := rfl
    have hts : t.succ.val = t.val + 1 := rfl
    by_cases h1 : t.val < i
    · rw [dif_pos (by omega), dif_pos (by omega)]
      exact hfadj ⟨t.val, by omega⟩
    · by_cases h2 : t.val = i
      · rw [dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
        have heq1 : (⟨t.castSucc.val, by omega⟩ : Fin L) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
        have heq2 : (⟨t.succ.val - (i + 1), by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq1, heq2]; exact hleft
      · by_cases h3 : t.val < i + s + 1
        · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
          have heq1 : (⟨t.castSucc.val - (i + 1), by omega⟩ : Fin (s + 1)) =
              ⟨t.val - (i + 1), by omega⟩ := rfl
          have heq2 : (⟨t.succ.val - (i + 1), by omega⟩ : Fin (s + 1)) =
              ⟨(t.val - (i + 1)) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq1, heq2]
          exact hqadj ⟨t.val - (i + 1), by omega⟩
        · by_cases h4 : t.val = i + s + 1
          · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)]
            have heq1 : (⟨t.castSucc.val - (i + 1), by omega⟩ : Fin (s + 1)) = ⟨s, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have heq2 : (⟨t.succ.val - 1, by omega⟩ : Fin L) = ⟨i + s + 1, hi⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq1, heq2]; exact hright
          · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            have heq1 : (⟨t.castSucc.val - 1, by omega⟩ : Fin L) = ⟨t.val - 1, by omega⟩ := rfl
            have heq2 : (⟨t.succ.val - 1, by omega⟩ : Fin L) = ⟨(t.val - 1) + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq1, heq2]
            exact hfadj ⟨t.val - 1, by omega⟩

/-- Extend a path inside a subset disjoint from `{u, v}` by attaching `u` at the start and `v` at the end. -/
theorem hasPath_extend_ends {V : Type*} {G : SimpleGraph V} {u v a b : V} {s : ℕ}
    (huv : u ≠ v) (q : Fin (s + 1) → V) (hqinj : Function.Injective q)
    (hq0 : q 0 = a) (hqlast : q (Fin.last s) = b)
    (hqadj : ∀ j : Fin s, G.Adj (q j.castSucc) (q j.succ))
    (hnotu : ∀ j, q j ≠ u) (hnotv : ∀ j, q j ≠ v)
    (hua : G.Adj u a) (hbv : G.Adj b v) :
    HasPath G u v (s + 2) := by
  let g : Fin (s + 2 + 1) → V := fun t =>
    if h0 : t.val = 0 then u
    else if hlast : t.val = s + 2 then v
    else q ⟨t.val - 1, by omega⟩
  have hg0 : g 0 = u := by dsimp only [g]; rw [dif_pos (by simp)]
  have hglast : g (Fin.last (s + 2)) = v := by
    dsimp only [g]; rw [dif_neg (by simp [Fin.last]), dif_pos (by simp [Fin.last])]
  rw [← hg0, ← hglast]
  apply hasPath_of_fin_adj g
  · intro x y hxy
    have hx := x.isLt; have hy := y.isLt
    dsimp only [g] at hxy
    split_ifs at hxy with hx0 hy0 hyl hy0' hyl' hxlast hy0'' hyl''
    · exact Fin.ext (by omega)
    · exact absurd hxy huv
    · exact absurd hxy.symm (hnotu _)
    · exact absurd hxy.symm huv
    · exact Fin.ext (by omega)
    · exact absurd hxy.symm (hnotv _)
    · exact absurd hxy (hnotu _)
    · exact absurd hxy (hnotv _)
    · have := Fin.mk.inj (hqinj hxy); exact Fin.ext (by omega)
  · intro t
    have ht := t.isLt
    dsimp only [g]
    by_cases ht0 : t.val = 0
    · rw [dif_pos (by simp [ht0]), dif_neg (by simp [Fin.succ]),
        dif_neg (by simp [Fin.succ]; omega)]
      have heq : (⟨t.succ.val - 1, by simp [Fin.succ]; omega⟩ : Fin (s + 1)) = 0 := Fin.ext (by simp [Fin.succ, ht0])
      rw [heq, hq0]; exact hua
    · by_cases htlast : t.val = s + 1
      · rw [dif_neg (by simp [ht0]), dif_neg (by simp; omega),
          dif_neg (by simp [Fin.succ]), dif_pos (by simp [Fin.succ, htlast])]
        have heq : (⟨t.castSucc.val - 1, by simp; omega⟩ : Fin (s + 1)) = Fin.last s :=
          Fin.ext (by simp [Fin.last, htlast])
        rw [heq, hqlast]; exact hbv
      · rw [dif_neg (by simp [ht0]), dif_neg (by simp; omega),
          dif_neg (by simp [Fin.succ]), dif_neg (by simp [Fin.succ]; omega)]
        have heq1 : (⟨t.castSucc.val - 1, by simp; omega⟩ : Fin (s + 1)) =
            (⟨t.val - 1, by omega⟩ : Fin s).castSucc := Fin.ext (by simp)
        have heq2 : (⟨t.succ.val - 1, by simp [Fin.succ]; omega⟩ : Fin (s + 1)) =
            (⟨t.val - 1, by omega⟩ : Fin s).succ := Fin.ext (by simp [Fin.succ]; omega)
        rw [heq1, heq2]; exact hqadj ⟨t.val - 1, by omega⟩

/-- Lift a `HasPath` from an induced subgraph `G.induce S` to `G`. -/
theorem hasPath_of_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : S} {L : ℕ} (hp : HasPath (G.induce S) u v L) :
    HasPath G u.val v.val L := by
  obtain ⟨f, hfinj, hf0, hflast, hfadj⟩ := exists_fin_of_hasPath hp
  rw [← hf0, ← hflast]
  exact hasPath_of_fin_adj (fun i => (f i).val) (Subtype.val_injective.comp hfinj) hfadj

/-- Prepend a single vertex `u` to a path `a -> v` avoiding `u`. -/
theorem hasPath_cons_left {V : Type*} {G : SimpleGraph V} {u a v : V} {L : ℕ}
    (hua : G.Adj u a) (hp : HasPath G a v L)
    (q : Fin (L + 1) → V) (hqinj : Function.Injective q)
    (hq0 : q 0 = a) (hqlast : q (Fin.last L) = v)
    (hqadj : ∀ j : Fin L, G.Adj (q j.castSucc) (q j.succ))
    (hnotu : ∀ j, q j ≠ u) :
    HasPath G u v (L + 1) := by
  let _ := hp
  let g : Fin (L + 1 + 1) → V := fun t =>
    if h0 : t.val = 0 then u else q ⟨t.val - 1, by omega⟩
  have hg0 : g 0 = u := by dsimp only [g]; rw [dif_pos (by simp)]
  have hglast : g (Fin.last (L + 1)) = v := by
    dsimp only [g]; rw [dif_neg (by simp [Fin.last])]
    have heq : (⟨(Fin.last (L + 1)).val - 1, by omega⟩ : Fin (L + 1)) = Fin.last L :=
      Fin.ext (by simp [Fin.last])
    rw [heq]; exact hqlast
  rw [← hg0, ← hglast]
  apply hasPath_of_fin_adj g
  · intro x y hxy
    have hx := x.isLt; have hy := y.isLt
    dsimp only [g] at hxy
    split_ifs at hxy with hx0 hy0 hy0'
    · exact Fin.ext (by omega)
    · exact absurd hxy.symm (hnotu _)
    · exact absurd hxy (hnotu _)
    · have := Fin.mk.inj (hqinj hxy); exact Fin.ext (by omega)
  · intro t
    have ht := t.isLt
    dsimp only [g]
    by_cases ht0 : t.val = 0
    · rw [dif_pos (by simp [ht0]), dif_neg (by simp [Fin.succ])]
      have heq : (⟨t.succ.val - 1, by simp [Fin.succ]; omega⟩ : Fin (L + 1)) = 0 := Fin.ext (by simp [Fin.succ, ht0])
      rw [heq, hq0]; exact hua
    · rw [dif_neg (by simp [ht0]), dif_neg (by simp [Fin.succ])]
      have heq1 : (⟨t.castSucc.val - 1, by simp⟩ : Fin (L + 1)) =
          (⟨t.val - 1, by omega⟩ : Fin L).castSucc := Fin.ext (by simp)
      have heq2 : (⟨t.succ.val - 1, by simp [Fin.succ]; omega⟩ : Fin (L + 1)) =
          (⟨t.val - 1, by omega⟩ : Fin L).succ := Fin.ext (by simp [Fin.succ]; omega)
      rw [heq1, heq2]; exact hqadj ⟨t.val - 1, by omega⟩

/-- Helper: degree of `x ∈ S` in `G.induce S` equals `(G.neighborFinset x ∩ S).card`. -/
theorem card_subtype_mem_finset {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype.card {x : V // x ∈ (S : Set V)} = S.card := by
  simp [Fintype.card_coe]

theorem degree_induce_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] (x : {v : V // v ∈ (S : Set V)}) :
    (G.induce (S : Set V)).degree x = (G.neighborFinset x.val ∩ S).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun y _ => y.val)
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hy, y.2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro y hy
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
    refine ⟨⟨y, hy.2⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hy.1, rfl⟩

/-! ### Section 3: Williamson (1977) Panconnectivity Theorem -/

/-- Williamson theorem (1977): Every finite simple graph `G` of order `n >= 4` with
minimum degree `delta(G) >= (n + 1) / 2 + 1` (i.e. `>= (n + 2) / 2`) is panconnected:
for every `u != v` and every `L` with `2 <= L <= n - 1`, `HasPath G u v L`. -/
theorem williamson_panconnected :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 4 ≤ n →
      (∀ v : V, (n + 1) / 2 + 1 ≤ G.degree v) →
      ∀ u v : V, u ≠ v → ∀ L : ℕ, 2 ≤ L → L ≤ n - 1 → HasPath G u v L := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hcard hn hdeg u v huv
    -- Helper: length 2
    have hL2 : HasPath G u v 2 := by
      have hu := hdeg u
      have hv := hdeg v
      have hinter : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hdisj := Finset.disjoint_iff_inter_eq_empty.mpr hempty
        have hsum := Finset.card_union_of_disjoint hdisj
        have hle : (G.neighborFinset u ∪ G.neighborFinset v).card ≤ n := by
          calc (G.neighborFinset u ∪ G.neighborFinset v).card ≤ (Finset.univ : Finset V).card :=
              Finset.card_le_univ _
            _ = n := by simp [hcard]
        rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hsum
        omega
      obtain ⟨w, hw⟩ := hinter
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
      have hwu : w ≠ u := (G.ne_of_adj hw.1).symm
      have hwv : w ≠ v := (G.ne_of_adj hw.2).symm
      let f : Fin 3 → V := ![u, w, v]
      have hf0 : f 0 = u := rfl
      have hf2 : f (Fin.last 2) = v := rfl
      rw [← hf0, ← hf2]
      apply hasPath_of_fin_adj f
      · intro a b hab; fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
        · exact absurd hab hwu.symm
        · exact absurd hab huv
        · exact absurd hab hwu
        · exact absurd hab hwv
        · exact absurd hab huv.symm
        · exact absurd hab hwv.symm
      · intro i; fin_cases i
        · exact hw.1
        · exact hw.2.symm
    -- Helper: length 3
    have hL3 : HasPath G u v 3 := by
      have hu := hdeg u
      have hne_x : ((G.neighborFinset u).erase v).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have h1 : (G.neighborFinset u).card - 1 ≤ ((G.neighborFinset u).erase v).card :=
          Finset.pred_card_le_card_erase
        rw [hempty, Finset.card_empty, SimpleGraph.card_neighborFinset_eq_degree] at h1
        omega
      obtain ⟨x, hx⟩ := hne_x
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
      have hxu : x ≠ u := (G.ne_of_adj hx.2).symm
      have hxv : x ≠ v := hx.1
      have hxdeg := hdeg x
      have hvdeg := hdeg v
      have hinter : ((G.neighborFinset x ∩ G.neighborFinset v).erase u).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hcard_inter : (G.neighborFinset x ∩ G.neighborFinset v).card ≤ 1 := by
          have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset x ∩ G.neighborFinset v) (a := u)
          rw [hempty, Finset.card_empty] at h1; omega
        have hiu := Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset v)
        have hle : (G.neighborFinset x ∪ G.neighborFinset v).card ≤ n := by
          calc (G.neighborFinset x ∪ G.neighborFinset v).card ≤ (Finset.univ : Finset V).card :=
              Finset.card_le_univ _
            _ = n := by simp [hcard]
        rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hiu
        omega
      obtain ⟨y, hy⟩ := hinter
      rw [Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        SimpleGraph.mem_neighborFinset] at hy
      have hyu : y ≠ u := hy.1
      have hyx : y ≠ x := (G.ne_of_adj hy.2.1).symm
      have hyv : y ≠ v := (G.ne_of_adj hy.2.2).symm
      let f : Fin 4 → V := ![u, x, y, v]
      have hf0 : f 0 = u := rfl
      have hf3 : f (Fin.last 3) = v := rfl
      rw [← hf0, ← hf3]
      apply hasPath_of_fin_adj f
      · intro a b hab; fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
        · exact absurd hab hxu.symm
        · exact absurd hab hyu.symm
        · exact absurd hab huv
        · exact absurd hab hxu
        · exact absurd hab hyx.symm
        · exact absurd hab hxv
        · exact absurd hab hyu
        · exact absurd hab hyx
        · exact absurd hab hyv
        · exact absurd hab huv.symm
        · exact absurd hab hxv.symm
        · exact absurd hab hyv.symm
      · intro i; fin_cases i
        · exact hx.2
        · exact hy.2.1
        · exact hy.2.2.symm
    -- Helper: length n - 1 by Ore Hamilton-connected
    have hLmax : HasPath G u v (n - 1) := by
      have := ore_hamilton_connected G (by omega) (fun x y _ _ => by
        have hx := hdeg x; have hy := hdeg y; omega) u v huv
      rwa [hcard] at this
    -- Base n = 4
    by_cases hn4 : n = 4
    · intro L hL2_le hL_le
      have hcases : L = 2 ∨ L = 3 := by omega
      rcases hcases with rfl | rfl
      · exact hL2
      · exact hL3
    -- Odd n >= 5: delete any w ∉ {u, v} and apply IH!
    by_cases hodd : Odd n
    · intro L hL2_le hL_le
      by_cases hLeq : L = n - 1
      · rw [hLeq]; exact hLmax
      have hex_w : ((Finset.univ.erase u).erase v).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.erase u) (a := v)
        have h2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset V)) (a := u)
        rw [hempty, Finset.card_empty] at h1
        rw [Finset.card_univ, hcard] at h2
        omega
      obtain ⟨w, hw⟩ := hex_w
      rw [Finset.mem_erase, Finset.mem_erase] at hw
      classical
      let S : Finset V := Finset.univ.erase w
      have hScard : Fintype.card {x : V // x ∈ (S : Set V)} = n - 1 := by
        rw [card_subtype_mem_finset S]; simp [S, hcard]
      have hSdeg : ∀ x : {x : V // x ∈ (S : Set V)},
          ((n - 1) + 1) / 2 + 1 ≤ (G.induce (S : Set V)).degree x := by
        intro x
        rw [degree_induce_eq G S x]
        have hsub : (G.neighborFinset x.val).erase w ⊆ G.neighborFinset x.val ∩ S := by
          intro y hy
          rw [Finset.mem_erase] at hy
          exact Finset.mem_inter.mpr ⟨hy.2, Finset.mem_erase.mpr ⟨hy.1, Finset.mem_univ _⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.pred_card_le_card_erase (s := G.neighborFinset x.val) (a := w)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
        have hxdeg := hdeg x.val
        obtain ⟨k, hk⟩ := hodd
        omega
      have huS : u ∈ (S : Set V) := Finset.mem_erase.mpr ⟨hw.2.1.symm, Finset.mem_univ _⟩
      have hvS : v ∈ (S : Set V) := Finset.mem_erase.mpr ⟨hw.1.symm, Finset.mem_univ _⟩
      have hpS := ih (n - 1) (by omega) (G.induce (S : Set V)) hScard (by omega) hSdeg
        ⟨u, huS⟩ ⟨v, hvS⟩ (fun h => huv (congrArg Subtype.val h)) L hL2_le (by omega)
      exact hasPath_of_induce hpS
    -- Even n = 2*k >= 6
    have heven : Even n := Nat.not_odd_iff_even.mp hodd
    obtain ⟨k, hk⟩ := heven
    have hk3 : 3 ≤ k := by omega
    -- Also length n - 2 by deleting any w ∉ {u, v} and applying Ore-HC!
    have hLn2 : HasPath G u v (n - 2) := by
      have hex_w : ((Finset.univ.erase u).erase v).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.erase u) (a := v)
        have h2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset V)) (a := u)
        rw [hempty, Finset.card_empty] at h1
        rw [Finset.card_univ, hcard] at h2
        omega
      obtain ⟨w, hw⟩ := hex_w
      rw [Finset.mem_erase, Finset.mem_erase] at hw
      classical
      let S : Finset V := Finset.univ.erase w
      have hScard : Fintype.card {x : V // x ∈ (S : Set V)} = n - 1 := by
        rw [card_subtype_mem_finset S]; simp [S, hcard]
      have hSore : ∀ x y : {x : V // x ∈ (S : Set V)}, x ≠ y →
          ¬ (G.induce (S : Set V)).Adj x y →
          Fintype.card {x : V // x ∈ (S : Set V)} + 1 ≤
            (G.induce (S : Set V)).degree x + (G.induce (S : Set V)).degree y := by
        intro x y _ _
        rw [hScard, degree_induce_eq G S x, degree_induce_eq G S y]
        have hsub1 : (G.neighborFinset x.val).erase w ⊆ G.neighborFinset x.val ∩ S := by
          intro z hz; rw [Finset.mem_erase] at hz
          exact Finset.mem_inter.mpr ⟨hz.2, Finset.mem_erase.mpr ⟨hz.1, Finset.mem_univ _⟩⟩
        have hsub2 : (G.neighborFinset y.val).erase w ⊆ G.neighborFinset y.val ∩ S := by
          intro z hz; rw [Finset.mem_erase] at hz
          exact Finset.mem_inter.mpr ⟨hz.2, Finset.mem_erase.mpr ⟨hz.1, Finset.mem_univ _⟩⟩
        have h1 := (Finset.pred_card_le_card_erase (s := G.neighborFinset x.val) (a := w)).trans
          (Finset.card_le_card hsub1)
        have h2 := (Finset.pred_card_le_card_erase (s := G.neighborFinset y.val) (a := w)).trans
          (Finset.card_le_card hsub2)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h1 h2
        have hxdeg := hdeg x.val; have hydeg := hdeg y.val
        omega
      have huS : u ∈ (S : Set V) := Finset.mem_erase.mpr ⟨hw.2.1.symm, Finset.mem_univ _⟩
      have hvS : v ∈ (S : Set V) := Finset.mem_erase.mpr ⟨hw.1.symm, Finset.mem_univ _⟩
      have hpS := ore_hamilton_connected (G.induce (S : Set V)) (by rw [hScard]; omega) hSore
        ⟨u, huS⟩ ⟨v, hvS⟩ (fun h => huv (congrArg Subtype.val h))
      rw [hScard, show n - 1 - 1 = n - 2 by omega] at hpS
      exact hasPath_of_induce hpS
    -- Upward induction on L from 2 to n - 1!
    intro L hL2_le hL_le
    induction L with
    | zero => omega
    | succ L' ihL =>
      set L := L' + 1
      by_cases hL_small : L = 2
      · rw [hL_small]; exact hL2
      by_cases hL_3 : L = 3
      · rw [hL_3]; exact hL3
      by_cases hL_top : L = n - 1
      · rw [hL_top]; exact hLmax
      by_cases hL_n2 : L = n - 2
      · rw [hL_n2]; exact hLn2
      -- Now 4 <= L <= n - 3 (so k >= 4, n >= 8)
      have hL4 : 4 ≤ L := by omega
      have hL_hi : L ≤ n - 3 := by omega
      have hprev : HasPath G u v (L - 1) := ihL (by omega) (by omega)
      obtain ⟨f0, hf0inj, hf0u, hf0v, hf0adj⟩ := exists_fin_of_hasPath hprev
      let f : Fin L → V := fun i => f0 ⟨i.val, by omega⟩
      have hfinj : Function.Injective f := fun a b hab => Fin.ext (Fin.mk.inj (hf0inj hab))
      have hfu : f ⟨0, by omega⟩ = u := hf0u
      have hfv : f ⟨L - 1, by omega⟩ = v := by
        dsimp only [f]
        have heq : (⟨L - 1, by omega⟩ : Fin (L - 1 + 1)) = Fin.last (L - 1) :=
          Fin.ext (by simp [Fin.last])
        rw [heq]; exact hf0v
      have hfadj : ∀ j : Fin (L - 1), G.Adj (f ⟨j.val, by omega⟩) (f ⟨j.val + 1, by omega⟩) :=
        fun j => hf0adj j
      -- Suppose for contradiction ¬ HasPath G u v L
      by_contra hnoL
      let Pset : Finset V := Finset.univ.image f
      let R : Finset V := Finset.univ \ Pset
      have hPcard : Pset.card = L := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      have hRcard : R.card = n - L := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hPcard]
      set r := n - L
      have hr3 : 3 ≤ r := by omega
      have hPR_disj : ∀ z ∈ R, ∀ i : Fin L, z ≠ f i := by
        intro z hz i heq
        have hznot : z ∉ Pset := (Finset.mem_sdiff.mp hz).2
        exact hznot (heq ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
      -- Helper: indices on P adjacent to z
      let NP : V → Finset ℕ := fun z =>
        (Finset.range L).filter (fun i => ∃ hi : i < L, G.Adj z (f ⟨i, hi⟩))
      have hNP_card : ∀ z : V, (NP z).card = (G.neighborFinset z ∩ Pset).card := by
        intro z
        apply Finset.card_bij (fun i hi =>
          let hlt : i < L := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          f ⟨i, hlt⟩)
        · intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          obtain ⟨hlt, hadj⟩ := hi.2
          exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj,
            Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
        · intro a _ b _ h; exact Fin.mk.inj (hfinj h)
        · intro y hy
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy.2
          refine ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, ⟨i.isLt, hy.1⟩⟩, by simp⟩
      have hdeg_split : ∀ z : V, G.degree z = (NP z).card + (G.neighborFinset z ∩ R).card := by
        intro z
        rw [hNP_card z, ← SimpleGraph.card_neighborFinset_eq_degree]
        have hpart : G.neighborFinset z = (G.neighborFinset z ∩ Pset) ∪ (G.neighborFinset z ∩ R) := by
          ext y; simp only [R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
            true_and]; tauto
        have hdisj : Disjoint (G.neighborFinset z ∩ Pset) (G.neighborFinset z ∩ R) := by
          rw [Finset.disjoint_left]; intro y h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
        exact (congrArg Finset.card hpart).trans (Finset.card_union_of_disjoint hdisj)
      -- Step 1: No z ∈ R has two consecutive neighbors on P!
      have hNP_ind : ∀ z ∈ R, ∀ i ∈ NP z, i + 1 ∉ NP z := by
        intro z hz i hi hi1
        rw [Finset.mem_filter, Finset.mem_range] at hi hi1
        obtain ⟨hi_lt, hadj1⟩ := hi.2
        obtain ⟨hi1_lt, hadj2⟩ := hi1.2
        apply hnoL
        exact hasPath_replace_subpath (by omega) f hfinj hfu hfv hfadj
          (fun _ : Fin 1 => z) (fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega))
          (fun _ b => hPR_disj z hz b) i hi1_lt hadj1.symm hadj2 (fun j => Fin.elim0 j)
      have hNP_le : ∀ z ∈ R, (NP z).card ≤ (L + 1) / 2 := by
        intro z hz
        have hsub : NP z ⊆ Finset.Ico 0 L := by
          intro i hi; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩
        have h1 := indep_interval_card_le L 0 L (NP z) (by omega) hsub (hNP_ind z hz)
        simpa using h1
      -- Helper: if a, b ∈ R have a path of length s inside R, then NP a and NP b forbid |x - y| = s + 1!
      have hforb_path : ∀ {s : ℕ} {a b : V} (ha : a ∈ R) (hb : b ∈ R),
          HasPath (G.induce (R : Set V)) ⟨a, ha⟩ ⟨b, hb⟩ s →
          ∀ x ∈ NP a, ∀ y ∈ NP b, Int.natAbs ((x : ℤ) - y) ≠ s + 1 := by
        intro s a b ha hb hp x hx y hy habs
        rw [Finset.mem_filter, Finset.mem_range] at hx hy
        obtain ⟨hx_lt, hax⟩ := hx.2
        obtain ⟨hy_lt, hby⟩ := hy.2
        obtain ⟨q0, hq0inj, hq0a, hq0b, hq0adj⟩ := exists_fin_of_hasPath hp
        apply hnoL
        by_cases hxy : x ≤ y
        · have hyx : y = x + s + 1 := by omega
          exact hasPath_replace_subpath (by omega) f hfinj hfu hfv hfadj
            (fun j => (q0 j).val) (Subtype.val_injective.comp hq0inj)
            (fun j t => hPR_disj (q0 j).val (q0 j).2 t)
            x (by omega) (by have h0 : (⟨0, by omega⟩ : Fin (s + 1)) = 0 := rfl; rw [h0, hq0a]; exact hax.symm)
            (by
              have hql : (q0 ⟨s, by omega⟩).val = b := by
                have : (⟨s, by omega⟩ : Fin (s + 1)) = Fin.last s := Fin.ext (by simp [Fin.last])
                rw [this, hq0b]
              rw [hql]
              have : (⟨x + s + 1, by omega⟩ : Fin L) = ⟨y, hy_lt⟩ := Fin.ext (by dsimp; omega)
              rw [this]; exact hby)
            (fun j => hq0adj j)
        · have hxy' : x = y + s + 1 := by omega
          -- Reverse q0 to go from b to a!
          let qrev : Fin (s + 1) → V := fun j => (q0 ⟨s - j.val, by omega⟩).val
          have hqrev_inj : Function.Injective qrev := fun i1 i2 heq => by
            have h1 := Fin.mk.inj (hq0inj (Subtype.ext heq))
            have hi1 := i1.isLt; have hi2 := i2.isLt
            exact Fin.ext (by omega)
          exact hasPath_replace_subpath (by omega) f hfinj hfu hfv hfadj
            qrev hqrev_inj (fun j t => hPR_disj (q0 _).val (q0 _).2 t)
            y (by omega)
            (by
              dsimp only [qrev]
              have : (⟨s - 0, by omega⟩ : Fin (s + 1)) = Fin.last s := Fin.ext (by simp [Fin.last])
              rw [this, hq0b]; exact hby.symm)
            (by
              dsimp only [qrev]
              have h0 : (⟨s - s, by omega⟩ : Fin (s + 1)) = 0 := Fin.ext (by simp)
              rw [h0, hq0a]
              have : (⟨y + s + 1, by omega⟩ : Fin L) = ⟨x, hx_lt⟩ := Fin.ext (by dsimp; omega)
              rw [this]; exact hax)
            (fun j => by
              have hj := j.isLt
              dsimp only [qrev]
              have h1 : (⟨s - j.val, by omega⟩ : Fin (s + 1)) =
                  (⟨s - (j.val + 1), by omega⟩ : Fin s).succ := Fin.ext (by simp; omega)
              have h2 : (⟨s - (j.val + 1), by omega⟩ : Fin (s + 1)) =
                  (⟨s - (j.val + 1), by omega⟩ : Fin s).castSucc := Fin.ext (by simp)
              rw [h1, h2]
              exact (hq0adj ⟨s - (j.val + 1), by omega⟩).symm)
      -- Helper: given a subset T ⊆ R of size t >= 4 satisfying Williamson hypothesis,
      -- if L <= k + 1? Better: split on (1) L <= k vs (2) k + 1 <= L, and Even L vs Odd L!
      -- Helper: panconnected subset T ⊆ R (card t >= 4, min deg >= (t+1)/2 + 1) + forbidden-shift kill when r_T >= 3 and L >= t + 1
      -- Clean reusable killer for Subcase 2: given T ⊆ R with 3 <= t <= L - 1,
      -- if G[T] has an edge a ~ b AND all paths of lengths 2..t-1 between a, b,
      -- then (NP a).card + (NP b).card <= L - t + 2!
      have hshift_bound : ∀ (T : Finset V) (hTR : T ⊆ R) (hT3 : 3 ≤ T.card) (hTL : T.card + 1 ≤ L)
          (a b : V) (ha : a ∈ T) (hb : b ∈ T) (hab : G.Adj a b)
          (hpan : ∀ s : ℕ, 2 ≤ s → s ≤ T.card - 1 →
            HasPath (G.induce (T : Set V)) ⟨a, ha⟩ ⟨b, hb⟩ s)
          (ha_ne : (NP a).Nonempty) (hb_ne : (NP b).Nonempty),
          (NP a).card + (NP b).card ≤ L - T.card + 2 := by
        intro T hTR hT3 hTL a b ha hb hab hpan ha_ne hb_ne
        apply forbidden_shift_sum_le hT3 hTL (NP a) (NP b)
          (Finset.filter_subset _ _) (Finset.filter_subset _ _) ha_ne hb_ne
          (hNP_ind a (hTR ha)) (hNP_ind b (hTR hb))
        intro x hx y hy ⟨hge2, hleT⟩
        set s := Int.natAbs ((x : ℤ) - y) - 1
        have hs1 : 1 ≤ s := by omega
        have hsT : s ≤ T.card - 1 := by omega
        have hpathR : HasPath (G.induce (R : Set V)) ⟨a, hTR ha⟩ ⟨b, hTR hb⟩ s := by
          by_cases hs_eq1 : s = 1
          · rw [hs_eq1]
            let g : Fin 2 → {v : V // v ∈ (R : Set V)} := ![⟨a, hTR ha⟩, ⟨b, hTR hb⟩]
            have hg0 : g 0 = ⟨a, hTR ha⟩ := rfl
            have hg1 : g (Fin.last 1) = ⟨b, hTR hb⟩ := rfl
            rw [← hg0, ← hg1]
            apply hasPath_of_fin_adj g
            · intro i j hij; fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
              · exact absurd hij (G.ne_of_adj hab)
              · exact absurd hij (G.ne_of_adj hab).symm
            · intro i; fin_cases i; exact hab
          · have hpT := hpan s (by omega) hsT
            obtain ⟨q, hqinj, hq0, hqlast, hqadj⟩ := exists_fin_of_hasPath hpT
            let qR : Fin (s + 1) → {v : V // v ∈ (R : Set V)} := fun j => ⟨(q j).val, hTR (q j).2⟩
            have hqR0 : qR 0 = ⟨a, hTR ha⟩ := Subtype.ext (congrArg (Subtype.val : {v : V // v ∈ (T : Set V)} → V) hq0)
            have hqRlast : qR (Fin.last s) = ⟨b, hTR hb⟩ := Subtype.ext (congrArg (Subtype.val : {v : V // v ∈ (T : Set V)} → V) hqlast)
            rw [← hqR0, ← hqRlast]
            exact hasPath_of_fin_adj qR (fun i j hij => hqinj (Subtype.ext (congrArg (Subtype.val : {v : V // v ∈ (R : Set V)} → V) hij))) hqadj
        exact hforb_path (hTR ha) (hTR hb) hpathR x hx y hy (by omega)
      -- Helper: lower bound on (NP z).card for z ∈ R: (NP z).card >= (k + 1) - (r - 1) = L - k + 2
      have hNP_lb : ∀ z ∈ R, L + 2 ≤ k + (NP z).card := by
        intro z hz
        have h1 := hdeg_split z
        have h2 := hdeg z
        have h3 : (G.neighborFinset z ∩ R).card ≤ r - 1 := by
          have hsub : G.neighborFinset z ∩ R ⊆ R.erase z := by
            intro w hw
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
            exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.1).symm, hw.2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hz, hRcard] at hc
          exact hc
        omega
      -- Helper: any subset T ⊆ R with 4 <= t < n and min deg >= (t+1)/2 + 1 gives contradiction
      -- if L <= k and u, v have distinct neighbors in T (wait: handle both Even L and Odd L cleanly!)
      classical
      by_cases hLeven : Even L
      · -- Case Even L = 2*a: EVERY z ∈ R has (NP z).card <= a, so G[R] satisfies Williamson IH!
        obtain ⟨a, haL⟩ := hLeven
        have hr4 : 4 ≤ r := by omega
        have hRdeg : ∀ x : {v : V // v ∈ (R : Set V)},
            (r + 1) / 2 + 1 ≤ (G.induce (R : Set V)).degree x := by
          intro x
          rw [degree_induce_eq G R x]
          have h1 := hdeg_split x.val
          have h2 := hdeg x.val
          have h3 := hNP_le x.val x.2
          omega
        have hRpan := ih r (by omega) (G.induce (R : Set V)) (by rw [card_subtype_mem_finset R, hRcard]) hr4 hRdeg
        by_cases hL_le_k : L ≤ k
        · -- Subcase 1 (Even L <= k): |N(u) ∩ R| >= 2 and |N(v) ∩ R| >= 2
          have huR : 2 ≤ (G.neighborFinset u ∩ R).card := by
            have h1 := hdeg_split u; have h2 := hdeg u
            have h3 : (NP u).card ≤ L - 1 := by
              have hsub : NP u ⊆ (Finset.range L).erase 0 := by
                intro i hi
                rw [Finset.mem_filter] at hi
                refine Finset.mem_erase.mpr ⟨?_, hi.1⟩
                intro h0; obtain ⟨hlt, hadj⟩ := hi.2
                have : (⟨i, hlt⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext h0
                rw [this, hfu] at hadj; exact G.ne_of_adj hadj rfl
              have hc := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hc
              exact hc
            omega
          have hvR : 2 ≤ (G.neighborFinset v ∩ R).card := by
            have h1 := hdeg_split v; have h2 := hdeg v
            have h3 : (NP v).card ≤ L - 1 := by
              have hsub : NP v ⊆ (Finset.range L).erase (L - 1) := by
                intro i hi
                rw [Finset.mem_filter] at hi
                refine Finset.mem_erase.mpr ⟨?_, hi.1⟩
                intro h0; obtain ⟨hlt, hadj⟩ := hi.2
                have : (⟨i, hlt⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext h0
                rw [this, hfv] at hadj; exact G.ne_of_adj hadj rfl
              have hc := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hc
              exact hc
            omega
          obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ R).card)
          have hvb_pos : 0 < ((G.neighborFinset v ∩ R).erase a').card := by
            have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset v ∩ R) (a := a')
            omega
          obtain ⟨b', hb'⟩ := Finset.card_pos.mp hvb_pos
          rw [Finset.mem_erase] at hb'
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha'
          have hb'2 := Finset.mem_inter.mp hb'.2
          rw [SimpleGraph.mem_neighborFinset] at hb'2
          have hpR := hRpan ⟨a', ha'.2⟩ ⟨b', hb'2.2⟩ (fun h => hb'.1 (congrArg Subtype.val h).symm)
            (L - 2) (by omega) (by omega)
          obtain ⟨q, hqinj, hq0, hqlast, hqadj⟩ := exists_fin_of_hasPath hpR
          apply hnoL
          have hres := hasPath_extend_ends huv (fun j => (q j).val)
            (Subtype.val_injective.comp hqinj) (congrArg Subtype.val hq0) (congrArg Subtype.val hqlast)
            hqadj (fun j => hfu ▸ hPR_disj (q j).val (q j).2 ⟨0, by omega⟩)
            (fun j => hfv ▸ hPR_disj (q j).val (q j).2 ⟨L - 1, by omega⟩)
            ha'.1 hb'2.1.symm
          rwa [show L - 2 + 2 = L by omega] at hres
        · -- Subcase 2 (Even L >= k + 1): pick any edge a' ~ b' in R and apply hshift_bound!
          obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
          have hda' := hRdeg ⟨a', ha'⟩
          rw [degree_induce_eq G R ⟨a', ha'⟩] at hda'; dsimp at hda'
          obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a' ∩ R).card)
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb'
          have ha_lb := hNP_lb a' ha'
          have hb_lb := hNP_lb b' hb'.2
          have hbd := hshift_bound R (Finset.Subset.refl R) (by omega) (by omega) a' b' ha' hb'.2 hb'.1
            (fun s hs1 hs2 => hRpan ⟨a', ha'⟩ ⟨b', hb'.2⟩
              (fun h => G.ne_of_adj hb'.1 (congrArg Subtype.val h)) s hs1 (by rw [hRcard] at hs2; exact hs2))
            (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
          rw [hRcard] at hbd
          omega
      · -- Case Odd L = 2*a + 1 (L >= 5)
        have hLodd : Odd L := Nat.not_even_iff_odd.mp hLeven
        obtain ⟨a, haL⟩ := hLodd
        have ha2 : 2 ≤ a := by omega
        let S : Finset V := R.filter (fun z => (NP z).card = a + 1)
        by_cases hSempty : S = ∅
        · -- S = ∅: every z ∈ R has (NP z).card <= a!
          have hNP_le_a : ∀ z ∈ R, (NP z).card ≤ a := by
            intro z hz
            have h1 := hNP_le z hz
            have hne : (NP z).card ≠ a + 1 := by
              intro heq
              have : z ∈ S := Finset.mem_filter.mpr ⟨hz, heq⟩
              rw [hSempty] at this; exact Finset.notMem_empty z this
            omega
          have hRdeg : ∀ x : {v : V // v ∈ (R : Set V)},
              (r + 1) / 2 + 1 ≤ (G.induce (R : Set V)).degree x := by
            intro x
            rw [degree_induce_eq G R x]
            have h1 := hdeg_split x.val; have h2 := hdeg x.val; have h3 := hNP_le_a x.val x.2
            omega
          by_cases hr_eq3 : r = 3
          · -- r = 3: G[R] is K_3! Pick any edge a' ~ b' in R, third vertex c' gives length 2!
            obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
            have hda' := hRdeg ⟨a', ha'⟩
            rw [degree_induce_eq G R ⟨a', ha'⟩] at hda'; dsimp at hda'
            obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a' ∩ R).card)
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb'
            have hne_ab : a' ≠ b' := G.ne_of_adj hb'.1
            have hc_pos : 0 < ((R.erase a').erase b').card := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_ab.symm, hb'.2⟩),
                Finset.card_erase_of_mem ha', hRcard]; omega
            obtain ⟨c', hc'⟩ := Finset.card_pos.mp hc_pos
            rw [Finset.mem_erase, Finset.mem_erase] at hc'
            -- c' has deg >= 3 in R? Wait: (3+1)/2 + 1 = 3 > 2, IMPOSSIBLE!
            have hle2 : (G.neighborFinset a' ∩ R).card ≤ 2 := by
              have hsub : G.neighborFinset a' ∩ R ⊆ R.erase a' := by
                intro w hw; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
                exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.1).symm, hw.2⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem ha', hRcard] at hc; omega
            omega
          · -- r >= 5: apply IH to G[R]!
            have hr4 : 4 ≤ r := by omega
            have hRpan := ih r (by omega) (G.induce (R : Set V)) (by rw [card_subtype_mem_finset R, hRcard]) hr4 hRdeg
            by_cases hL_le_k : L ≤ k
            · have huR : 2 ≤ (G.neighborFinset u ∩ R).card := by
                have h1 := hdeg_split u; have h2 := hdeg u
                have h3 : (NP u).card ≤ L - 1 := by
                  have hsub : NP u ⊆ (Finset.range L).erase 0 := by
                    intro i hi; rw [Finset.mem_filter] at hi
                    refine Finset.mem_erase.mpr ⟨?_, hi.1⟩
                    intro h0; obtain ⟨hlt, hadj⟩ := hi.2
                    have : (⟨i, hlt⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext h0
                    rw [this, hfu] at hadj; exact G.ne_of_adj hadj rfl
                  have hc := Finset.card_le_card hsub
                  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hc
                  exact hc
                omega
              have hvR : 2 ≤ (G.neighborFinset v ∩ R).card := by
                have h1 := hdeg_split v; have h2 := hdeg v
                have h3 : (NP v).card ≤ L - 1 := by
                  have hsub : NP v ⊆ (Finset.range L).erase (L - 1) := by
                    intro i hi; rw [Finset.mem_filter] at hi
                    refine Finset.mem_erase.mpr ⟨?_, hi.1⟩
                    intro h0; obtain ⟨hlt, hadj⟩ := hi.2
                    have : (⟨i, hlt⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext h0
                    rw [this, hfv] at hadj; exact G.ne_of_adj hadj rfl
                  have hc := Finset.card_le_card hsub
                  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hc
                  exact hc
                omega
              obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ R).card)
              have hvb_pos : 0 < ((G.neighborFinset v ∩ R).erase a').card := by
                have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset v ∩ R) (a := a')
                omega
              obtain ⟨b', hb'⟩ := Finset.card_pos.mp hvb_pos
              rw [Finset.mem_erase] at hb'
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha'
              have hb'2 := Finset.mem_inter.mp hb'.2
              rw [SimpleGraph.mem_neighborFinset] at hb'2
              have hpR := hRpan ⟨a', ha'.2⟩ ⟨b', hb'2.2⟩ (fun h => hb'.1 (congrArg Subtype.val h).symm)
                (L - 2) (by omega) (by omega)
              obtain ⟨q, hqinj, hq0, hqlast, hqadj⟩ := exists_fin_of_hasPath hpR
              apply hnoL
              have hres := hasPath_extend_ends huv (fun j => (q j).val)
                (Subtype.val_injective.comp hqinj) (congrArg Subtype.val hq0) (congrArg Subtype.val hqlast)
                hqadj (fun j => hfu ▸ hPR_disj (q j).val (q j).2 ⟨0, by omega⟩)
                (fun j => hfv ▸ hPR_disj (q j).val (q j).2 ⟨L - 1, by omega⟩)
                ha'.1 hb'2.1.symm
              rwa [show L - 2 + 2 = L by omega] at hres
            · obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
              have hda' := hRdeg ⟨a', ha'⟩
              rw [degree_induce_eq G R ⟨a', ha'⟩] at hda'; dsimp at hda'
              obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a' ∩ R).card)
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb'
              have ha_lb := hNP_lb a' ha'
              have hb_lb := hNP_lb b' hb'.2
              have hbd := hshift_bound R (Finset.Subset.refl R) (by omega) (by omega) a' b' ha' hb'.2 hb'.1
                (fun s hs1 hs2 => hRpan ⟨a', ha'⟩ ⟨b', hb'.2⟩
                  (fun h => G.ne_of_adj hb'.1 (congrArg Subtype.val h)) s hs1 (by rw [hRcard] at hs2; exact hs2))
                (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
              rw [hRcard] at hbd
              omega
        · -- S nonempty: every z ∈ S hits ALL even vertices {0, 2, ..., 2*a}, and S is independent!
          obtain ⟨z0, hz0S⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
          have hz0R : z0 ∈ R := (Finset.mem_filter.mp hz0S).1
          have hS_evens : ∀ z ∈ S, ∀ j : ℕ, j ≤ a → 2 * j ∈ NP z := by
            intro z hz
            have hzR := (Finset.mem_filter.mp hz).1
            have hzc := (Finset.mem_filter.mp hz).2
            apply indep_odd_max_evens a (NP z)
            · rw [← haL]; exact Finset.filter_subset _ _
            · exact hNP_ind z hzR
            · exact hzc
          have hS_indep : ∀ z₁ ∈ S, ∀ z₂ ∈ S, ¬ G.Adj z₁ z₂ := by
            intro z₁ hz₁ z₂ hz₂ hadj
            have h0 := hS_evens z₁ hz₁ 0 (by omega)
            have h2 := hS_evens z₂ hz₂ 1 (by omega)
            have h1R : z₁ ∈ R := (Finset.mem_filter.mp hz₁).1
            have h2R : z₂ ∈ R := (Finset.mem_filter.mp hz₂).1
            have hpath1 : HasPath (G.induce (R : Set V)) ⟨z₁, h1R⟩ ⟨z₂, h2R⟩ 1 := by
              let g : Fin 2 → {v : V // v ∈ (R : Set V)} := ![⟨z₁, h1R⟩, ⟨z₂, h2R⟩]
              have hg0 : g 0 = ⟨z₁, h1R⟩ := rfl
              have hg1 : g (Fin.last 1) = ⟨z₂, h2R⟩ := rfl
              rw [← hg0, ← hg1]
              apply hasPath_of_fin_adj g
              · intro i j hij; fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
                · exact absurd hij (G.ne_of_adj hadj)
                · exact absurd hij (G.ne_of_adj hadj).symm
              · intro i; fin_cases i; exact hadj
            exact hforb_path h1R h2R hpath1 0 h0 2 h2 (by decide)
          let R' : Finset V := R.erase z0
          have hR'card : R'.card = r - 1 := by
            rw [Finset.card_erase_of_mem hz0R, hRcard]
          have hR'sub : R' ⊆ R := Finset.erase_subset z0 R
          -- If r = 3: z0 has deg_R(z0) >= 2, so z0 hits some w ∈ R', and w has deg_P(w) >= k - 1 = a + 1 => w ∈ S, contradicting hS_indep!
          by_cases hr_eq3 : r = 3
          · have hdz0 : 2 ≤ (G.neighborFinset z0 ∩ R).card := by
              have h1 := hdeg_split z0; have h2 := hdeg z0; have h3 := (Finset.mem_filter.mp hz0S).2
              omega
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset z0 ∩ R).card)
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
            have hw_lb := hNP_lb w hw.2
            have hw_ub := hNP_le w hw.2
            have hwS : w ∈ S := Finset.mem_filter.mpr ⟨hw.2, by omega⟩
            exact hS_indep z0 hz0S w hwS hw.1
          · -- r >= 5 (odd), so r' = r - 1 >= 4 (even), and G[R'] satisfies Williamson IH!
            have hr'4 : 4 ≤ r - 1 := by omega
            have hR'deg : ∀ x : {v : V // v ∈ (R' : Set V)},
                ((r - 1) + 1) / 2 + 1 ≤ (G.induce (R' : Set V)).degree x := by
              intro x
              rw [degree_induce_eq G R' x]
              have hxR : x.val ∈ R := hR'sub x.2
              have h1 := hdeg_split x.val; have h2 := hdeg x.val
              by_cases hxS : x.val ∈ S
              · have hnxz : ¬ G.Adj x.val z0 := hS_indep x.val hxS z0 hz0S
                have heq : G.neighborFinset x.val ∩ R' = G.neighborFinset x.val ∩ R := by
                  ext y; simp only [R', Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
                  constructor
                  · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
                  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_, h2⟩
                    intro hyz; subst hyz; exact hnxz h1
                rw [heq]
                have h3 := (Finset.mem_filter.mp hxS).2
                omega
              · have hNP_lt : (NP x.val).card ≤ a := by
                  have h3 := hNP_le x.val hxR
                  have hne : (NP x.val).card ≠ a + 1 := fun h => hxS (Finset.mem_filter.mpr ⟨hxR, h⟩)
                  omega
                have hsub : (G.neighborFinset x.val ∩ R).erase z0 ⊆ G.neighborFinset x.val ∩ R' := by
                  intro y hy; rw [Finset.mem_erase, Finset.mem_inter] at hy
                  exact Finset.mem_inter.mpr ⟨hy.2.1, Finset.mem_erase.mpr ⟨hy.1, hy.2.2⟩⟩
                have hc := (Finset.pred_card_le_card_erase (s := G.neighborFinset x.val ∩ R) (a := z0)).trans
                  (Finset.card_le_card hsub)
                omega
            have hR'pan := ih (r - 1) (by omega) (G.induce (R' : Set V))
              (by rw [card_subtype_mem_finset R', hR'card]) hr'4 hR'deg
            by_cases hL_le_k : L ≤ k
            · -- Subcase 1 (Odd L <= k, S ≠ ∅): u - z0 - a' - (len L-3 in R') - b' - v!
              have hz0u : G.Adj u z0 := by
                have h0 := hS_evens z0 hz0S 0 (by omega)
                rw [Finset.mem_filter] at h0
                obtain ⟨hlt, hadj⟩ := h0.2
                have : (⟨0, hlt⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext rfl
                rw [this, hfu] at hadj; exact hadj.symm
              have hvR' : 1 ≤ (G.neighborFinset v ∩ R').card := by
                have h1 := hdeg_split v; have h2 := hdeg v
                have h3 : (NP v).card ≤ L - 1 := by
                  have hsub : NP v ⊆ (Finset.range L).erase (L - 1) := by
                    intro i hi; rw [Finset.mem_filter] at hi
                    refine Finset.mem_erase.mpr ⟨?_, hi.1⟩
                    intro h0; obtain ⟨hlt, hadj⟩ := hi.2
                    have : (⟨i, hlt⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext h0
                    rw [this, hfv] at hadj; exact G.ne_of_adj hadj rfl
                  have hc := Finset.card_le_card hsub
                  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hc
                  exact hc
                have hsub : (G.neighborFinset v ∩ R).erase z0 ⊆ G.neighborFinset v ∩ R' := by
                  intro y hy; rw [Finset.mem_erase, Finset.mem_inter] at hy
                  exact Finset.mem_inter.mpr ⟨hy.2.1, Finset.mem_erase.mpr ⟨hy.1, hy.2.2⟩⟩
                have hc := (Finset.pred_card_le_card_erase (s := G.neighborFinset v ∩ R) (a := z0)).trans
                  (Finset.card_le_card hsub)
                omega
              have hz0R' : 2 ≤ (G.neighborFinset z0 ∩ R').card := by
                have h1 := hdeg_split z0; have h2 := hdeg z0; have h3 := (Finset.mem_filter.mp hz0S).2
                have heq : G.neighborFinset z0 ∩ R' = G.neighborFinset z0 ∩ R := by
                  ext y; simp only [R', Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
                  constructor
                  · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
                  · rintro ⟨h1, h2⟩; exact ⟨h1, (G.ne_of_adj h1).symm, h2⟩
                rw [heq]; omega
              obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ R').card)
              have ha_pos : 0 < ((G.neighborFinset z0 ∩ R').erase b').card := by
                have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset z0 ∩ R') (a := b')
                omega
              obtain ⟨a', ha'⟩ := Finset.card_pos.mp ha_pos
              rw [Finset.mem_erase] at ha'
              have ha'2 := Finset.mem_inter.mp ha'.2
              rw [SimpleGraph.mem_neighborFinset] at ha'2
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb'
              have hpR' := hR'pan ⟨a', ha'2.2⟩ ⟨b', hb'.2⟩ (fun h => ha'.1 (congrArg Subtype.val h))
                (L - 3) (by omega) (by omega)
              obtain ⟨q, hqinj, hq0, hqlast, hqadj⟩ := exists_fin_of_hasPath hpR'
              -- Directly check all vertices of z0 :: q are in R (hence ≠ u and ≠ v)!
              let qz : Fin (L - 2 + 1) → V := fun t =>
                if h0 : t.val = 0 then z0 else (q ⟨t.val - 1, by omega⟩).val
              have hqz_inR : ∀ t, qz t ∈ R := by
                intro t; dsimp only [qz]; split_ifs
                · exact hz0R
                · exact hR'sub (q _).2
              have hqz_inj : Function.Injective qz := by
                intro x y hxy
                have hx := x.isLt; have hy := y.isLt
                dsimp only [qz] at hxy
                split_ifs at hxy with hx0 hy0 hy0'
                · exact Fin.ext (by omega)
                · exact absurd hxy.symm (Finset.mem_erase.mp (q _).2).1
                · exact absurd hxy (Finset.mem_erase.mp (q _).2).1
                · have := Fin.mk.inj (hqinj (Subtype.ext hxy)); exact Fin.ext (by omega)
              have hqz_adj : ∀ t : Fin (L - 2), G.Adj (qz t.castSucc) (qz t.succ) := by
                intro t; have ht := t.isLt; dsimp only [qz]
                by_cases ht0 : t.val = 0
                · rw [dif_pos (by simp [ht0]), dif_neg (by simp [Fin.succ])]
                  have heq : (⟨t.succ.val - 1, by omega⟩ : Fin (L - 3 + 1)) = 0 :=
                    Fin.ext (by simp [Fin.succ, ht0])
                  rw [heq, congrArg Subtype.val hq0]; exact ha'2.1
                · rw [dif_neg (by simp [ht0]), dif_neg (by simp [Fin.succ])]
                  have heq1 : (⟨t.castSucc.val - 1, by omega⟩ : Fin (L - 3 + 1)) =
                      (⟨t.val - 1, by omega⟩ : Fin (L - 3)).castSucc := Fin.ext (by simp)
                  have heq2 : (⟨t.succ.val - 1, by omega⟩ : Fin (L - 3 + 1)) =
                      (⟨t.val - 1, by omega⟩ : Fin (L - 3)).succ := Fin.ext (by simp; omega)
                  rw [heq1, heq2]; exact hqadj ⟨t.val - 1, by omega⟩
              apply hnoL
              have hres := hasPath_extend_ends huv qz hqz_inj
                (by dsimp only [qz]; rw [dif_pos (by simp)])
                (by
                  dsimp only [qz]; rw [dif_neg (by simp [Fin.last]; omega)]
                  have heq : (⟨(Fin.last (L - 2)).val - 1, by omega⟩ : Fin (L - 3 + 1)) =
                      Fin.last (L - 3) := Fin.ext (by simp [Fin.last]; omega)
                  rw [heq, congrArg Subtype.val hqlast])
                hqz_adj
                (fun j => hfu ▸ hPR_disj (qz j) (hqz_inR j) ⟨0, by omega⟩)
                (fun j => hfv ▸ hPR_disj (qz j) (hqz_inR j) ⟨L - 1, by omega⟩)
                hz0u hb'.1.symm
              rwa [show L - 2 + 2 = L by omega] at hres
            · -- Subcase 2 (Odd L >= k + 1, S ≠ ∅, r >= 5): pick edge a' ~ b' in R' and apply hshift_bound with T = R'!
              obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < R'.card)
              have hda' := hR'deg ⟨a', ha'⟩
              rw [degree_induce_eq G R' ⟨a', ha'⟩] at hda'; dsimp at hda'
              obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a' ∩ R').card)
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb'
              have ha_lb := hNP_lb a' (hR'sub ha')
              have hb_lb := hNP_lb b' (hR'sub hb'.2)
              have hbd := hshift_bound R' hR'sub (by omega) (by omega) a' b' ha' hb'.2 hb'.1
                (fun s hs1 hs2 => hR'pan ⟨a', ha'⟩ ⟨b', hb'.2⟩
                  (fun h => G.ne_of_adj hb'.1 (congrArg Subtype.val h)) s hs1 (by rw [hR'card] at hs2; exact hs2))
                (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
              rw [hR'card] at hbd
              omega

end GraphLib

namespace GraphLib
open SimpleGraph Finset
theorem card_shift_union_ge {L : ℕ} [NeZero L] (hL : 2 ≤ L) (B : Finset (Fin L)) (hBne : B.Nonempty) :
    ∀ t : ℕ, 1 ≤ t →
      min L (B.card + t - 1) ≤
        ((Finset.univ : Finset (Fin L)).filter (fun y => ∃ s : ℕ, s < t ∧ y - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B)).card := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _
    by_cases ht0 : t = 0
    · subst ht0
      have hsub : B ⊆ (Finset.univ : Finset (Fin L)).filter
          (fun y => ∃ s : ℕ, s < 0 + 1 ∧ y - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B) := by
        intro y hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, 0, Nat.zero_lt_one, ?_⟩
        have h0 : (⟨0 % L, Nat.mod_lt 0 (by omega)⟩ : Fin L) = 0 := Fin.ext (by simp)
        rw [h0, sub_zero]; exact hy
      have hcard_le := Finset.card_le_card hsub
      omega
    · set S := (Finset.univ : Finset (Fin L)).filter
          (fun y => ∃ s : ℕ, s < t ∧ y - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B)
      set S' := (Finset.univ : Finset (Fin L)).filter
          (fun y => ∃ s : ℕ, s < t + 1 ∧ y - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B)
      have hSS' : S ⊆ S' := by
        intro y hy; rw [Finset.mem_filter] at hy ⊢
        obtain ⟨_, s, hs, hB⟩ := hy
        exact ⟨Finset.mem_univ y, s, by omega, hB⟩
      have hih := ih (by omega)
      by_cases hfull : S.card = L
      · have hle := Finset.card_le_card hSS'; omega
      · -- Since S is nonempty and S != univ, there exists x ∈ S with x + 1 ∉ S!
        have hSne : S.Nonempty := by
          obtain ⟨b, hb⟩ := hBne
          refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, 0, by omega, ?_⟩⟩
          have h0 : (⟨0 % L, Nat.mod_lt 0 (by omega)⟩ : Fin L) = 0 := Fin.ext (by simp)
          rw [h0, sub_zero]; exact hb
        have hex_step : ∃ x ∈ S, x + 1 ∉ S := by
          by_contra hall; push Not at hall
          obtain ⟨x0, hx0⟩ := hSne
          have hreach : ∀ k : ℕ, x0 + ⟨k % L, Nat.mod_lt k (by omega)⟩ ∈ S := by
            intro k
            induction k with
            | zero =>
              have h0 : (⟨0 % L, Nat.mod_lt 0 (by omega)⟩ : Fin L) = 0 := Fin.ext (by simp)
              rw [h0, add_zero]; exact hx0
            | succ k ihk =>
              have hstep : x0 + ⟨(k + 1) % L, Nat.mod_lt (k + 1) (by omega)⟩ =
                  (x0 + ⟨k % L, Nat.mod_lt k (by omega)⟩) + 1 := by
                rw [add_assoc]; congr 1
                have hmod := fin_val_add_one hL ⟨k % L, Nat.mod_lt k (by omega)⟩
                apply Fin.ext
                by_cases hlt : k % L + 1 < L
                · rw [hmod, if_pos hlt]; dsimp
                  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L)]
                  exact Nat.mod_eq_of_lt hlt
                · rw [hmod, if_neg hlt]; dsimp
                  have heq : k % L + 1 = L := by have := Nat.mod_lt k (by omega : 0 < L); omega
                  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), heq, Nat.mod_self]
              rw [hstep]; exact hall _ ihk
          have hall_in : (Finset.univ : Finset (Fin L)) ⊆ S := by
            intro y _
            have hmk : (⟨(y - x0).val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = y - x0 :=
              Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (y - x0).isLt)
            have hy : y = x0 + ⟨(y - x0).val % L, Nat.mod_lt _ (by omega)⟩ := by
              rw [hmk, add_sub_cancel]
            rw [hy]; exact hreach (y - x0).val
          have hcard := Finset.card_le_card hall_in
          have hle_L := Finset.card_le_card (Finset.subset_univ S)
          rw [Finset.card_univ, Fintype.card_fin] at hcard hle_L; omega
        obtain ⟨x, hxS, hx1nS⟩ := hex_step
        -- Show x + 1 ∈ S'!
        have hx1S' : x + 1 ∈ S' := by
          rw [Finset.mem_filter] at hxS
          obtain ⟨_, s, hs, hB⟩ := hxS
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, s + 1, by omega, ?_⟩
          have heq : (x + 1) - ⟨(s + 1) % L, Nat.mod_lt (s + 1) (by omega)⟩ =
              x - ⟨s % L, Nat.mod_lt s (by omega)⟩ := by
            have hstep : (⟨(s + 1) % L, Nat.mod_lt (s + 1) (by omega)⟩ : Fin L) =
                ⟨s % L, Nat.mod_lt s (by omega)⟩ + 1 := by
              have hmod := fin_val_add_one hL ⟨s % L, Nat.mod_lt s (by omega)⟩
              apply Fin.ext
              by_cases hlt : s % L + 1 < L
              · rw [hmod, if_pos hlt]; dsimp
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L)]
                exact Nat.mod_eq_of_lt hlt
              · rw [hmod, if_neg hlt]; dsimp
                have heq' : s % L + 1 = L := by have := Nat.mod_lt s (by omega : 0 < L); omega
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), heq', Nat.mod_self]
            rw [hstep]; abel
          rw [heq]; exact hB
        have hlt : S.card < S'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hSS', fun h => hx1nS (h ▸ hx1S')⟩)
        omega

end GraphLib



/-!
# Lemma 5: Williamson Panconnected Cross-Edge Bound (`OddWillCross.lean`)

Proves that for any Williamson panconnected subset `H0` of order `t` (`d + 6 <= t <= 2*k`)
disjoint from an odd cycle `O` of length `L = 2*k + 1 + d` (`2 <= d <= 12`) in a `C_{2k+1}`-free
graph `G`:
  `3 * e(H0, O) <= t * (L - t + d + 7) + 3 * L`.
-/

namespace OddWillCross

open SimpleGraph Finset

private lemma cycle_of_path_and_arc {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L n l r : ℕ} [NeZero L] [NeZero n]
    (hL3 : 3 ≤ L) (hn3 : 3 ≤ n) (hr_lo : 1 ≤ r) (hr_hi : r ≤ L - 1)
    (hn_eq : l + 2 + (L - r) = n)
    {f : Fin L → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin L, G.Adj (f i) (f (i + 1)))
    {H0 : Finset V} (hdisj : ∀ u ∈ H0, ∀ i : Fin L, u ≠ f i)
    {u v : ↑H0} (hp : GraphLib.HasPath (G.induce (H0 : Set V)) u v l)
    {x y : Fin L} (hy_eq : y = x + ⟨r, by omega⟩)
    (hux : G.Adj u.val (f x)) (hvy : G.Adj v.val (f y)) :
    cycleGraph n ⊑ G := by
  obtain ⟨p, hpath, hplen⟩ := hp
  have hsup_len : p.support.length = l + 1 := by rw [SimpleGraph.Walk.length_support, hplen]
  let g : Fin n → V := fun i =>
    if h : i.val < l + 1 then
      (p.support[i.val]'(by omega)).val
    else
      f (y + ⟨i.val - (l + 1), by omega⟩)
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_cases ha : a.val < l + 1 <;> by_cases hb : b.val < l + 1
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have hsub : p.support[a.val]'(by omega) = p.support[b.val]'(by omega) := Subtype.ext hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hpath.support_nodup).mp hsub)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      exact absurd hab (hdisj _ (p.support[a.val]'(by omega)).2 _)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      exact absurd hab.symm (hdisj _ (p.support[b.val]'(by omega)).2 _)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have heq := add_left_cancel (hfinj hab)
      have hv := congrArg Fin.val heq
      simp only at hv
      exact Fin.ext (by omega)
  have hg_adj : ∀ i : Fin n, G.Adj (g i) (g (i + 1)) := by
    intro i
    have hi := i.isLt
    have hsucc : (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 :=
      GraphLib.fin_val_add_one (by omega) i
    by_cases h1 : i.val < l
    · have h1' : i.val < l + 1 := by omega
      have h2' : (i + 1).val < l + 1 := by rw [hsucc]; split_ifs <;> omega
      have hval2 : (i + 1).val = i.val + 1 := by rw [hsucc]; split_ifs <;> omega
      simp only [g, h1', h2', ↓reduceDIte]
      have hstep := (List.isChain_iff_getElem.mp p.isChain_adj_support) i.val (by omega)
      have heq2 : p.support[(i + 1).val]'(by omega) = p.support[i.val + 1]'(by omega) := by
        simp only [hval2]
      rw [heq2]; exact hstep
    · by_cases h2 : i.val = l
      · have h1' : i.val < l + 1 := by omega
        have h2' : ¬ (i + 1).val < l + 1 := by rw [hsucc]; split_ifs <;> omega
        have hval2 : (i + 1).val = l + 1 := by rw [hsucc]; split_ifs <;> omega
        simp only [g, h1', h2', ↓reduceDIte]
        have hlast : p.support[i.val]'(by omega) = v := by
          have := SimpleGraph.Walk.getLast_support p
          rw [List.getLast_eq_getElem] at this
          convert this using 2; omega
        have hzero : (⟨(i + 1).val - (l + 1), by omega⟩ : Fin L) = 0 := Fin.ext (by simp [hval2])
        rw [hlast, hzero, add_zero]
        exact hvy
      · by_cases h3 : i.val + 1 < n
        · have h1' : ¬ i.val < l + 1 := by omega
          have h2' : ¬ (i + 1).val < l + 1 := by rw [hsucc, if_pos h3]; omega
          have hval2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos h3]
          simp only [g, h1', h2', ↓reduceDIte]
          have hstep : y + ⟨(i + 1).val - (l + 1), by omega⟩ =
              (y + ⟨i.val - (l + 1), by omega⟩) + 1 := by
            rw [add_assoc]; congr 1
            apply Fin.ext; symm
            rw [GraphLib.fin_val_add_one (by omega)]
            change (if i.val - (l + 1) + 1 < L then i.val - (l + 1) + 1 else 0) = (i + 1).val - (l + 1)
            split_ifs <;> omega
          rw [hstep]
          exact hcyc _
        · have hi_last : i.val = n - 1 := by omega
          have h1' : ¬ i.val < l + 1 := by omega
          have hval2 : (i + 1).val = 0 := by rw [hsucc, if_neg h3]
          have h2' : (i + 1).val < l + 1 := by omega
          simp only [g, h1', h2', ↓reduceDIte]
          have hhead : p.support[(i + 1).val]'(by omega) = u := by
            have := SimpleGraph.Walk.head_support p
            rw [List.head_eq_getElem_zero] at this
            convert this using 2
          have hil : i.val - (l + 1) < L := by omega
          have hwrap : y + ⟨i.val - (l + 1), hil⟩ = x := by
            rw [hy_eq, add_assoc]
            have hz : (⟨r, by omega⟩ : Fin L) + ⟨i.val - (l + 1), hil⟩ = 0 := by
              apply Fin.ext
              rw [Fin.val_add]
              simp only [Fin.val_zero]
              have hsum : r + (i.val - (l + 1)) = L := by omega
              rw [hsum, Nat.mod_self]
            rw [hz, add_zero]
          rw [hhead, hwrap]
          exact hux.symm
  exact GraphLib.cycleGraph_of_fin_adj hn3 g hg_inj hg_adj

private lemma single_no_gap_d2 {V : Type*} {G : SimpleGraph V}
    {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    {u : V} (hdisj : ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    {x : Fin (2 * k + 1 + d)}
    (h1 : G.Adj u (f x)) (h2 : G.Adj u (f (x + ⟨d + 2, by omega⟩))) :
    False := by
  let n := 2 * k + 1
  let L := 2 * k + 1 + d
  have : NeZero n := ⟨by omega⟩
  have : NeZero L := ⟨by omega⟩
  let y : Fin L := x + ⟨d + 2, by omega⟩
  let g : Fin n → V := fun i =>
    if h : i.val = 0 then u
    else f (y + ⟨i.val - 1, by omega⟩)
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [g, ha, hb, ↓reduceDIte] at hab; exact absurd hab (hdisj _)
    · simp only [g, ha, hb, ↓reduceDIte] at hab; exact absurd hab.symm (hdisj _)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have heq := add_left_cancel (hfinj hab)
      have hv := congrArg Fin.val heq
      simp only at hv; exact Fin.ext (by omega)
  have hg_adj : ∀ i : Fin n, G.Adj (g i) (g (i + 1)) := by
    intro i
    have hi := i.isLt
    have hsucc : (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 :=
      GraphLib.fin_val_add_one (by omega) i
    by_cases h0 : i.val = 0
    · have hval2 : (i + 1).val = 1 := by rw [hsucc]; split_ifs <;> omega
      have h2' : ¬ (i + 1).val = 0 := by omega
      simp only [g, h0, h2', ↓reduceDIte]
      have hz : (⟨(i + 1).val - 1, by omega⟩ : Fin L) = 0 := Fin.ext (by simp [hval2])
      rw [hz, add_zero]; exact h2
    · by_cases hlt : i.val + 1 < n
      · have hval2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos hlt]
        have h2' : ¬ (i + 1).val = 0 := by omega
        simp only [g, h0, h2', ↓reduceDIte]
        have hstep : y + ⟨(i + 1).val - 1, by omega⟩ = (y + ⟨i.val - 1, by omega⟩) + 1 := by
          have ha : (⟨(i + 1).val - 1, by omega⟩ : Fin L) = ⟨i.val - 1, by omega⟩ + 1 := by
            apply Fin.ext; symm
            rw [GraphLib.fin_val_add_one (by omega)]
            change (if i.val - 1 + 1 < L then i.val - 1 + 1 else 0) = (i + 1).val - 1
            split_ifs <;> omega
          rw [ha, ← add_assoc]
        rw [hstep]; exact hcyc _
      · have hval2 : (i + 1).val = 0 := by rw [hsucc, if_neg hlt]
        have hi1 : i.val - 1 < 2 * k + 1 + d := by omega
        simp only [g, h0, hval2, ↓reduceDIte]
        have hwrap : y + ⟨i.val - 1, hi1⟩ = x := by
          apply Fin.ext
          change (y.val + (i.val - 1)) % L = x.val
          have hyval : y.val = (x.val + (d + 2)) % L := Fin.val_add _ _
          rw [hyval, Nat.mod_add_mod, add_assoc]
          have hsum : (d + 2) + (i.val - 1) = L := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
        rw [hwrap]; exact h1.symm
  exact hno (GraphLib.cycleGraph_of_fin_adj (by omega) g hg_inj hg_adj)

/-- Core asymmetric shift-union pair bound for Williamson panconnected `H0`:
for distinct `u, v ∈ H0` with nonempty neighborhoods `X, Y` on `O`:
  `2 * |X| + |Y| <= L - |H0| + d + 7`. -/
private lemma will_pair_asym_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 5 ≤ k) (hd_lo : 2 ≤ d) (hd_hi : d ≤ 12) (hkd : d + 7 ≤ 2 * k)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    {H0 : Finset V} (hdisj : ∀ u ∈ H0, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (ht_lo : d + 6 ≤ H0.card) (ht_hi : H0.card ≤ 2 * k)
    (hpan : ∀ u v : ↑H0, u ≠ v → ∀ l, 2 ≤ l → l ≤ H0.card - 1 →
      GraphLib.HasPath (G.induce (H0 : Set V)) u v l)
    {u v : ↑H0} (huv : u ≠ v)
    (hXne : (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u.val (f x))).Nonempty)
    (hYne : (Finset.univ.filter (fun y : Fin (2 * k + 1 + d) => G.Adj v.val (f y))).Nonempty) :
    2 * (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u.val (f x))).card +
      (Finset.univ.filter (fun y : Fin (2 * k + 1 + d) => G.Adj v.val (f y))).card ≤
      (2 * k + 1 + d) - H0.card + d + 7 := by
  let L := 2 * k + 1 + d
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  let X := Finset.univ.filter (fun x : Fin L => G.Adj u.val (f x))
  let Y := Finset.univ.filter (fun y : Fin L => G.Adj v.val (f y))
  let g : Fin L := ⟨d + 2, by omega⟩
  let s0 : Fin L := ⟨d + 4, by omega⟩
  have hdisj_Xg : Disjoint X (X.image (· + g)) := by
    rw [Finset.disjoint_left]
    intro z hzX hzXg
    obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hzXg
    exact single_no_gap_d2 (by omega) hd_lo hno hfinj hcyc (hdisj u.val u.2)
      (Finset.mem_filter.mp hxX).2 (Finset.mem_filter.mp hzX).2
  let Au := X ∪ X.image (· + g)
  have hAu_card : Au.card = 2 * X.card := by
    rw [Finset.card_union_of_disjoint hdisj_Xg, Finset.card_image_of_injective _ (add_left_injective g)]
    omega
  let B := Au.image (· + s0)
  have hB_card : B.card = 2 * X.card := by
    rw [Finset.card_image_of_injective _ (add_left_injective s0), hAu_card]
  have hBne : B.Nonempty := by
    obtain ⟨x, hx⟩ := hXne
    exact ⟨x + s0, Finset.mem_image.mpr ⟨x, Finset.mem_union_left _ hx, rfl⟩⟩
  let s_hi := min (H0.card - 1) (2 * k - 3)
  let T := s_hi - (d + 4) + 1
  have hT_pos : 1 ≤ T := by omega
  have hT_lo : H0.card - d - 6 ≤ T := by omega
  let U := (Finset.univ : Finset (Fin L)).filter
    (fun z => ∃ s : ℕ, s < T ∧ z - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B)
  have hU_ge : min L (B.card + T - 1) ≤ U.card :=
    GraphLib.card_shift_union_ge (by omega : 2 ≤ L) B hBne T hT_pos
  have hUY_disj : Disjoint U Y := by
    rw [Finset.disjoint_left]
    intro z hzU hzY
    have hvz : G.Adj v.val (f z) := (Finset.mem_filter.mp hzY).2
    obtain ⟨s, hsT, hzsB⟩ := (Finset.mem_filter.mp hzU).2
    obtain ⟨w, hwAu, hw_eq⟩ := Finset.mem_image.mp hzsB
    have hs_lt : s < L := by omega
    have hzs : z = w + s0 + ⟨s, hs_lt⟩ := by
      have hmod : (⟨s % L, Nat.mod_lt s (by omega)⟩ : Fin L) = ⟨s, hs_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hs_lt)
      rw [hmod] at hw_eq
      exact eq_add_of_sub_eq hw_eq.symm
    rcases Finset.mem_union.mp hwAu with hxX | hxXg
    · have hux : G.Adj u.val (f w) := (Finset.mem_filter.mp hxX).2
      have hr_eq : z = w + ⟨d + 4 + s, by omega⟩ := by
        rw [hzs, add_assoc]; congr 1
        apply Fin.ext; rw [Fin.val_add]; simp only [s0]; exact Nat.mod_eq_of_lt (by omega)
      have hpath := hpan u v huv (s + 2) (by omega) (by omega)
      exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
        hfinj hcyc hdisj hpath hr_eq hux hvz)
    · obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hxXg
      have hux : G.Adj u.val (f x) := (Finset.mem_filter.mp hxX).2
      have hs_hi1 : s + d + 4 ≤ H0.card - 1 := by dsimp only [T, s_hi] at hsT; omega
      have hs_hi2 : 2 * d + 6 + s ≤ L - 2 := by dsimp only [T, s_hi, L] at hsT ⊢; omega
      have hr_eq : z = x + ⟨2 * d + 6 + s, by omega⟩ := by
        have hlt1 : d + 4 + s < L := by omega
        have hlt2 : (d + 2) + (d + 4 + s) < L := by omega
        rw [hzs, add_assoc, add_assoc]; congr 1
        apply Fin.ext
        change (g.val + (s0.val + s) % L) % L = 2 * d + 6 + s
        simp only [g, s0]
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]; omega
      have hpath := hpan u v huv (s + d + 4) (by omega) hs_hi1
      exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
        hfinj hcyc hdisj hpath hr_eq hux hvz)
  have hsum_le : U.card + Y.card ≤ L := by
    have := Finset.card_le_univ (U ∪ Y)
    rw [Finset.card_union_of_disjoint hUY_disj, Fintype.card_fin] at this
    exact this
  have hYpos : 1 ≤ Y.card := Finset.card_pos.mpr hYne
  have hU_lt : U.card < L := by omega
  have hmin_eq : min L (B.card + T - 1) = B.card + T - 1 := by
    by_cases h : L ≤ B.card + T - 1
    · rw [min_eq_left h] at hU_ge; omega
    · exact min_eq_right (by omega)
  rw [hmin_eq, hB_card] at hU_ge
  change 2 * X.card + Y.card ≤ L - H0.card + d + 7
  omega

/-- **Lemma 5 (Capped Williamson Panconnected Cross-Edge Bound):**
For any Williamson panconnected `H0` (`d + 6 <= |H0| <= 2*k`, `d + 7 <= 2*k`) disjoint from odd cycle `O`
of length `L = 2*k + 1 + d` (`2 <= d <= 12`, `k >= 5`) in a `C_{2k+1}`-free graph `G`, with per-vertex
cross-degree cap `a0`:
  `3 * e(H0, O) <= (|H0| - 1) * (L - |H0| + d + 7) + 3 * a0`. -/
theorem williamson_cross_edge_bound_cap {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 5 ≤ k) (hd_lo : 2 ≤ d) (hd_hi : d ≤ 12) (hkd : d + 7 ≤ 2 * k)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (H0 : Finset V) (hdisj : ∀ u ∈ H0, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (ht_lo : d + 6 ≤ H0.card) (ht_hi : H0.card ≤ 2 * k)
    (hdeg : ∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card)
    (a0 : ℕ) (hcap : ∀ u ∈ H0, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card ≤ a0) :
    3 * ∑ u ∈ H0, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card ≤
      (H0.card - 1) * ((2 * k + 1 + d) - H0.card + d + 7) + 3 * a0 := by
  let L := 2 * k + 1 + d
  let degO : V → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card
  have hH0_ne : H0.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u0, hu0H, hu0_max⟩ := Finset.exists_max_image H0 degO hH0_ne
  let H1 := H0.erase u0
  have hH1_card : H1.card = H0.card - 1 := Finset.card_erase_of_mem hu0H
  have hH1_ne : H1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0H1, hv0_max⟩ := Finset.exists_max_image H1 degO hH1_ne
  have hv0H : v0 ∈ H0 := (Finset.mem_erase.mp hv0H1).2
  have hv0_ne : v0 ≠ u0 := (Finset.mem_erase.mp hv0H1).1
  have hsum_split : ∑ u ∈ H0, degO u = degO u0 + ∑ u ∈ H1, degO u := by
    rw [← Finset.add_sum_erase H0 degO hu0H]
  by_cases hv0_zero : degO v0 = 0
  · have hrest : ∑ u ∈ H1, degO u = 0 :=
      Finset.sum_eq_zero (fun u hu => Nat.eq_zero_of_le_zero (hv0_zero ▸ hv0_max u hu))
    have hu0_le : degO u0 ≤ a0 := hcap u0 hu0H
    change 3 * ∑ u ∈ H0, degO u ≤ (H0.card - 1) * (L - H0.card + d + 7) + 3 * a0
    rw [hsum_split, hrest, add_zero]
    omega
  · have hpan : ∀ a b : ↑H0, a ≠ b → ∀ l, 2 ≤ l → l ≤ H0.card - 1 →
        GraphLib.HasPath (G.induce (H0 : Set V)) a b l := by
      have hcardH : Fintype.card (↑H0) = H0.card := Fintype.card_coe H0
      have hdegH : ∀ a : ↑H0, (H0.card + 1) / 2 + 1 ≤ (G.induce (H0 : Set V)).degree a := by
        intro a
        rw [← (G.induce (H0 : Set V)).card_neighborFinset_eq_degree]
        have hbij : (H0.filter (G.Adj a.val)).card ≤
            ((G.induce (H0 : Set V)).neighborFinset a).card := by
          refine Finset.card_le_card_of_injOn (fun w => if hw : w ∈ H0 then ⟨w, hw⟩ else a) ?_ ?_
          · intro w hw
            simp only [Finset.mem_coe, Finset.mem_filter] at hw
            simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, hw.1, ↓reduceDIte]
            exact hw.2
          · intro w1 hw1 w2 hw2 heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hw1 hw2
            simp only [hw1.1, hw2.1, ↓reduceDIte] at heq
            exact congrArg Subtype.val heq
        exact le_trans (hdeg a.val a.2) hbij
      exact GraphLib.williamson_panconnected H0.card (G.induce (H0 : Set V)) hcardH (by omega) hdegH
    have hv0_le_u0 : degO v0 ≤ degO u0 := hu0_max v0 hv0H
    have hXne : (Finset.univ.filter (fun x : Fin L => G.Adj u0 (f x))).Nonempty :=
      Finset.card_pos.mp (by change 0 < degO u0; omega)
    have hYne : (Finset.univ.filter (fun y : Fin L => G.Adj v0 (f y))).Nonempty :=
      Finset.card_pos.mp (by change 0 < degO v0; omega)
    have h1 := will_pair_asym_bound hk hd_lo hd_hi hkd hno hfinj hcyc hdisj ht_lo ht_hi hpan
      (u := ⟨u0, hu0H⟩) (v := ⟨v0, hv0H⟩) (fun h => hv0_ne (congrArg Subtype.val h).symm) hXne hYne
    have h2 := will_pair_asym_bound hk hd_lo hd_hi hkd hno hfinj hcyc hdisj ht_lo ht_hi hpan
      (u := ⟨v0, hv0H⟩) (v := ⟨u0, hu0H⟩) (fun h => hv0_ne (congrArg Subtype.val h)) hYne hXne
    have h3v0 : 3 * degO v0 ≤ L - H0.card + d + 7 := by
      change 2 * degO u0 + degO v0 ≤ L - H0.card + d + 7 at h1
      change 2 * degO v0 + degO u0 ≤ L - H0.card + d + 7 at h2
      omega
    have hrest_le : 3 * ∑ u ∈ H1, degO u ≤ H1.card * (L - H0.card + d + 7) := by
      calc 3 * ∑ u ∈ H1, degO u = ∑ u ∈ H1, 3 * degO u := by rw [Finset.mul_sum]
        _ ≤ ∑ _u ∈ H1, (L - H0.card + d + 7) := Finset.sum_le_sum (fun u hu => by
            have := hv0_max u hu; omega)
        _ = H1.card * (L - H0.card + d + 7) := by rw [Finset.sum_const, smul_eq_mul]
    have hu0_le : degO u0 ≤ a0 := hcap u0 hu0H
    change 3 * ∑ u ∈ H0, degO u ≤ (H0.card - 1) * (L - H0.card + d + 7) + 3 * a0
    rw [hsum_split, mul_add, ← hH1_card]
    omega

/-- **Lemma 5 (Williamson Panconnected Cross-Edge Bound):**
For any Williamson panconnected `H0` (`d + 6 <= |H0| <= 2*k`) disjoint from odd cycle `O`
of length `L = 2*k + 1 + d` (`2 <= d <= 12`, `k >= 10`) in a `C_{2k+1}`-free graph `G`:
  `3 * e(H0, O) <= |H0| * (L - |H0| + d + 7) + 3 * L`. -/
theorem williamson_cross_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 10 ≤ k) (hd_lo : 2 ≤ d) (hd_hi : d ≤ 12)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (H0 : Finset V) (hdisj : ∀ u ∈ H0, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (ht_lo : d + 6 ≤ H0.card) (ht_hi : H0.card ≤ 2 * k)
    (hdeg : ∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card) :
    3 * ∑ u ∈ H0, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card ≤
      H0.card * ((2 * k + 1 + d) - H0.card + d + 7) + 3 * (2 * k + 1 + d) := by
  have hcap : ∀ u ∈ H0, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card ≤ 2 * k + 1 + d :=
    fun u _ => by have := Finset.card_filter_le (Finset.univ : Finset (Fin (2 * k + 1 + d))) (fun x => G.Adj u (f x)); rwa [Finset.card_univ, Fintype.card_fin] at this
  have h := williamson_cross_edge_bound_cap (by omega) hd_lo hd_hi (by omega) hno hfinj hcyc H0 hdisj ht_lo ht_hi hdeg _ hcap
  have hmul : (H0.card - 1) * ((2 * k + 1 + d) - H0.card + d + 7) ≤ H0.card * ((2 * k + 1 + d) - H0.card + d + 7) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- **1-Shift Contiguous-Interval Williamson Cross-Edge Bound:**
Given any contiguous forbidden shift interval `[lo, hi]` (`1 <= lo <= hi <= L - 1`) whose elements
each lie in `[d + 4, d + t + 1]` or `[2*k - t, 2*k - 3]` (from forward or reverse paths in panconnected `H0`),
`2 * e(H0, O) <= (|H0| - 1) * (L - (hi - lo + 1) + 1) + 2 * a0`. -/
theorem will_sym_1shift_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 5 ≤ k) (hd_lo : 2 ≤ d)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (H0 : Finset V) (hdisj : ∀ u ∈ H0, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (ht_lo : 4 ≤ H0.card) (ht_hi : H0.card ≤ 2 * k + 1 + d)
    (hdeg : ∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card)
    (a0 : ℕ) (hcap : ∀ u ∈ H0, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card ≤ a0)
    (lo hi : ℕ) (hlo1 : 1 ≤ lo) (hhiL : hi ≤ (2 * k + 1 + d) - 1) (hlohi : lo ≤ hi)
    (hforb_r : ∀ r : ℕ, lo ≤ r → r ≤ hi →
      (d + 4 ≤ r ∧ r ≤ d + H0.card + 1) ∨ (2 * k + 1 - H0.card - 1 ≤ r ∧ r ≤ 2 * k - 3)) :
    2 * ∑ u ∈ H0, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card ≤
      (H0.card - 1) * ((2 * k + 1 + d) - (hi - lo + 1) + 1) + 2 * a0 := by
  let L := 2 * k + 1 + d
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  let degO : V → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card
  have hH0_ne : H0.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u0, hu0H, hu0_max⟩ := Finset.exists_max_image H0 degO hH0_ne
  let H1 := H0.erase u0
  have hH1_card : H1.card = H0.card - 1 := Finset.card_erase_of_mem hu0H
  have hH1_ne : H1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0H1, hv0_max⟩ := Finset.exists_max_image H1 degO hH1_ne
  have hv0H : v0 ∈ H0 := (Finset.mem_erase.mp hv0H1).2
  have hv0_ne : v0 ≠ u0 := (Finset.mem_erase.mp hv0H1).1
  have hsum_split : ∑ u ∈ H0, degO u = degO u0 + ∑ u ∈ H1, degO u := by
    rw [← Finset.add_sum_erase H0 degO hu0H]
  by_cases hv0_zero : degO v0 = 0
  · have hrest : ∑ u ∈ H1, degO u = 0 :=
      Finset.sum_eq_zero (fun u hu => Nat.eq_zero_of_le_zero (hv0_zero ▸ hv0_max u hu))
    have hu0_le : degO u0 ≤ a0 := hcap u0 hu0H
    change 2 * ∑ u ∈ H0, degO u ≤ (H0.card - 1) * (L - (hi - lo + 1) + 1) + 2 * a0
    rw [hsum_split, hrest, add_zero]
    omega
  · have hpan : ∀ a b : ↑H0, a ≠ b → ∀ l, 2 ≤ l → l ≤ H0.card - 1 →
        GraphLib.HasPath (G.induce (H0 : Set V)) a b l := by
      have hcardH : Fintype.card (↑H0) = H0.card := Fintype.card_coe H0
      have hdegH : ∀ a : ↑H0, (H0.card + 1) / 2 + 1 ≤ (G.induce (H0 : Set V)).degree a := by
        intro a
        rw [← (G.induce (H0 : Set V)).card_neighborFinset_eq_degree]
        have hbij : (H0.filter (G.Adj a.val)).card ≤
            ((G.induce (H0 : Set V)).neighborFinset a).card := by
          refine Finset.card_le_card_of_injOn (fun w => if hw : w ∈ H0 then ⟨w, hw⟩ else a) ?_ ?_
          · intro w hw
            simp only [Finset.mem_coe, Finset.mem_filter] at hw
            simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, hw.1, ↓reduceDIte]
            exact hw.2
          · intro w1 hw1 w2 hw2 heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hw1 hw2
            simp only [hw1.1, hw2.1, ↓reduceDIte] at heq
            exact congrArg Subtype.val heq
        exact le_trans (hdeg a.val a.2) hbij
      exact GraphLib.williamson_panconnected H0.card (G.induce (H0 : Set V)) hcardH ht_lo hdegH
    let X := Finset.univ.filter (fun x : Fin L => G.Adj u0 (f x))
    let Y := Finset.univ.filter (fun y : Fin L => G.Adj v0 (f y))
    have hv0_le_u0 : degO v0 ≤ degO u0 := hu0_max v0 hv0H
    have hXne : X.Nonempty := Finset.card_pos.mp (by change 0 < degO u0; omega)
    have hYne : Y.Nonempty := Finset.card_pos.mp (by change 0 < degO v0; omega)
    let len := hi - lo + 1
    let s0 : Fin L := ⟨lo, by omega⟩
    let B := X.image (· + s0)
    have hB_card : B.card = X.card := Finset.card_image_of_injective _ (add_left_injective s0)
    have hBne : B.Nonempty := hXne.image _
    let U := (Finset.univ : Finset (Fin L)).filter
      (fun z => ∃ s : ℕ, s < len ∧ z - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B)
    have hU_ge : min L (B.card + len - 1) ≤ U.card :=
      GraphLib.card_shift_union_ge (by omega : 2 ≤ L) B hBne len (by omega)
    have hUY_disj : Disjoint U Y := by
      rw [Finset.disjoint_left]
      intro z hzU hzY
      have hvz : G.Adj v0 (f z) := (Finset.mem_filter.mp hzY).2
      obtain ⟨s, hslen, hzsB⟩ := (Finset.mem_filter.mp hzU).2
      obtain ⟨x, hxX, hx_eq⟩ := Finset.mem_image.mp hzsB
      have hux : G.Adj u0 (f x) := (Finset.mem_filter.mp hxX).2
      have hs_lt : s < L := by omega
      have hr_lt : lo + s < L := by omega
      have hzr : z = x + ⟨lo + s, hr_lt⟩ := by
        have hmod : (⟨s % L, Nat.mod_lt s (by omega)⟩ : Fin L) = ⟨s, hs_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hs_lt)
        rw [hmod] at hx_eq
        have hz1 : z = x + s0 + ⟨s, hs_lt⟩ := eq_add_of_sub_eq hx_eq.symm
        rw [hz1, add_assoc]; congr 1
        apply Fin.ext; rw [Fin.val_add]; simp only [s0]; exact Nat.mod_eq_of_lt hr_lt
      rcases hforb_r (lo + s) (by omega) (by omega) with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
      · have hpath := hpan ⟨u0, hu0H⟩ ⟨v0, hv0H⟩ (fun h => hv0_ne (congrArg Subtype.val h).symm)
          (lo + s - (d + 2)) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisj hpath hzr hux hvz)
      · have hxz : x = z + ⟨L - (lo + s), by omega⟩ := by
          rw [hzr, add_assoc]
          have h0 : (⟨lo + s, hr_lt⟩ : Fin L) + ⟨L - (lo + s), by omega⟩ = 0 := by
            apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]
            have : (lo + s) + (L - (lo + s)) = L := by omega
            rw [this, Nat.mod_self]
          rw [h0, add_zero]
        have hpath := hpan ⟨v0, hv0H⟩ ⟨u0, hu0H⟩ (fun h => hv0_ne (congrArg Subtype.val h))
          (2 * k - 1 - (lo + s)) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisj hpath hxz hvz hux)
    have hsum_le : U.card + Y.card ≤ L := by
      have := Finset.card_le_univ (U ∪ Y)
      rw [Finset.card_union_of_disjoint hUY_disj, Fintype.card_fin] at this; exact this
    have hYpos : 1 ≤ Y.card := Finset.card_pos.mpr hYne
    have hmin_eq : min L (B.card + len - 1) = B.card + len - 1 := by
      by_cases h : L ≤ B.card + len - 1
      · rw [min_eq_left h] at hU_ge; omega
      · exact min_eq_right (by omega)
    rw [hmin_eq, hB_card] at hU_ge
    have h2v0 : 2 * degO v0 ≤ L - len + 1 := by
      have hXc : X.card = degO u0 := rfl
      have hYc : Y.card = degO v0 := rfl
      omega
    have hrest_le : 2 * ∑ u ∈ H1, degO u ≤ H1.card * (L - len + 1) := by
      calc 2 * ∑ u ∈ H1, degO u = ∑ u ∈ H1, 2 * degO u := by rw [Finset.mul_sum]
        _ ≤ ∑ _u ∈ H1, (L - len + 1) := Finset.sum_le_sum (fun u hu => by have := hv0_max u hu; omega)
        _ = H1.card * (L - len + 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hu0_le : degO u0 ≤ a0 := hcap u0 hu0H
    change 2 * ∑ u ∈ H0, degO u ≤ (H0.card - 1) * (L - len + 1) + 2 * a0
    rw [hsum_split, mul_add, ← hH1_card]
    omega

-- =============================================================================
-- Sharp L = 19, d = 2 (C_17-free) Williamson bound for t >= 5 via step-4 DP
-- =============================================================================

/-- Linear-time DP upper bound on the maximum no-consecutive subset of `[lo..hi]`
among vertices allowed by `ok : ℕ → Bool`. -/
private def maxIndPath (ok : ℕ → Bool) (lo : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, dp0, dp1 => max dp0 dp1
  | n + 1, dp0, dp1 =>
    let ndp0 := max dp0 dp1
    let ndp1 := if ok lo then dp0 + 1 else dp0
    maxIndPath ok (lo + 1) n ndp0 ndp1

private def maxIndCyc19 (ok : ℕ → Bool) : ℕ :=
  let c0 := maxIndPath ok 1 18 0 0
  let c1 := if ok 0 then maxIndPath ok 2 16 1 1 else 0
  max c0 c1

private def check19F (F4 : List ℕ) (chosen : List ℕ) : Bool :=
  let ok : ℕ → Bool := fun j =>
    chosen.all (fun a => F4.all (fun f => ((a + f) % 19) != j))
  maxIndCyc19 ok <= 4

private def bt19_5 (F4 : List ℕ) : ℕ → Bool → List ℕ → Bool
  | 0, _, chosen => if chosen.length < 5 then true else check19F F4 chosen
  | rem + 1, last, chosen =>
    let idx := 18 - (rem + 1)
    if chosen.length == 5 then check19F F4 chosen
    else if chosen.length + (rem + 1 + (if last then 0 else 1)) / 2 < 5 then true
    else
      bt19_5 F4 rem false chosen &&
      (if last then true else bt19_5 F4 rem true (idx :: chosen))

private lemma maxIndPath_sound (ok : ℕ → Bool) (lo : ℕ) :
    ∀ (n : ℕ) (S : Finset ℕ) (dp0 dp1 : ℕ),
      (∀ i ∈ S, lo ≤ i ∧ i < lo + n) →
      (∀ i ∈ S, ok i = true) →
      (∀ i ∈ S, i + 1 ∉ S) →
      (lo ∉ S → dp0 ≤ dp1 → True) →
      S.card + (if lo ∈ S then dp0 else max dp0 dp1) ≤ maxIndPath ok lo n dp0 dp1 := by
  intro n; induction n generalizing lo with
  | zero =>
    intro S dp0 dp1 hrg _ _ _
    have hemp : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => by have := hrg i hi; omega)
    subst hemp; simp [maxIndPath]
  | succ n ih =>
    intro S dp0 dp1 hrg hok hnc _
    dsimp only [maxIndPath]
    by_cases hlo : lo ∈ S
    · have hoklo : ok lo = true := hok lo hlo
      have hlo1 : lo + 1 ∉ S := hnc lo hlo
      let S' := S.erase lo
      have hS'card : S'.card + 1 = S.card := by rw [Finset.card_erase_of_mem hlo]; have := Finset.card_pos.mpr ⟨lo, hlo⟩; omega
      have hih := ih (lo + 1) S' (max dp0 dp1) (dp0 + 1)
        (fun i hi => by have := hrg i (Finset.mem_erase.mp hi).2; have hne := (Finset.mem_erase.mp hi).1; omega)
        (fun i hi => hok i (Finset.mem_erase.mp hi).2)
        (fun i hi h1 => hnc i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp h1).2)
        (fun _ _ => trivial)
      have hlo1' : lo + 1 ∉ S' := fun h => hlo1 (Finset.mem_erase.mp h).2
      simp only [hoklo, ↓reduceIte, hlo, hlo1'] at hih ⊢
      have hle : dp0 + 1 ≤ max (max dp0 dp1) (dp0 + 1) := le_max_right _ _
      omega
    · have hih := ih (lo + 1) S (max dp0 dp1) (if ok lo then dp0 + 1 else dp0)
        (fun i hi => by have := hrg i hi; have : i ≠ lo := fun h => hlo (h ▸ hi); omega)
        hok hnc (fun _ _ => trivial)
      simp only [hlo, ↓reduceIte] at hih ⊢
      have h1 : max dp0 dp1 ≤ max (max dp0 dp1) (if ok lo then dp0 + 1 else dp0) := le_max_left _ _
      split_ifs at hih ⊢ <;> omega

private lemma maxIndCyc19_sound (ok : ℕ → Bool) (S : Finset ℕ)
    (hrg : ∀ i ∈ S, i < 19) (hok : ∀ i ∈ S, ok i = true)
    (hnc : ∀ i ∈ S, (i + 1) % 19 ∉ S) :
    S.card ≤ maxIndCyc19 ok := by
  dsimp only [maxIndCyc19]
  by_cases h0 : 0 ∈ S
  · have hok0 : ok 0 = true := hok 0 h0
    have hn1 : 1 ∉ S := hnc 0 h0
    have hn18 : 18 ∉ S := fun h18 => hnc 18 h18 (by simpa using h0)
    let S' := S.erase 0
    have hS'card : S'.card + 1 = S.card := by rw [Finset.card_erase_of_mem h0]; have := Finset.card_pos.mpr ⟨0, h0⟩; omega
    have h1 := maxIndPath_sound ok 2 16 S' 1 1
      (fun i hi => by
        have hlt := hrg i (Finset.mem_erase.mp hi).2
        have hne0 := (Finset.mem_erase.mp hi).1
        have hne1 : i ≠ 1 := fun h => hn1 (h ▸ (Finset.mem_erase.mp hi).2)
        have hne18 : i ≠ 18 := fun h => hn18 (h ▸ (Finset.mem_erase.mp hi).2)
        omega)
      (fun i hi => hok i (Finset.mem_erase.mp hi).2)
      (fun i hi h1 => by
        have hlt := hrg i (Finset.mem_erase.mp hi).2
        have hne18 : i ≠ 18 := fun h => hn18 (h ▸ (Finset.mem_erase.mp hi).2)
        exact hnc i (Finset.mem_erase.mp hi).2 (by rw [Nat.mod_eq_of_lt (by omega)]; exact (Finset.mem_erase.mp h1).2))
      (fun _ _ => trivial)
    simp only [hok0, ↓reduceIte] at h1 ⊢
    split_ifs at h1 <;> omega
  · have h1 := maxIndPath_sound ok 1 18 S 0 0
      (fun i hi => by have := hrg i hi; have : i ≠ 0 := fun h => h0 (h ▸ hi); omega)
      hok
      (fun i hi h1 => by
        have hlt := hrg i hi
        by_cases h18 : i = 18
        · subst h18; have := hrg 19 h1; omega
        · exact hnc i hi (by rwa [Nat.mod_eq_of_lt (by omega)]))
      (fun _ _ => trivial)
    split_ifs at h1 <;> omega

private lemma bt19_5_sound (F : List ℕ) (hFlt : ∀ r ∈ F, r < 19)
    (hbt : bt19_5 (F.map (fun r => (5 * r) % 19)) 17 true [0] = true)
    (A B : Finset (ZMod 19))
    (hno4A : ∀ x ∈ A, x + 4 ∉ A) (hno4B : ∀ y ∈ B, y + 4 ∉ B)
    (hforb : ∀ x ∈ A, ∀ y ∈ B, ∀ r ∈ F, y ≠ x + (r : ZMod 19))
    (hA5 : 5 ≤ A.card) (hB5 : 5 ≤ B.card) : False := by
  let F4 := F.map (fun r => (5 * r) % 19)
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  let As := A.image (fun x => x - a0)
  let Bs := B.image (fun y => y - a0)
  have h0As : (0 : ZMod 19) ∈ As := Finset.mem_image.mpr ⟨a0, ha0, sub_self a0⟩
  have hAsc : As.card = A.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have hBsc : Bs.card = B.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have h45 : (5 : ZMod 19) * 4 = 1 := by decide
  have hmul4_inj : ∀ i j : ℕ, i < 19 → j < 19 → ((4 * i : ℕ) : ZMod 19) = ((4 * j : ℕ) : ZMod 19) → i = j := by
    intro i j hi hj h
    have hz : (i : ZMod 19) = (j : ZMod 19) := by
      push_cast at h
      calc (i : ZMod 19) = (5 * 4) * (i : ZMod 19) := by rw [h45, one_mul]
        _ = 5 * (4 * (i : ZMod 19)) := by ring
        _ = 5 * (4 * (j : ZMod 19)) := by rw [h]
        _ = (5 * 4) * (j : ZMod 19) := by ring
        _ = (j : ZMod 19) := by rw [h45, one_mul]
    have hv := congrArg ZMod.val hz; rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hv
  let SA : Finset ℕ := (Finset.range 19).filter (fun i => ((4 * i : ℕ) : ZMod 19) ∈ As)
  let SB : Finset ℕ := (Finset.range 19).filter (fun j => ((4 * j : ℕ) : ZMod 19) ∈ Bs)
  have hSA_card : SA.card = As.card := by
    refine Finset.card_bij (fun i _ => ((4 * i : ℕ) : ZMod 19))
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun a ha b hb h => hmul4_inj a b (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) h)
      (fun z hz => ⟨(5 * z).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat, ← mul_assoc, show (4 : ZMod 19) * 5 = 1 by decide, one_mul]; exact hz⟩,
        by rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat, ← mul_assoc, show (4 : ZMod 19) * 5 = 1 by decide, one_mul]⟩)
  have hSB_card : SB.card = Bs.card := by
    refine Finset.card_bij (fun i _ => ((4 * i : ℕ) : ZMod 19))
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun a ha b hb h => hmul4_inj a b (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) h)
      (fun z hz => ⟨(5 * z).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat, ← mul_assoc, show (4 : ZMod 19) * 5 = 1 by decide, one_mul]; exact hz⟩,
        by rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat, ← mul_assoc, show (4 : ZMod 19) * 5 = 1 by decide, one_mul]⟩)
  have h0SA : 0 ∈ SA := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using h0As⟩
  have hSAnc : ∀ i ∈ SA, (i + 1) % 19 ∉ SA := by
    intro i hi h1
    obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).2
    have h4 : (((4 * ((i + 1) % 19) : ℕ) : ZMod 19)) = ((4 * i : ℕ) : ZMod 19) + 4 := by
      rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
    exact hno4A a ha (by convert hb using 1; linear_combination hae - hbe - h4)
  have hSBnc : ∀ j ∈ SB, (j + 1) % 19 ∉ SB := by
    intro j hj h1
    obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).2
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).2
    have h4 : (((4 * ((j + 1) % 19) : ℕ) : ZMod 19)) = ((4 * j : ℕ) : ZMod 19) + 4 := by
      rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
    exact hno4B a ha (by convert hb using 1; linear_combination hae - hbe - h4)
  have hn18 : 18 ∉ SA := fun h18 => hSAnc 18 h18 (by simpa using h0SA)
  have hcheck_false : ∀ chosen : List ℕ, (∀ i ∈ chosen, i ∈ SA) → check19F F4 chosen = true → False := by
    intro chosen hch hck
    dsimp only [check19F] at hck
    have hle4 : maxIndCyc19 (fun j => chosen.all (fun a => F4.all (fun f => ((a + f) % 19) != j))) ≤ 4 :=
      of_decide_eq_true hck
    have hok : ∀ j ∈ SB, chosen.all (fun a => F4.all (fun f => ((a + f) % 19) != j)) = true := by
      intro j hj
      rw [List.all_eq_true]; intro a ha
      rw [List.all_eq_true]; intro f hf
      simp only [bne_iff_ne, ne_eq]
      intro heq
      obtain ⟨r, hrF, rfl⟩ := List.mem_map.mp hf
      obtain ⟨x, hxA, hxe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hch a ha)).2
      obtain ⟨y, hyB, hye⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).2
      have h4j : ((4 * j : ℕ) : ZMod 19) = ((4 * a : ℕ) : ZMod 19) + (r : ZMod 19) := by
        rw [← heq, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul,
            Nat.cast_ofNat, Nat.cast_ofNat, mul_add, ← mul_assoc, show (4 : ZMod 19) * 5 = 1 by decide, one_mul]
      exact hforb x hxA y hyB r hrF (by linear_combination hye - hxe + h4j)
    have hSB_le := maxIndCyc19_sound _ SB (fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hok hSBnc
    omega
  -- Pick any 5-element subset SA5 ⊆ SA containing 0
  have hmain : ∀ (rem : ℕ) (last : Bool) (chosen : List ℕ), rem ≤ 17 → chosen.Nodup →
      (last = true → (18 - rem) ∉ SA) →
      (∀ i, i ∈ chosen ↔ i ∈ SA ∧ i < 18 - rem) →
      bt19_5 F4 rem last chosen = true → False := by
    intro rem; induction rem with
    | zero =>
      intro last chosen _ hnd _ hmem hbt'
      have hlen : chosen.length = SA.card := by
        have hset : chosen.toFinset = SA := by
          ext i; rw [List.mem_toFinset, hmem]
          exact ⟨fun h => h.1, fun h => ⟨h, by have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; have : i ≠ 18 := fun he => hn18 (he ▸ h); omega⟩⟩
        rw [← hset, List.toFinset_card_of_nodup hnd]
      simp only [bt19_5, show ¬ (chosen.length < 5) by omega, ↓reduceIte] at hbt'
      exact hcheck_false chosen (fun i hi => (hmem i).mp hi |>.1) hbt'
    | succ rem ih =>
      intro last chosen hrem hnd hlast hmem hbt'
      let idx := 18 - (rem + 1)
      by_cases hlen5 : chosen.length = 5
      · simp only [bt19_5, show (chosen.length == 5) = true from beq_iff_eq.mpr hlen5, ↓reduceIte] at hbt'
        exact hcheck_false chosen (fun i hi => (hmem i).mp hi |>.1) hbt'
      · have hlen_lt : chosen.length = (SA.filter (fun i => i < idx)).card := by
          have hset : chosen.toFinset = SA.filter (fun i => i < idx) := by
            ext i; rw [List.mem_toFinset, Finset.mem_filter, hmem]
          rw [← hset, List.toFinset_card_of_nodup hnd]
        have hrem_card : (SA.filter (fun i => ¬ i < idx)).card ≤ (rem + 1 + (if last then 0 else 1)) / 2 := by
          let R := SA.filter (fun i => ¬ i < idx)
          have hRnc : ∀ i ∈ R, i + 1 ∉ R := fun i hi h1 => by
            have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
            have hne18 : i ≠ 18 := fun h => hn18 (h ▸ (Finset.mem_filter.mp hi).1)
            exact hSAnc i (Finset.mem_filter.mp hi).1 (by rw [Nat.mod_eq_of_lt (by omega)]; exact (Finset.mem_filter.mp h1).1)
          have hdisjR : Disjoint R (R.image (· + 1)) := by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz2; exact hRnc i hi hz1
          have hloR : ∀ i ∈ R, (if last then idx + 1 else idx) ≤ i ∧ i < 18 := by
            intro i hi
            have hiSA := (Finset.mem_filter.mp hi).1
            have hge := (Finset.mem_filter.mp hi).2
            have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hiSA).1
            have hne18 : i ≠ 18 := fun h => hn18 (h ▸ hiSA)
            split_ifs with hl
            · have : i ≠ idx := fun h => hlast hl (by convert hiSA using 1; omega)
              omega
            · omega
          have hsub : R ∪ R.image (· + 1) ⊆ Finset.Ico (if last then idx + 1 else idx) 19 := by
            intro z hz; rcases Finset.mem_union.mp hz with h | h
            · have := hloR z h; exact Finset.mem_Ico.mpr ⟨this.1, by omega⟩
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h; have := hloR i hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisjR, Finset.card_image_of_injective _ (add_left_injective 1), Nat.card_Ico] at hc
          change R.card ≤ (rem + 1 + if last = true then 0 else 1) / 2
          split_ifs at hc ⊢ <;> omega
        have hsplit := Finset.card_filter_add_card_filter_not (s := SA) (p := fun i => i < idx)
        have hnot_pr : ¬ (chosen.length + (rem + 1 + (if last then 0 else 1)) / 2 < 5) := by omega
        have hneq5 : (chosen.length == 5) = false := beq_eq_false_iff_ne.mpr hlen5
        simp only [bt19_5, hneq5, hnot_pr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hbt'
        by_cases hidx : idx ∈ SA
        · have hlastf : last = false := by cases last; rfl; exact absurd hidx (hlast rfl)
          have hbt2 := hbt'.2
          change (if last then true else bt19_5 F4 rem true (idx :: chosen)) = true at hbt2
          simp only [hlastf, Bool.false_eq_true, ↓reduceIte] at hbt2
          have hnot_in : idx ∉ chosen := fun h => by have := ((hmem idx).mp h).2; omega
          exact ih true (idx :: chosen) (by omega) (List.nodup_cons.mpr ⟨hnot_in, hnd⟩)
            (fun _ => by
              have h := hSAnc idx hidx
              rwa [Nat.mod_eq_of_lt (by omega), show idx + 1 = 18 - rem by omega] at h)
            (fun i => by
              simp only [List.mem_cons, hmem]; constructor
              · rintro (rfl | ⟨h1, h2⟩); exact ⟨hidx, by omega⟩; exact ⟨h1, by omega⟩
              · rintro ⟨h1, h2⟩; by_cases hie : i = idx; exact Or.inl hie; exact Or.inr ⟨h1, by omega⟩) hbt2
        · exact ih false chosen (by omega) hnd (fun h => Bool.noConfusion h)
            (fun i => by
              rw [hmem]; constructor
              · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
              · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; by_contra hge; have : idx = i := (by omega); exact hidx (this ▸ h1)) hbt'.1
  exact hmain 17 true [0] (le_refl 17) (by simp)
    (fun _ => by have := hSAnc 0 h0SA; simpa using this)
    (fun i => by
      simp only [List.mem_singleton]; constructor
      · rintro rfl; exact ⟨h0SA, by omega⟩
      · rintro ⟨_, h2⟩; omega) hbt

private lemma bt19_5_K5 : bt19_5 ([5, 6, 7, 8, 11, 12, 13, 14].map (fun r => (5 * r) % 19)) 17 true [0] = true := by decide
private lemma bt19_5_t6 : bt19_5 ([6, 7, 8, 9, 10, 11, 12, 13].map (fun r => (5 * r) % 19)) 17 true [0] = true := by decide

/-- **Sharp `L = 19, d = 2` (`C_17`-free) Williamson Bound for `t >= 5`:**
For any Williamson panconnected `H0` of size `t >= 5` disjoint from `O` (`L = 19`):
`e(H0, O) <= 5 * |H0|`. -/
theorem will_L19_tge5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph 17 ⊑ G))
    {f : Fin 19 → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin 19, G.Adj (f i) (f (i + 1)))
    (H0 : Finset V) (hdisj : ∀ u ∈ H0, ∀ i : Fin 19, u ≠ f i)
    (ht_lo : 5 ≤ H0.card)
    (hdeg : ∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card) :
    ∑ u ∈ H0, (Finset.univ.filter (fun x : Fin 19 => G.Adj u (f x))).card ≤ 5 * H0.card := by
  let degO : V → ℕ := fun u => (Finset.univ.filter (fun x : Fin 19 => G.Adj u (f x))).card
  have hH0_ne : H0.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u0, hu0H, hu0_max⟩ := Finset.exists_max_image H0 degO hH0_ne
  let H1 := H0.erase u0
  have hH1_card : H1.card = H0.card - 1 := Finset.card_erase_of_mem hu0H
  have hH1_ne : H1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0H1, hv0_max⟩ := Finset.exists_max_image H1 degO hH1_ne
  have hv0H : v0 ∈ H0 := (Finset.mem_erase.mp hv0H1).2
  have hv0_ne : v0 ≠ u0 := (Finset.mem_erase.mp hv0H1).1
  let toFin : ZMod 19 → Fin 19 := fun z => ⟨z.val, ZMod.val_lt z⟩
  have htoFin_add : ∀ (z : ZMod 19) (r : ℕ) (hr : r < 19), toFin (z + (r : ZMod 19)) = toFin z + ⟨r, hr⟩ := fun z r hr => by
    apply Fin.ext; dsimp only [toFin]; rw [ZMod.val_add, Fin.val_add, ZMod.val_natCast_of_lt hr]
  let Az : Finset (ZMod 19) := Finset.univ.filter (fun z => G.Adj u0 (f (toFin z)))
  let Bz : Finset (ZMod 19) := Finset.univ.filter (fun z => G.Adj v0 (f (toFin z)))
  have hAcard : Az.card = degO u0 := by
    refine Finset.card_bij (fun z _ => toFin z)
      (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
      (fun a _ b _ h => ZMod.val_injective 19 (congrArg Fin.val h))
      (fun x hx => ⟨(x.val : ZMod 19), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        convert (Finset.mem_filter.mp hx).2 using 2; apply Fin.ext; exact ZMod.val_natCast_of_lt x.isLt⟩,
        by apply Fin.ext; exact ZMod.val_natCast_of_lt x.isLt⟩)
  have hBcard : Bz.card = degO v0 := by
    refine Finset.card_bij (fun z _ => toFin z)
      (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
      (fun a _ b _ h => ZMod.val_injective 19 (congrArg Fin.val h))
      (fun x hx => ⟨(x.val : ZMod 19), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        convert (Finset.mem_filter.mp hx).2 using 2; apply Fin.ext; exact ZMod.val_natCast_of_lt x.isLt⟩,
        by apply Fin.ext; exact ZMod.val_natCast_of_lt x.isLt⟩)
  have hno4 : ∀ w ∈ H0, let Wz : Finset (ZMod 19) := Finset.univ.filter (fun z => G.Adj w (f (toFin z)))
      ∀ x ∈ Wz, x + 4 ∉ Wz := by
    intro w hw Wz x hx hx4
    have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp hx4).2
    have h4eq : toFin (x + 4) = toFin x + ⟨4, by omega⟩ := by
      have := htoFin_add x 4 (by omega); simpa using this
    rw [h4eq] at h2
    exact single_no_gap_d2 (k := 8) (d := 2) (by omega) (by omega) hno hfinj hcyc (hdisj w hw) h1 h2
  have hu0_le9 : degO u0 ≤ 9 := by
    have hdisj4 : Disjoint Az (Az.image (· + 4)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz2; exact hno4 u0 hu0H x hx hz1
    have hle := Finset.card_le_univ (Az ∪ Az.image (· + 4))
    rw [Finset.card_union_of_disjoint hdisj4, Finset.card_image_of_injective _ (add_left_injective (4 : ZMod 19)),
        ZMod.card, hAcard] at hle
    omega
  have hpan : ∀ a b : ↑H0, a ≠ b → ∀ l, 2 ≤ l → l ≤ H0.card - 1 →
      GraphLib.HasPath (G.induce (H0 : Set V)) a b l := by
    have hcardH : Fintype.card (↑H0) = H0.card := Fintype.card_coe H0
    have hdegH : ∀ a : ↑H0, (H0.card + 1) / 2 + 1 ≤ (G.induce (H0 : Set V)).degree a := by
      intro a
      rw [← (G.induce (H0 : Set V)).card_neighborFinset_eq_degree]
      have hbij : (H0.filter (G.Adj a.val)).card ≤ ((G.induce (H0 : Set V)).neighborFinset a).card := by
        refine Finset.card_le_card_of_injOn (fun w => if hw : w ∈ H0 then ⟨w, hw⟩ else a) ?_ ?_
        · intro w hw; simp only [Finset.mem_coe, Finset.mem_filter] at hw
          simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, hw.1, ↓reduceDIte]; exact hw.2
        · intro w1 hw1 w2 hw2 heq; simp only [Finset.mem_coe, Finset.mem_filter] at hw1 hw2
          simp only [hw1.1, hw2.1, ↓reduceDIte] at heq; exact congrArg Subtype.val heq
      exact le_trans (hdeg a.val a.2) hbij
    exact GraphLib.williamson_panconnected H0.card (G.induce (H0 : Set V)) hcardH (by omega) hdegH
  have hforb_path : ∀ l : ℕ, 1 ≤ l →
      (GraphLib.HasPath (G.induce (H0 : Set V)) ⟨u0, hu0H⟩ ⟨v0, hv0H⟩ l ∧
       GraphLib.HasPath (G.induce (H0 : Set V)) ⟨v0, hv0H⟩ ⟨u0, hu0H⟩ l) →
      l ≤ 12 →
      ∀ x ∈ Az, ∀ y ∈ Bz, y ≠ x + ((l + 4 : ℕ) : ZMod 19) ∧ y ≠ x + ((15 - l : ℕ) : ZMod 19) := by
    intro l hl1 ⟨hp1, hp2⟩ hl12 x hx y hy
    have hux := (Finset.mem_filter.mp hx).2; have hvy := (Finset.mem_filter.mp hy).2
    refine ⟨fun heq => ?_, fun heq => ?_⟩
    · have hyf : toFin y = toFin x + ⟨l + 4, by omega⟩ := by rw [heq]; exact htoFin_add x (l + 4) (by omega)
      exact hno (cycle_of_path_and_arc (L := 19) (n := 17) (l := l) (r := l + 4)
        (by omega) (by omega) (by omega) (by omega) (by omega) hfinj hcyc hdisj hp1 hyf hux hvy)
    · have hxf : toFin x = toFin y + ⟨l + 4, by omega⟩ := by
        have hx' : x = y + ((l + 4 : ℕ) : ZMod 19) := by
          have h19 : ((15 - l : ℕ) : ZMod 19) + ((l + 4 : ℕ) : ZMod 19) = 0 := by
            rw [← Nat.cast_add, show 15 - l + (l + 4) = 19 by omega, ZMod.natCast_self]
          linear_combination -heq - h19
        rw [hx']; exact htoFin_add y (l + 4) (by omega)
      exact hno (cycle_of_path_and_arc (L := 19) (n := 17) (l := l) (r := l + 4)
        (by omega) (by omega) (by omega) (by omega) (by omega) hfinj hcyc hdisj hp2 hxf hvy hux)
  have hv0_le4 : degO v0 ≤ 4 := by
    by_contra hgt; push Not at hgt
    have hv0_le_u0 : degO v0 ≤ degO u0 := hu0_max v0 hv0H
    have hA5 : 5 ≤ Az.card := by omega
    have hB5 : 5 ≤ Bz.card := by omega
    by_cases ht5 : H0.card = 5
    · have huv_adj : G.Adj u0 v0 := by
        have hdu := hdeg u0 hu0H
        have hsub : H0.filter (G.Adj u0) ⊆ H0.erase u0 := fun w hw =>
          Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hw).2).symm, (Finset.mem_filter.mp hw).1⟩
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hu0H]; omega)
        have : v0 ∈ H0.filter (G.Adj u0) := by rw [heq]; exact hv0H1
        exact (Finset.mem_filter.mp this).2
      have hp1 : GraphLib.HasPath (G.induce (H0 : Set V)) ⟨u0, hu0H⟩ ⟨v0, hv0H⟩ 1 :=
        ⟨SimpleGraph.Walk.cons (show (G.induce (H0 : Set V)).Adj ⟨u0, hu0H⟩ ⟨v0, hv0H⟩ from huv_adj) SimpleGraph.Walk.nil,
         SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hv0_ne.symm]), rfl⟩
      have hp1' : GraphLib.HasPath (G.induce (H0 : Set V)) ⟨v0, hv0H⟩ ⟨u0, hu0H⟩ 1 :=
        ⟨SimpleGraph.Walk.cons (show (G.induce (H0 : Set V)).Adj ⟨v0, hv0H⟩ ⟨u0, hu0H⟩ from huv_adj.symm) SimpleGraph.Walk.nil,
         SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hv0_ne]), rfl⟩
      refine bt19_5_sound [5, 6, 7, 8, 11, 12, 13, 14] (by decide) bt19_5_K5 Az Bz
        (hno4 u0 hu0H) (hno4 v0 hv0H) (fun x hx y hy r hr => ?_) hA5 hB5
      have hne_sub : (⟨u0, hu0H⟩ : ↑H0) ≠ ⟨v0, hv0H⟩ := fun h => hv0_ne (congrArg Subtype.val h).symm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hforb_path 1 (by omega) ⟨hp1, hp1'⟩ (by omega) x hx y hy).1
      · exact (hforb_path 2 (by omega) ⟨hpan _ _ hne_sub 2 (by omega) (by omega), hpan _ _ hne_sub.symm 2 (by omega) (by omega)⟩ (by omega) x hx y hy).1
      · exact (hforb_path 3 (by omega) ⟨hpan _ _ hne_sub 3 (by omega) (by omega), hpan _ _ hne_sub.symm 3 (by omega) (by omega)⟩ (by omega) x hx y hy).1
      · exact (hforb_path 4 (by omega) ⟨hpan _ _ hne_sub 4 (by omega) (by omega), hpan _ _ hne_sub.symm 4 (by omega) (by omega)⟩ (by omega) x hx y hy).1
      · exact (hforb_path 4 (by omega) ⟨hpan _ _ hne_sub 4 (by omega) (by omega), hpan _ _ hne_sub.symm 4 (by omega) (by omega)⟩ (by omega) x hx y hy).2
      · exact (hforb_path 3 (by omega) ⟨hpan _ _ hne_sub 3 (by omega) (by omega), hpan _ _ hne_sub.symm 3 (by omega) (by omega)⟩ (by omega) x hx y hy).2
      · exact (hforb_path 2 (by omega) ⟨hpan _ _ hne_sub 2 (by omega) (by omega), hpan _ _ hne_sub.symm 2 (by omega) (by omega)⟩ (by omega) x hx y hy).2
      · exact (hforb_path 1 (by omega) ⟨hp1, hp1'⟩ (by omega) x hx y hy).2
    · refine bt19_5_sound [6, 7, 8, 9, 10, 11, 12, 13] (by decide) bt19_5_t6 Az Bz
        (hno4 u0 hu0H) (hno4 v0 hv0H) (fun x hx y hy r hr => ?_) hA5 hB5
      have hne_sub : (⟨u0, hu0H⟩ : ↑H0) ≠ ⟨v0, hv0H⟩ := fun h => hv0_ne (congrArg Subtype.val h).symm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hforb_path 2 (by omega) ⟨hpan _ _ hne_sub 2 (by omega) (by omega), hpan _ _ hne_sub.symm 2 (by omega) (by omega)⟩ (by omega) x hx y hy).1
      · exact (hforb_path 3 (by omega) ⟨hpan _ _ hne_sub 3 (by omega) (by omega), hpan _ _ hne_sub.symm 3 (by omega) (by omega)⟩ (by omega) x hx y hy).1
      · exact (hforb_path 4 (by omega) ⟨hpan _ _ hne_sub 4 (by omega) (by omega), hpan _ _ hne_sub.symm 4 (by omega) (by omega)⟩ (by omega) x hx y hy).1
      · exact (hforb_path 5 (by omega) ⟨hpan _ _ hne_sub 5 (by omega) (by omega), hpan _ _ hne_sub.symm 5 (by omega) (by omega)⟩ (by omega) x hx y hy).1
      · exact (hforb_path 5 (by omega) ⟨hpan _ _ hne_sub 5 (by omega) (by omega), hpan _ _ hne_sub.symm 5 (by omega) (by omega)⟩ (by omega) x hx y hy).2
      · exact (hforb_path 4 (by omega) ⟨hpan _ _ hne_sub 4 (by omega) (by omega), hpan _ _ hne_sub.symm 4 (by omega) (by omega)⟩ (by omega) x hx y hy).2
      · exact (hforb_path 3 (by omega) ⟨hpan _ _ hne_sub 3 (by omega) (by omega), hpan _ _ hne_sub.symm 3 (by omega) (by omega)⟩ (by omega) x hx y hy).2
      · exact (hforb_path 2 (by omega) ⟨hpan _ _ hne_sub 2 (by omega) (by omega), hpan _ _ hne_sub.symm 2 (by omega) (by omega)⟩ (by omega) x hx y hy).2
  have hsum_split : ∑ u ∈ H0, degO u = degO u0 + ∑ u ∈ H1, degO u := by
    rw [← Finset.add_sum_erase H0 degO hu0H]
  have hrest : ∑ u ∈ H1, degO u ≤ H1.card * 4 := by
    calc ∑ u ∈ H1, degO u ≤ ∑ _u ∈ H1, 4 := Finset.sum_le_sum (fun u hu => le_trans (hv0_max u hu) hv0_le4)
      _ = H1.card * 4 := by simp
  change ∑ u ∈ H0, degO u ≤ 5 * H0.card
  rw [hsum_split]
  omega

end OddWillCross

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro m k d hk hd G _ hno f hfinj hcyc H0 hdisjO ht4 hdeg
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hd12 hkd ht_lo ht_hi a0 hcap
    exact OddWillCross.williamson_cross_edge_bound_cap hk hd hd12 hkd hno hfinj hcyc H0 hdisjO ht_lo ht_hi hdeg a0 hcap
  · intro ht_le a0 hcap lo hi hlo1 hhiL hlohi hforb
    exact OddWillCross.will_sym_1shift_bound hk hd hno hfinj hcyc H0 hdisjO ht4 ht_le hdeg a0 hcap lo hi hlo1 hhiL hlohi hforb
  · intro hk8 hd2 ht5
    subst hk8; subst hd2
    exact OddWillCross.will_L19_tge5 hno hfinj hcyc H0 hdisjO ht5 hdeg
