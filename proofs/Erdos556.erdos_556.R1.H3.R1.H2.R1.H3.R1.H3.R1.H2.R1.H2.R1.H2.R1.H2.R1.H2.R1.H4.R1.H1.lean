import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

/-!
# Proof `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1`

Proves the AsymDFLY cross-edge oracle (`asym_dfly_cross_hi_a_any`, `asym_dfly_R_cluster_cap`,
`asym_dfly_dp2_hi_a_ext_deg4`, `asym_dfly_dp2_hi_a_sharp`, `dfly_L19_44`) from `DiracBondy`,
`AsymDFLY`, and `OddShiftDFLY`.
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


/-! ### Section 1: Four Elementary Path-Lengthening Surgeries (`l -> l + 2`) -/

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

/-! ### Section 2: Bipartite Parity & Common-Neighbor Helpers -/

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

/-! ### Section 3: Step 1 (Base Lengths 2, 3, 4) & Step 2 (Inductive Lengthening `l -> l + 2`) -/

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

/-! ### Section 4: Main Asymmetric DFLY Bipanconnectivity Theorem -/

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


/-!
# Lemma 6: 6-Line Shift-Union AsymDFLY Cross-Edge Bound (`OddShiftDFLY.lean`)

Proves BOTH regimes of the AsymDFLY cross-edge bound against an odd cycle `O` of length
`L = 2*k + 1 + d` (`k >= 250`, `2 <= d <= 50`, `Even d`) in a `C_{2k+1}`-free graph `G`:
1. `asym_dfly_cross_lo_a` (`d + 4 <= a <= k`):
   `4 * (e(A, O) + e(B, O)) <= (a + b) * (L - a + d + 4) + 8 * L`.
2. `asym_dfly_cross_hi_a` (`k + 1 <= a`):
   `2 * (e(A, O) + e(B, O)) <= 2 * b * (d + 4) + L`.
-/

namespace OddShiftDFLY

open SimpleGraph Finset

private lemma cycle_of_path_and_arc {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L n l r : ℕ} [NeZero L] [NeZero n]
    (hL3 : 3 ≤ L) (hn3 : 3 ≤ n) (hr_lo : 1 ≤ r) (hr_hi : r ≤ L - 1)
    (hn_eq : l + 2 + (L - r) = n)
    {f : Fin L → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin L, G.Adj (f i) (f (i + 1)))
    {S : Finset V} (hdisj : ∀ u ∈ S, ∀ i : Fin L, u ≠ f i)
    {u v : ↑S} (hp : GraphLib.HasPath (G.induce (S : Set V)) u v l)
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

/-- Extract `HasPath` inside `G.induce (A ∪ B)` from an AsymDFLY bipartite core `(A, B)`. -/
private lemma asym_dfly_induce_paths {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (A B : Finset V) (hdisj : Disjoint A B)
    (hA3 : 3 ≤ A.card) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) :
    let S := A ∪ B
    (∀ u v : ↑S, u.val ∈ A → v.val ∈ A → u ≠ v →
      ∀ l, 2 ≤ l → l ≤ 2 * A.card - 2 → l % 2 = 0 → GraphLib.HasPath (G.induce (S : Set V)) u v l) ∧
    (∀ u v : ↑S, u.val ∈ B → v.val ∈ B → u ≠ v →
      ∀ l, 2 ≤ l → l ≤ 2 * A.card - 2 → l % 2 = 0 → GraphLib.HasPath (G.induce (S : Set V)) u v l) ∧
    (∀ u v : ↑S, u.val ∈ A → v.val ∈ B →
      ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) ∧
    (∀ u v : ↑S, u.val ∈ B → v.val ∈ A →
      ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) := by
  intro S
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
    { X := Xh, Y := Yh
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
  have hlift : ∀ {u v : ↑S} {l : ℕ}, GraphLib.HasPath H u v l → GraphLib.HasPath (G.induce (S : Set V)) u v l := by
    intro u v l ⟨p, hp, hlen⟩
    let hom : H →g G.induce (S : Set V) := ⟨id, fun h => h.1⟩
    refine ⟨p.map hom, SimpleGraph.Walk.IsPath.mk' (by rw [SimpleGraph.Walk.support_map]; exact hp.support_nodup.map (fun _ _ h => h)), by simp [hlen]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v hu hv hne l hl1 hl2 hpar
    exact hlift (hdfly.1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hne l hl1
      (by rw [show Bip.X.card = A.card from hXh_card]; exact hl2) hpar)
  · intro u v hu hv hne l hl1 hl2 hpar
    exact hlift (hdfly.2.2.2 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hne l hl1
      (by rw [show Bip.X.card = A.card from hXh_card, show Bip.Y.card = B.card from hYh_card]; omega) hpar)
  · intro u v hu hv l hl1 hl2 hpar
    exact hlift (hdfly.2.1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) l hl1
      (by rw [show Bip.X.card = A.card from hXh_card]; exact hl2) hpar)
  · intro u v hu hv l hl1 hl2 hpar
    exact hlift (hdfly.2.2.1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) l hl1
      (by rw [show Bip.X.card = A.card from hXh_card]; exact hl2) hpar)

/-- Doubling bijection `phi : Fin L → Fin L`, `x ↦ 2 * x` for odd `L`. -/
private lemma doubling_bijective {L : ℕ} [NeZero L] (hodd : Odd L) :
    Function.Bijective (fun x : Fin L => x + x) := by
  have hfin : Fintype.card (Fin L) = Fintype.card (Fin L) := rfl
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  rcases hodd with ⟨m, hL⟩
  intro a b hab
  have hv := congrArg Fin.val hab
  rw [Fin.val_add, Fin.val_add] at hv
  have ha := a.isLt; have hb := b.isLt
  have hcase : ∀ x : ℕ, x < L → (x + x) % L = if x + x < L then x + x else x + x - L := by
    intro x hx
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hcase a.val ha, hcase b.val hb] at hv
  split_ifs at hv <;> exact Fin.ext (by omega)

private lemma doubling_add_mk {L : ℕ} [NeZero L] (x : Fin L) (t : ℕ) (ht : 2 * t < L) :
    (x + ⟨t, by omega⟩) + (x + ⟨t, by omega⟩) = (x + x) + ⟨2 * t, ht⟩ := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add]
  simp only [Nat.mod_add_mod, Nat.add_mod_mod]
  congr 1; omega

/-- **Lemma 6, Regime 2 (`k + 1 <= a`, any even `d >= 2`, `k >= 5`):**
`2 * (e(A, O) + e(B, O)) <= 2 * b * (d + 4) + L`. -/
theorem asym_dfly_cross_hi_a_any {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 5 ≤ k) (hd_lo : 2 ≤ d) (hd_ev : Even d)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (A B : Finset V) (hdisj : Disjoint A B)
    (hdisjO : ∀ u ∈ A ∪ B, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (hA_lo : k + 1 ≤ A.card) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) :
    2 * (∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card +
         ∑ v ∈ B, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj v (f x))).card) ≤
      2 * B.card * (d + 4) + (2 * k + 1 + d) := by
  let L := 2 * k + 1 + d
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  rcases hd_ev with ⟨d2, hd_eq⟩
  have hLodd : Odd L := ⟨k + d2, by omega⟩
  let g : ℕ := d2 + 1
  have h2g : 2 * g = d + 2 := by omega
  let S := A ∪ B
  have hpaths := asym_dfly_induce_paths A B hdisj (by omega) hAB hdegA hdegB
  let dbl : Fin L → Fin L := fun z => z + z
  have hdbl_bij : Function.Bijective dbl := doubling_bijective hLodd
  let NZ : V → Finset (Fin L) := fun u => Finset.univ.filter (fun z : Fin L => G.Adj u (f (dbl z)))
  let degO : V → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card
  have hNZ_card : ∀ u, (NZ u).card = degO u := by
    intro u
    refine Finset.card_bij (fun z _ => dbl z) ?_ ?_ ?_
    · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
    · intro a _ b _ h; exact hdbl_bij.1 h
    · intro x hx
      obtain ⟨z, rfl⟩ := hdbl_bij.2 x
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩
  let gf : Fin L := ⟨g, by omega⟩
  have hno_g : ∀ w ∈ S, Disjoint (NZ w) ((NZ w).image (· + gf)) := by
    intro w hwS
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.mp hz2
    have h1 : G.Adj w (f (dbl z0)) := (Finset.mem_filter.mp hz0).2
    have h2 : G.Adj w (f (dbl (z0 + gf))) := (Finset.mem_filter.mp hz1).2
    have hdbl_g : dbl (z0 + gf) = dbl z0 + ⟨d + 2, by omega⟩ := by
      have h := doubling_add_mk z0 g (by omega : 2 * g < L)
      have hfg : (⟨d + 2, by omega⟩ : Fin L) = ⟨2 * g, by omega⟩ := Fin.ext (by simp [h2g])
      rw [hfg]; exact h
    rw [hdbl_g] at h2
    exact single_no_gap_d2 (by omega) hd_lo hno hfinj hcyc (hdisjO w hwS) h1 h2
  have hdeg_half : ∀ w ∈ S, 2 * degO w ≤ L := by
    intro w hwS
    have h := Finset.card_le_univ (NZ w ∪ (NZ w).image (· + gf))
    rw [Finset.card_union_of_disjoint (hno_g w hwS),
        Finset.card_image_of_injective _ (add_left_injective gf),
        hNZ_card, Fintype.card_fin] at h
    omega
  -- Same-side pair bound: if u != v on the same side BOTH have degO > 0, then degO v <= g + 1 = d2 + 2!
  have hsame_cap : ∀ (W : Finset V), W ⊆ S →
      (∀ u v : ↑S, u.val ∈ W → v.val ∈ W → u ≠ v →
        ∀ l, 2 ≤ l → l ≤ 2 * A.card - 2 → l % 2 = 0 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      ∀ u ∈ W, ∀ v ∈ W, u ≠ v → 0 < degO u → degO v ≤ d2 + 2 := by
    intro W hWS hWpaths u huW v hvW huv hupos
    have huS := hWS huW; have hvS := hWS hvW
    obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by rw [hNZ_card]; exact hupos)
    have hforb : ∀ z ∈ NZ v, (z - z0 + gf).val < 2 * g + 1 := by
      intro z hz
      by_contra hge
      push Not at hge
      -- Let t = (z - z0).val; then g + 1 <= t <= L - g - 1!
      have ht_lo : g + 1 ≤ (z - z0).val ∧ (z - z0).val ≤ L - g - 1 := by
        have hv1 := (z - z0).isLt
        have hadd : (z - z0 + gf).val = ((z - z0).val + g) % L := Fin.val_add _ _
        rw [hadd] at hge
        by_cases hlt : (z - z0).val + g < L
        · rw [Nat.mod_eq_of_lt hlt] at hge; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hge; omega
      by_cases hhalf : (z - z0).val ≤ g + (k - 1)
      · let j := (z - z0).val - g
        have h2gj : 2 * (g + j) < L := by dsimp only [L, g, j]; omega
        have hjeq : z = z0 + ⟨g + j, by omega⟩ := by
          have hsub : z - z0 = ⟨g + j, by omega⟩ := Fin.ext (by simp [j]; omega)
          exact eq_add_of_sub_eq' hsub
        have hdbl_eq : dbl z = dbl z0 + ⟨2 * (g + j), h2gj⟩ := by
          have h := doubling_add_mk z0 (g + j) h2gj
          rw [← hjeq] at h; exact h
        have hpath := hWpaths ⟨u, huS⟩ ⟨v, hvS⟩ huW hvW (fun h => huv (congrArg Subtype.val h))
          (2 * j) (by omega) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath hdbl_eq (Finset.mem_filter.mp hz0).2 (Finset.mem_filter.mp hz).2)
      · -- Symmetric direction: z0 - z has value L - (z - z0).val ∈ [g + 1, g + k - 1]!
        have hrev : (z0 - z).val = L - (z - z0).val := by
          have h1 : (z - z0) + (z0 - z) = 0 := by abel
          have h2 := congrArg Fin.val h1
          rw [Fin.val_add] at h2; simp only [Fin.val_zero] at h2
          have := (z - z0).isLt; have := (z0 - z).isLt
          by_cases hlt : (z - z0).val + (z0 - z).val < L
          · rw [Nat.mod_eq_of_lt hlt] at h2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
        let j := (z0 - z).val - g
        have h2gj : 2 * (g + j) < L := by dsimp only [L, g, j]; omega
        have hjeq : z0 = z + ⟨g + j, by omega⟩ := by
          have hsub : z0 - z = ⟨g + j, by omega⟩ := Fin.ext (by simp [j]; omega)
          exact eq_add_of_sub_eq' hsub
        have hdbl_eq : dbl z0 = dbl z + ⟨2 * (g + j), h2gj⟩ := by
          have h := doubling_add_mk z (g + j) h2gj
          rw [← hjeq] at h; exact h
        have hpath := hWpaths ⟨v, hvS⟩ ⟨u, huS⟩ hvW huW (fun h => huv (congrArg Subtype.val h).symm)
          (2 * j) (by omega) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath hdbl_eq (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hz0).2)
    -- Map NZ v ∪ (NZ v + g) into [0, 3*g + 1)? Even better: map NZ v into Fin (2 * g + 1) and pair i with i + g!
    let M : Finset ℕ := (NZ v).image (fun z => (z - z0 + gf).val)
    have hM_card : M.card = degO v := by
      rw [← hNZ_card, Finset.card_image_of_injective]
      intro a b hab
      have h1 : a - z0 + gf = b - z0 + gf := Fin.ext hab
      have h2 := add_right_cancel h1
      exact sub_left_inj.mp h2
    have hM_sub : M ⊆ Finset.range (2 * g + 1) := by
      intro t ht
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_range.mpr (hforb z hz)
    have hM_nog : ∀ t ∈ M, t + g ∉ M := by
      intro t ht htg
      obtain ⟨z1, hz1, ht1⟩ := Finset.mem_image.mp ht
      obtain ⟨z2, hz2, ht2⟩ := Finset.mem_image.mp htg
      have hlt1 := hforb z1 hz1
      have hlt2 := hforb z2 hz2
      have hfeq : z2 - z0 + gf = (z1 - z0 + gf) + gf := by
        apply Fin.ext; rw [ht2, Fin.val_add, ht1]; change t + g = (t + g) % L
        exact (Nat.mod_eq_of_lt (by omega)).symm
      have hz2eq : z2 = z1 + gf := by
        have := add_right_cancel hfeq
        have hsub : z2 - z0 = (z1 + gf) - z0 := by
          calc z2 - z0 = (z1 - z0) + gf := this
            _ = (z1 + gf) - z0 := by abel
        exact sub_left_inj.mp hsub
      exact Finset.disjoint_left.mp (hno_g v hvS) hz2 (Finset.mem_image.mpr ⟨z1, hz1, hz2eq.symm⟩)
    -- Disjoint union M ⊔ (M + g) ⊆ range (3 * g + 1)? Wait: M ⊆ range (2*g + 1) and M + g has elements up to 3*g!
    -- Even better: split M into M_lo = M ∩ range g and M_hi = M \ range g!
    -- Actually M_lo + g ⊆ [g, 2*g) is disjoint from M_hi ∩ [g, 2*g), so |M ∩ range (2*g)| <= g, plus {2*g} <= 1 => |M| <= g + 1!
    let M0 := M.filter (fun t => t < g)
    let M1 := M.filter (fun t => g ≤ t ∧ t < 2 * g)
    let M2 := M.filter (fun t => t = 2 * g)
    have hM_part : M.card ≤ M0.card + M1.card + M2.card := by
      have hsub : M ⊆ (M0 ∪ M1) ∪ M2 := by
        intro t ht
        have hlt := Finset.mem_range.mp (hM_sub ht)
        by_cases h1 : t < g
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, h1⟩))
        · by_cases h2 : t < 2 * g
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, by omega, h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, by omega⟩)
      calc M.card ≤ ((M0 ∪ M1) ∪ M2).card := Finset.card_le_card hsub
        _ ≤ (M0 ∪ M1).card + M2.card := Finset.card_union_le _ _
        _ ≤ M0.card + M1.card + M2.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have h01 : M0.card + M1.card ≤ g := by
      have hdisj01 : Disjoint (M0.image (· + g)) M1 := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy1
        exact hM_nog t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp hy2).1
      have hsub01 : M0.image (· + g) ∪ M1 ⊆ Finset.Ico g (2 * g) := by
        intro y hy
        rcases Finset.mem_union.mp hy with h | h
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
          have := (Finset.mem_filter.mp ht).2; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · have := (Finset.mem_filter.mp h).2; exact Finset.mem_Ico.mpr this
      have hc := Finset.card_le_card hsub01
      rw [Finset.card_union_of_disjoint hdisj01, Finset.card_image_of_injective _ (add_left_injective g),
          Nat.card_Ico] at hc
      omega
    have hM2_le : M2.card ≤ 1 := by
      have hsub2 : M2 ⊆ {2 * g} := fun t ht => Finset.mem_singleton.mpr (Finset.mem_filter.mp ht).2
      exact le_trans (Finset.card_le_card hsub2) (by simp)
    omega
  -- Opposite-side cap: if u ∈ A and v ∈ B BOTH have degO > 0, then degO u <= d + 5 and degO v <= d + 5!
  have hopp_cap : ∀ u ∈ A, ∀ v ∈ B, 0 < degO u → degO v ≤ d + 5 := by
    intro u huA v hvB hupos
    have huS := Finset.mem_union_left B huA
    have hvS := Finset.mem_union_right A hvB
    obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by rw [hNZ_card]; exact hupos)
    have hforb : ∀ z ∈ NZ v, (z - z0).val = 0 ∨ (k - 1 ≤ (z - z0).val ∧ (z - z0).val ≤ L - k + 1) := by
      intro z hz
      by_contra hbad
      push Not at hbad
      have hne0 : (z - z0).val ≠ 0 := hbad.1
      have hlt_L := (z - z0).isLt
      by_cases hlo : (z - z0).val ≤ k - 2
      · let m := (z - z0).val
        have h2m : 2 * m < L := by dsimp only [L, m]; omega
        have hmeq : z = z0 + ⟨m, by omega⟩ := eq_add_of_sub_eq' (Fin.ext rfl)
        have hdbl_eq : dbl z0 = dbl z + ⟨L - 2 * m, by omega⟩ := by
          have h1 : dbl z = dbl z0 + ⟨2 * m, h2m⟩ := by
            have h := doubling_add_mk z0 m h2m
            rw [← hmeq] at h; exact h
          rw [h1, add_assoc]
          have hzero : (⟨2 * m, by omega⟩ : Fin L) + ⟨L - 2 * m, by omega⟩ = 0 := by
            apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]
            have : 2 * m + (L - 2 * m) = L := by omega
            rw [this, Nat.mod_self]
          rw [hzero, add_zero]
        have hpath := hpaths.2.2.2 ⟨v, hvS⟩ ⟨u, huS⟩ hvB huA
          (2 * (k - 1 - m) + 1) (by omega) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath hdbl_eq (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hz0).2)
      · have hhi : L - (k - 2) ≤ (z - z0).val := by have := hbad.2; omega
        have hrev : (z0 - z).val = L - (z - z0).val := by
          have h1 : (z - z0) + (z0 - z) = 0 := by abel
          have h2 := congrArg Fin.val h1
          rw [Fin.val_add] at h2; simp only [Fin.val_zero] at h2
          have := (z0 - z).isLt
          by_cases hlt : (z - z0).val + (z0 - z).val < L
          · rw [Nat.mod_eq_of_lt hlt] at h2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
        let m := (z0 - z).val
        have h2m : 2 * m < L := by dsimp only [L, m]; omega
        have hmeq : z0 = z + ⟨m, by omega⟩ := eq_add_of_sub_eq' (Fin.ext rfl)
        have hdbl_eq : dbl z = dbl z0 + ⟨L - 2 * m, by omega⟩ := by
          have h1 : dbl z0 = dbl z + ⟨2 * m, h2m⟩ := by
            have h := doubling_add_mk z m h2m
            rw [← hmeq] at h; exact h
          rw [h1, add_assoc]
          have hzero : (⟨2 * m, by omega⟩ : Fin L) + ⟨L - 2 * m, by omega⟩ = 0 := by
            apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]
            have : 2 * m + (L - 2 * m) = L := by omega
            rw [this, Nat.mod_self]
          rw [hzero, add_zero]
        have hpath := hpaths.2.2.1 ⟨u, huS⟩ ⟨v, hvS⟩ huA hvB
          (2 * (k - 1 - m) + 1) (by omega) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath hdbl_eq (Finset.mem_filter.mp hz0).2 (Finset.mem_filter.mp hz).2)
    have hsub : (NZ v).image (fun z => (z - z0).val) ⊆ insert 0 (Finset.Icc (k - 1) (L - k + 1)) := by
      intro t ht
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
      rcases hforb z hz with h0 | hI
      · exact Finset.mem_insert_self 0 _ |> fun h => h0.symm ▸ h
      · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr hI)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective] at hcard
    · rw [hNZ_card] at hcard
      have hcard2 := Finset.card_insert_le 0 (Finset.Icc (k - 1) (L - k + 1))
      rw [Nat.card_Icc] at hcard2
      omega
    · intro a b hab; exact sub_left_inj.mp (Fin.ext hab)
  have hopp_cap' : ∀ u ∈ A, ∀ v ∈ B, 0 < degO v → degO u ≤ d + 5 := by
    intro u huA v hvB hvpos
    have huS := Finset.mem_union_left B huA
    have hvS := Finset.mem_union_right A hvB
    obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by rw [hNZ_card]; exact hvpos)
    have hforb : ∀ z ∈ NZ u, (z - z0).val = 0 ∨ (k - 1 ≤ (z - z0).val ∧ (z - z0).val ≤ L - k + 1) := by
      intro z hz
      by_contra hbad
      push Not at hbad
      have hne0 : (z - z0).val ≠ 0 := hbad.1
      have hlt_L := (z - z0).isLt
      by_cases hlo : (z - z0).val ≤ k - 2
      · let m := (z - z0).val
        have h2m : 2 * m < L := by dsimp only [L, m]; omega
        have hmeq : z = z0 + ⟨m, by omega⟩ := eq_add_of_sub_eq' (Fin.ext rfl)
        have hdbl_eq : dbl z0 = dbl z + ⟨L - 2 * m, by omega⟩ := by
          have h1 : dbl z = dbl z0 + ⟨2 * m, h2m⟩ := by
            have h := doubling_add_mk z0 m h2m
            rw [← hmeq] at h; exact h
          rw [h1, add_assoc]
          have hzero : (⟨2 * m, by omega⟩ : Fin L) + ⟨L - 2 * m, by omega⟩ = 0 := by
            apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]
            have : 2 * m + (L - 2 * m) = L := by omega
            rw [this, Nat.mod_self]
          rw [hzero, add_zero]
        have hpath := hpaths.2.2.1 ⟨u, huS⟩ ⟨v, hvS⟩ huA hvB
          (2 * (k - 1 - m) + 1) (by omega) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath hdbl_eq (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hz0).2)
      · have hhi : L - (k - 2) ≤ (z - z0).val := by have := hbad.2; omega
        have hrev : (z0 - z).val = L - (z - z0).val := by
          have h1 : (z - z0) + (z0 - z) = 0 := by abel
          have h2 := congrArg Fin.val h1
          rw [Fin.val_add] at h2; simp only [Fin.val_zero] at h2
          have := (z0 - z).isLt
          by_cases hlt : (z - z0).val + (z0 - z).val < L
          · rw [Nat.mod_eq_of_lt hlt] at h2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
        let m := (z0 - z).val
        have h2m : 2 * m < L := by dsimp only [L, m]; omega
        have hmeq : z0 = z + ⟨m, by omega⟩ := eq_add_of_sub_eq' (Fin.ext rfl)
        have hdbl_eq : dbl z = dbl z0 + ⟨L - 2 * m, by omega⟩ := by
          have h1 : dbl z0 = dbl z + ⟨2 * m, h2m⟩ := by
            have h := doubling_add_mk z m h2m
            rw [← hmeq] at h; exact h
          rw [h1, add_assoc]
          have hzero : (⟨2 * m, by omega⟩ : Fin L) + ⟨L - 2 * m, by omega⟩ = 0 := by
            apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]
            have : 2 * m + (L - 2 * m) = L := by omega
            rw [this, Nat.mod_self]
          rw [hzero, add_zero]
        have hpath := hpaths.2.2.2 ⟨v, hvS⟩ ⟨u, huS⟩ hvB huA
          (2 * (k - 1 - m) + 1) (by omega) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath hdbl_eq (Finset.mem_filter.mp hz0).2 (Finset.mem_filter.mp hz).2)
    have hsub : (NZ u).image (fun z => (z - z0).val) ⊆ insert 0 (Finset.Icc (k - 1) (L - k + 1)) := by
      intro t ht
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
      rcases hforb z hz with h0 | hI
      · exact Finset.mem_insert_self 0 _ |> fun h => h0.symm ▸ h
      · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr hI)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective] at hcard
    · rw [hNZ_card] at hcard
      have hcard2 := Finset.card_insert_le 0 (Finset.Icc (k - 1) (L - k + 1))
      rw [Nat.card_Icc] at hcard2
      omega
    · intro a b hab; exact sub_left_inj.mp (Fin.ext hab)
  -- Now split on |A_pos| >= 2 and |B_pos| >= 2!
  let Apos := A.filter (fun u => 0 < degO u)
  let Bpos := B.filter (fun v => 0 < degO v)
  have hsumA : ∑ u ∈ A, degO u = ∑ u ∈ Apos, degO u := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun u _ => ?_); split_ifs <;> omega
  have hsumB : ∑ v ∈ B, degO v = ∑ v ∈ Bpos, degO v := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun v _ => ?_); split_ifs <;> omega
  change 2 * (∑ u ∈ A, degO u + ∑ v ∈ B, degO v) ≤ 2 * B.card * (d + 4) + L
  rw [hsumA, hsumB]
  have hA2_bd : 2 ≤ Apos.card → ∑ u ∈ Apos, degO u ≤ A.card * (d2 + 2) := by
    intro h2
    calc ∑ u ∈ Apos, degO u ≤ ∑ _u ∈ Apos, (d2 + 2) := Finset.sum_le_sum (fun u hu => by
            have huA := (Finset.mem_filter.mp hu).1
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega : 0 < (Apos.erase u).card)
            have hwne := (Finset.mem_erase.mp hw).1
            have hwP := Finset.mem_filter.mp (Finset.mem_erase.mp hw).2
            exact hsame_cap A Finset.subset_union_left hpaths.1 w hwP.1 u huA hwne hwP.2)
      _ = Apos.card * (d2 + 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ A.card * (d2 + 2) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hB2_bd : 2 ≤ Bpos.card → ∑ v ∈ Bpos, degO v ≤ B.card * (d2 + 2) := by
    intro h2
    calc ∑ v ∈ Bpos, degO v ≤ ∑ _v ∈ Bpos, (d2 + 2) := Finset.sum_le_sum (fun v hv => by
            have hvB := (Finset.mem_filter.mp hv).1
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv]; omega : 0 < (Bpos.erase v).card)
            have hwne := (Finset.mem_erase.mp hw).1
            have hwP := Finset.mem_filter.mp (Finset.mem_erase.mp hw).2
            exact hsame_cap B Finset.subset_union_right hpaths.2.1 w hwP.1 v hvB hwne hwP.2)
      _ = Bpos.card * (d2 + 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ B.card * (d2 + 2) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hA1_bd : Apos.card ≤ 1 → 2 * ∑ u ∈ Apos, degO u ≤ L := by
    intro h1
    by_cases h0 : Apos.card = 0
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; omega
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : Apos.card = 1)
      have huA : u ∈ A := (Finset.mem_filter.mp (hu ▸ Finset.mem_singleton_self u)).1
      rw [hu, Finset.sum_singleton]
      exact hdeg_half u (Finset.mem_union_left B huA)
  have hB1_bd : Bpos.card ≤ 1 → 2 * ∑ v ∈ Bpos, degO v ≤ L := by
    intro h1
    by_cases h0 : Bpos.card = 0
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; omega
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : Bpos.card = 1)
      have hvB : v ∈ B := (Finset.mem_filter.mp (hv ▸ Finset.mem_singleton_self v)).1
      rw [hv, Finset.sum_singleton]
      exact hdeg_half v (Finset.mem_union_right A hvB)
  by_cases hA2 : 2 ≤ Apos.card <;> by_cases hB2 : 2 ≤ Bpos.card
  · have h1 := hA2_bd hA2; have h2 := hB2_bd hB2
    have hABmul : A.card * (d2 + 2) ≤ B.card * (d2 + 2) := Nat.mul_le_mul_right _ hAB
    have hmul4 : 2 * (B.card * (d2 + 2) + B.card * (d2 + 2)) = 2 * B.card * (d + 4) := by
      have : 4 * (d2 + 2) = 2 * (d + 4) := by omega
      nlinarith
    omega
  · have h1 := hA2_bd hA2; have h2 := hB1_bd (by omega)
    have hABmul : A.card * (d2 + 2) ≤ B.card * (d2 + 2) := Nat.mul_le_mul_right _ hAB
    have hmul : 2 * (B.card * (d2 + 2)) ≤ 2 * B.card * (d + 4) := by nlinarith
    omega
  · have h1 := hA1_bd (by omega); have h2 := hB2_bd hB2
    have hmul : 2 * (B.card * (d2 + 2)) ≤ 2 * B.card * (d + 4) := by nlinarith
    omega
  · -- Both Apos.card <= 1 and Bpos.card <= 1!
    by_cases hA0 : Apos.card = 0
    · rw [Finset.card_eq_zero.mp hA0, Finset.sum_empty, zero_add]
      have := hB1_bd (by omega); omega
    · by_cases hB0 : Bpos.card = 0
      · rw [Finset.card_eq_zero.mp hB0, Finset.sum_empty, add_zero]
        have := hA1_bd (by omega); omega
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : Apos.card = 1)
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : Bpos.card = 1)
        have huP := Finset.mem_filter.mp (hu ▸ Finset.mem_singleton_self u)
        have hvP := Finset.mem_filter.mp (hv ▸ Finset.mem_singleton_self v)
        have hdu := hopp_cap' u huP.1 v hvP.1 hvP.2
        have hdv := hopp_cap u huP.1 v hvP.1 huP.2
        rw [hu, hv, Finset.sum_singleton, Finset.sum_singleton]
        nlinarith

/-- **Sliding-Window Interval-Avoidance Bound on `Fin L`:**
If `W ⊆ Fin L` avoids all forward shifts `r ∈ [p, q]` (`1 ≤ p ≤ q`, `q + 1 ≤ L`),
then `(q + 1) * W.card ≤ p * L`. -/
private lemma card_avoid_interval_le {L p q : ℕ} [NeZero L]
    (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q + 1 ≤ L)
    (W : Finset (Fin L))
    (hforb : ∀ x ∈ W, ∀ y ∈ W, ∀ r : ℕ, p ≤ r → ∀ hr : r ≤ q, y ≠ x + ⟨r, by omega⟩) :
    (q + 1) * W.card ≤ p * L := by
  let P := ((Finset.univ : Finset (Fin L)) ×ˢ W).filter (fun sw => (sw.2 - sw.1).val < q + 1)
  have hL : P.card = (q + 1) * W.card := by
    have hsum : P.card = ∑ w ∈ W, ((Finset.univ : Finset (Fin L)).filter (fun s => (w - s).val < q + 1)).card := by
      simp only [P, Finset.card_filter, Finset.sum_product_right]
    rw [hsum]
    have hconst : ∀ w ∈ W, ((Finset.univ : Finset (Fin L)).filter (fun s => (w - s).val < q + 1)).card = q + 1 := by
      intro w _
      conv_rhs => rw [← Finset.card_range (q + 1)]
      symm
      refine Finset.card_bij (fun t ht => w - ⟨t, by have := Finset.mem_range.mp ht; omega⟩) ?_ ?_ ?_
      · intro t ht
        have ht' : t < q + 1 := Finset.mem_range.mp ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hsub : w - (w - ⟨t, by omega⟩) = ⟨t, by omega⟩ := by abel
        rw [hsub]; exact ht'
      · intro a ha b hb hab
        have h1 : (⟨a, by have := Finset.mem_range.mp ha; omega⟩ : Fin L) =
            ⟨b, by have := Finset.mem_range.mp hb; omega⟩ := sub_right_inj.mp hab
        exact congrArg Fin.val h1
      · intro s hs
        have hlt := (Finset.mem_filter.mp hs).2
        refine ⟨(w - s).val, Finset.mem_range.mpr hlt, ?_⟩
        have hws : (⟨(w - s).val, by omega⟩ : Fin L) = w - s := Fin.ext rfl
        rw [hws]; abel
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hU : P.card ≤ p * L := by
    have hsum : P.card = ∑ s : Fin L, (W.filter (fun w => (w - s).val < q + 1)).card := by
      simp only [P, Finset.card_filter, Finset.sum_product]
    rw [hsum]
    calc ∑ s : Fin L, (W.filter (fun w => (w - s).val < q + 1)).card
        ≤ ∑ _s : Fin L, p := by
          apply Finset.sum_le_sum
          intro s _
          let T := W.filter (fun w => (w - s).val < q + 1)
          change T.card ≤ p
          by_cases hne : T.Nonempty
          · obtain ⟨w0, hw0T, hw0_min⟩ := Finset.exists_min_image T (fun w => (w - s).val) hne
            have hw0W : w0 ∈ W := (Finset.mem_filter.mp hw0T).1
            have hw0_lt : (w0 - s).val < q + 1 := (Finset.mem_filter.mp hw0T).2
            have hinj : Set.InjOn (fun w : Fin L => (w - s).val - (w0 - s).val) (T : Set (Fin L)) := by
              intro a ha b hb hab
              have ha_ge : (w0 - s).val ≤ (a - s).val := hw0_min a ha
              have hb_ge : (w0 - s).val ≤ (b - s).val := hw0_min b hb
              have hv : (a - s).val = (b - s).val := by dsimp only at hab; omega
              exact sub_left_inj.mp (Fin.ext hv)
            have hmaps : Set.MapsTo (fun w : Fin L => (w - s).val - (w0 - s).val) (T : Set (Fin L))
                (Finset.range p : Set ℕ) := by
              intro w hw
              have hwW : w ∈ W := (Finset.mem_filter.mp hw).1
              have hw_lt : (w - s).val < q + 1 := (Finset.mem_filter.mp hw).2
              have hw_ge : (w0 - s).val ≤ (w - s).val := hw0_min w hw
              simp only [Finset.mem_coe, Finset.mem_range]
              by_contra hge
              let r := (w - s).val - (w0 - s).val
              have hr_lo : p ≤ r := by omega
              have hr_hi : r ≤ q := by omega
              have hweq : w = w0 + ⟨r, by omega⟩ := by
                have hws : w - s = (w0 - s) + ⟨r, by omega⟩ := by
                  apply Fin.ext
                  rw [Fin.val_add]
                  dsimp only [r]
                  rw [Nat.mod_eq_of_lt (by omega)]
                  omega
                calc w = (w - s) + s := (sub_add_cancel w s).symm
                  _ = ((w0 - s) + ⟨r, by omega⟩) + s := by rw [hws]
                  _ = ((w0 - s) + s) + ⟨r, by omega⟩ := by abel
                  _ = w0 + ⟨r, by omega⟩ := by rw [sub_add_cancel]
              exact hforb w0 hw0W w hwW r hr_lo hr_hi hweq
            have hle := Finset.card_le_card_of_injOn _ hmaps hinj
            rw [Finset.card_range] at hle; exact hle
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      _ = p * L := by simp [mul_comm]
  omega

-- =============================================================================
-- Sharp Tiny-Order AsymDFLY Cross-Edge Bounds (`11 <= n <= 53`)
-- =============================================================================

/-- Exact integer `R_cluster_eff(L, p, q)` effective heavy-vertex cap. -/
def RClusterEff (L p q : ℕ) : ℕ :=
  if q < p then L
  else if L / 2 ≤ q ∧ 3 * (p - 1) < L then min (p - 1) L
  else if q < 2 * p - 1 then min L ((p * L) / (q + 1))
  else
    let pm := p - 1
    let t0 := L / (pm + q)
    let r := L % (pm + q)
    max (min pm L) (t0 * pm + (r - q))

private lemma fin_mk_mod_eq {L : ℕ} [NeZero L] (a : ℕ) (ha : a < L) :
    (⟨a % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = ⟨a, ha⟩ :=
  Fin.ext (Nat.mod_eq_of_lt ha)

/-- Excess heavy-degree bound: `∑_{z ∈ Heavy} (deg z - 1) ≤ RClusterEff L p q * (M - 1)`. -/
private lemma excess_le_RClusterEff {L p q M : ℕ} [NeZero L]
    (hp : 2 ≤ p) (hpL : p ≤ L) (hqL : q ≤ (L - 1) / 2) (hM1 : 1 ≤ M)
    (deg : Fin L → ℕ) (hM : ∀ z, deg z ≤ M)
    (hforb : ∀ z1, 2 ≤ deg z1 → ∀ z2, 2 ≤ deg z2 → ∀ r, p ≤ r → r ≤ q →
      z2 ≠ z1 + ⟨r % L, Nat.mod_lt _ (NeZero.pos L)⟩)
    (hdisj_end : ∀ z, deg z + deg (z + ⟨p - 1, by omega⟩) ≤ M) :
    ∑ z ∈ (Finset.univ : Finset (Fin L)).filter (fun z => 2 ≤ deg z), (deg z - 1) ≤
      RClusterEff L p q * (M - 1) := by
  let Heavy : Finset (Fin L) := Finset.univ.filter (fun z => 2 ≤ deg z)
  change ∑ z ∈ Heavy, (deg z - 1) ≤ RClusterEff L p q * (M - 1)
  have htriv : ∑ z ∈ Heavy, (deg z - 1) ≤ Heavy.card * (M - 1) := by
    calc ∑ z ∈ Heavy, (deg z - 1) ≤ ∑ _z ∈ Heavy, (M - 1) :=
          Finset.sum_le_sum (fun z _ => Nat.sub_le_sub_right (hM z) 1)
      _ = Heavy.card * (M - 1) := by simp
  have hHleL : Heavy.card ≤ L := by have := Finset.card_le_univ Heavy; simpa using this
  dsimp only [RClusterEff]
  split_ifs with hqp hqhalf hq2p
  · exact le_trans htriv (Nat.mul_le_mul_right _ hHleL)
  · have hmin_eq : min (p - 1) L = p - 1 := min_eq_left (by omega)
    rw [hmin_eq]
    by_cases hHemp : Heavy = ∅
    · rw [hHemp]; simp
    · have hHne : Heavy.Nonempty := Finset.nonempty_iff_ne_empty.mpr hHemp
      have hdist_small : ∀ z1 ∈ Heavy, ∀ z2 ∈ Heavy, (z2 - z1).val < p ∨ L - p < (z2 - z1).val := by
        intro z1 hz1 z2 hz2
        by_contra hmid; push Not at hmid
        have hlt := (z2 - z1).isLt
        by_cases hle : (z2 - z1).val ≤ L / 2
        · have heq : z2 = z1 + ⟨(z2 - z1).val % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
            rw [fin_mk_mod_eq _ hlt]; exact (add_sub_cancel z1 z2).symm
          exact hforb z1 (Finset.mem_filter.mp hz1).2 z2 (Finset.mem_filter.mp hz2).2
            (z2 - z1).val hmid.1 (by omega) heq
        · have hrev : (z1 - z2).val = L - (z2 - z1).val := by
            have h1 : (z2 - z1) + (z1 - z2) = 0 := by abel
            have h2 := congrArg Fin.val h1; rw [Fin.val_add] at h2; simp only [Fin.val_zero] at h2
            have := (z1 - z2).isLt
            by_cases hlt' : (z2 - z1).val + (z1 - z2).val < L
            · rw [Nat.mod_eq_of_lt hlt'] at h2; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
          have heq : z1 = z2 + ⟨(z1 - z2).val % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
            rw [fin_mk_mod_eq _ (z1 - z2).isLt]; exact (add_sub_cancel z2 z1).symm
          exact hforb z2 (Finset.mem_filter.mp hz2).2 z1 (Finset.mem_filter.mp hz1).2
            (z1 - z2).val (by omega) (by omega) heq
      obtain ⟨z0, hz0⟩ := hHne
      let Pred := (Finset.range p).filter (fun j => z0 - ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∈ Heavy)
      have h0P : 0 ∈ Pred := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
        have : z0 - (⟨0 % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = z0 := by apply Fin.ext; simp
        rwa [this]⟩
      let j0 := Pred.max' ⟨0, h0P⟩
      have hj0_mem : j0 ∈ Pred := Finset.max'_mem Pred ⟨0, h0P⟩
      have hj0_lt : j0 < p := Finset.mem_range.mp (Finset.mem_filter.mp hj0_mem).1
      let s := z0 - ⟨j0 % L, Nat.mod_lt _ (NeZero.pos L)⟩
      have hsH : s ∈ Heavy := (Finset.mem_filter.mp hj0_mem).2
      have hsub : Heavy ⊆ (Finset.range p).image (fun j => s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
        intro z hz
        rcases hdist_small s hsH z hz with hlo | hhi
        · refine Finset.mem_image.mpr ⟨(z - s).val, Finset.mem_range.mpr hlo, ?_⟩
          rw [fin_mk_mod_eq _ (z - s).isLt]; exact add_sub_cancel s z
        · exfalso
          have hrev : (s - z).val = L - (z - s).val := by
            have h1 : (z - s) + (s - z) = 0 := by abel
            have h2 := congrArg Fin.val h1; rw [Fin.val_add] at h2; simp only [Fin.val_zero] at h2
            have := (z - s).isLt; have := (s - z).isLt
            by_cases hlt' : (z - s).val + (s - z).val < L
            · rw [Nat.mod_eq_of_lt hlt'] at h2; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
          let i := (s - z).val
          have hi_pos : 1 ≤ i := by have := (z - s).isLt; omega
          have hi_lt : i < p := by omega
          have hji_ltL : j0 + i < L := by omega
          have hz_eq : z = z0 - ⟨(j0 + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
            have hsz : s - ⟨i, by omega⟩ = z := by
              have : s - z = ⟨i, by omega⟩ := Fin.ext rfl
              exact sub_eq_of_eq_add' (eq_add_of_sub_eq this)
            rw [← hsz]; dsimp only [s]
            rw [fin_mk_mod_eq j0 (by omega), fin_mk_mod_eq (j0 + i) hji_ltL, sub_sub]
            congr 1; apply Fin.ext; rw [Fin.val_add]; dsimp only; exact Nat.mod_eq_of_lt hji_ltL
          by_cases hji : j0 + i < p
          · have hle := Finset.le_max' Pred (j0 + i) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hji, hz_eq ▸ hz⟩)
            omega
          · have hz0z : (z0 - z).val = j0 + i := by
              have : z0 - z = ⟨(j0 + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by rw [hz_eq]; abel
              rw [this]; exact Nat.mod_eq_of_lt hji_ltL
            rcases hdist_small z hz z0 hz0 with h1 | h2 <;> omega
      by_cases hle : Heavy.card ≤ p - 1
      · exact le_trans htriv (Nat.mul_le_mul_right _ hle)
      · have hcard_img : ((Finset.range p).image (fun j => s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩)).card ≤ p :=
          le_trans Finset.card_image_le (by simp)
        have hHp : Heavy.card = p := by have := Finset.card_le_card hsub; omega
        have heq_set : Heavy = (Finset.range p).image (fun j => s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩) :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        let z1 : Fin L := s + ⟨p - 1, by omega⟩
        have hz1H : z1 ∈ Heavy := by
          rw [heq_set]; refine Finset.mem_image.mpr ⟨p - 1, Finset.mem_range.mpr (by omega), ?_⟩
          rw [fin_mk_mod_eq (p - 1) (by omega)]
        have hs_ne_z1 : s ≠ z1 := fun h => by
          have h0 : (⟨p - 1, by omega⟩ : Fin L) = 0 := (add_left_cancel (by simpa [z1] using h : s + 0 = s + ⟨p - 1, by omega⟩)).symm
          have := congrArg Fin.val h0; simp at this; omega
        let Pair : Finset (Fin L) := {s, z1}
        have hPsub : Pair ⊆ Heavy := fun z hz => by
          simp only [Pair, Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
        have hsumP : ∑ z ∈ Pair, (deg z - 1) ≤ M - 1 := by
          rw [Finset.sum_pair hs_ne_z1]
          have := hdisj_end s; have := (Finset.mem_filter.mp hsH).2; have := (Finset.mem_filter.mp hz1H).2
          dsimp only [z1] at *; omega
        have hrest_c : (Heavy \ Pair).card = p - 2 := by
          have := Finset.card_sdiff_add_card_eq_card hPsub; rw [Finset.card_pair hs_ne_z1] at this; omega
        have hsumR : ∑ z ∈ Heavy \ Pair, (deg z - 1) ≤ (p - 2) * (M - 1) := by
          calc ∑ z ∈ Heavy \ Pair, (deg z - 1) ≤ ∑ _z ∈ Heavy \ Pair, (M - 1) :=
                Finset.sum_le_sum (fun z _ => Nat.sub_le_sub_right (hM z) 1)
            _ = (p - 2) * (M - 1) := by simp [hrest_c]
        have hsp := (Finset.sum_sdiff hPsub (f := fun z => deg z - 1)).symm
        have hadd : (p - 2) * (M - 1) + (M - 1) = (p - 1) * (M - 1) := by
          have : p - 2 + 1 = p - 1 := by omega
          calc (p - 2) * (M - 1) + (M - 1) = (p - 2 + 1) * (M - 1) := by ring
            _ = (p - 1) * (M - 1) := by rw [this]
        omega
  · have hca := card_avoid_interval_le (L := L) (p := p) (q := q) (by omega) (by omega) (by omega) Heavy
      (fun x hx y hy r hr1 hr2 => by
        have h := hforb x (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2 r hr1 hr2
        rwa [fin_mk_mod_eq r (by omega)] at h)
    have hHle : Heavy.card ≤ (p * L) / (q + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    exact le_trans htriv (Nat.mul_le_mul_right _ (le_min hHleL hHle))
  · have hq_ge : 2 * p - 1 ≤ q := by omega
    have hL_ge : p + q ≤ L := by omega
    let S : Finset (Fin L) := Heavy.filter (fun s => ∀ j : ℕ, 1 ≤ j → j < p → s - ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∉ Heavy)
    let Js : Fin L → Finset ℕ := fun s => (Finset.range p).filter (fun j => s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∈ Heavy)
    have h0_in : ∀ s ∈ S, 0 ∈ Js s := fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      have hz : s + (⟨0 % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = s := by apply Fin.ext; simp
      rw [hz]; exact (Finset.mem_filter.mp hs).1⟩
    let last : Fin L → ℕ := fun s => if h : (Js s).Nonempty then (Js s).max' h else 0
    have hlast_mem : ∀ s ∈ S, last s ∈ Js s := fun s hs => by
      dsimp only [last]; rw [dif_pos ⟨0, h0_in s hs⟩]; exact Finset.max'_mem _ _
    have hlast_le : ∀ s ∈ S, ∀ j ∈ Js s, j ≤ last s := fun s hs j hj => by
      dsimp only [last]; rw [dif_pos ⟨0, h0_in s hs⟩]; exact Finset.le_max' _ j hj
    have hlast_lt : ∀ s ∈ S, last s < p := fun s hs => Finset.mem_range.mp (Finset.mem_filter.mp (hlast_mem s hs)).1
    let C : Fin L → Finset (Fin L) := fun s => (Js s).image (fun j => s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩)
    let R : Fin L → Finset (Fin L) := fun s => (Finset.range (last s + q + 1)).image (fun j => s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩)
    have hmk_add : ∀ (x : Fin L) (a b : ℕ) (ha : a < L) (hb : b < L) (hab : a + b < L),
        (x + ⟨a, ha⟩) + ⟨b, hb⟩ = x + ⟨a + b, hab⟩ := fun x a b ha hb hab => by
      apply Fin.ext; simp only [Fin.val_add]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hcover : Heavy ⊆ S.biUnion C := by
      intro z hz
      let Pred := (Finset.range p).filter (fun j => z - ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∈ Heavy)
      have h0P : 0 ∈ Pred := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
        have : z - (⟨0 % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = z := by apply Fin.ext; simp
        rwa [this]⟩
      let j0 := Pred.max' ⟨0, h0P⟩
      have hj0_mem : j0 ∈ Pred := Finset.max'_mem Pred ⟨0, h0P⟩
      have hj0_lt : j0 < p := Finset.mem_range.mp (Finset.mem_filter.mp hj0_mem).1
      let s := z - ⟨j0 % L, Nat.mod_lt _ (NeZero.pos L)⟩
      have hsH : s ∈ Heavy := (Finset.mem_filter.mp hj0_mem).2
      have hsS : s ∈ S := by
        refine Finset.mem_filter.mpr ⟨hsH, fun i hi1 hip hmem => ?_⟩
        have hsi : s - ⟨i % L, Nat.mod_lt _ (NeZero.pos L)⟩ = z - ⟨(j0 + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
          dsimp only [s]
          rw [fin_mk_mod_eq j0 (by omega), fin_mk_mod_eq i (by omega), fin_mk_mod_eq (j0 + i) (by omega), sub_sub]
          congr 1; apply Fin.ext; rw [Fin.val_add]; dsimp only; exact Nat.mod_eq_of_lt (by omega : j0 + i < L)
        rw [hsi] at hmem
        by_cases hlt : j0 + i < p
        · have hle := Finset.le_max' Pred (j0 + i) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hmem⟩); omega
        · exact hforb _ (Finset.mem_filter.mp hmem).2 z (Finset.mem_filter.mp hz).2
            (j0 + i) (by omega) (by omega) (sub_add_cancel z _).symm
      refine Finset.mem_biUnion.mpr ⟨s, hsS, Finset.mem_image.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj0_lt, ?_⟩, sub_add_cancel z _⟩⟩
      rwa [sub_add_cancel]
    have hno_start_in_R : ∀ s ∈ S, ∀ j : ℕ, 1 ≤ j → j ≤ last s + q →
        s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∉ S := by
      intro s hs j hj1 hjhi hmemS
      have hlt := hlast_lt s hs
      have hsH : s ∈ Heavy := (Finset.mem_filter.mp hs).1
      have hmemH : s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∈ Heavy := (Finset.mem_filter.mp hmemS).1
      by_cases hjp : j < p
      · have hprev := (Finset.mem_filter.mp hmemS).2 j hj1 hjp; rw [add_sub_cancel_right] at hprev; exact hprev hsH
      · by_cases hjq : j ≤ q
        · exact hforb s (Finset.mem_filter.mp hsH).2 _ (Finset.mem_filter.mp hmemH).2 j (by omega) hjq rfl
        · let r := j - last s
          have hlastH : s + ⟨last s % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∈ Heavy := (Finset.mem_filter.mp (hlast_mem s hs)).2
          have heq : s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ =
              (s + ⟨last s % L, Nat.mod_lt _ (NeZero.pos L)⟩) + ⟨r % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
            rw [fin_mk_mod_eq j (by omega), fin_mk_mod_eq (last s) (by omega), fin_mk_mod_eq r (by omega),
                hmk_add s (last s) r (by omega) (by omega) (by omega)]
            congr 1; apply Fin.ext; dsimp only [r]; omega
          exact hforb _ (Finset.mem_filter.mp hlastH).2 _ (Finset.mem_filter.mp hmemH).2 r (by omega) (by omega) heq
    have hRdisj : (S : Set (Fin L)).PairwiseDisjoint R := by
      intro s1 hs1 s2 hs2 hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [R, Finset.mem_image, Finset.mem_range] at hx1 hx2
      obtain ⟨j1, hj1, rfl⟩ := hx1; obtain ⟨j2, hj2, heq⟩ := hx2
      have hlt1 := hlast_lt s1 hs1; have hlt2 := hlast_lt s2 hs2
      rw [fin_mk_mod_eq j1 (by omega), fin_mk_mod_eq j2 (by omega)] at heq
      rcases lt_trichotomy j1 j2 with hlt | rfl | hgt
      · have hs1_eq : s1 = s2 + ⟨(j2 - j1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
          rw [fin_mk_mod_eq (j2 - j1) (by omega)]
          have h1 : s2 + ⟨j2, by omega⟩ = (s2 + ⟨j2 - j1, by omega⟩) + ⟨j1, by omega⟩ := by
            rw [hmk_add s2 (j2 - j1) j1 (by omega) (by omega) (by omega)]; congr 1; apply Fin.ext; dsimp only; omega
          exact add_right_cancel (heq.symm.trans h1)
        exact hno_start_in_R s2 hs2 (j2 - j1) (by omega) (by omega) (hs1_eq ▸ hs1)
      · exact hne (add_right_cancel heq).symm
      · have hs2_eq : s2 = s1 + ⟨(j1 - j2) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
          rw [fin_mk_mod_eq (j1 - j2) (by omega)]
          have h1 : s1 + ⟨j1, by omega⟩ = (s1 + ⟨j1 - j2, by omega⟩) + ⟨j2, by omega⟩ := by
            rw [hmk_add s1 (j1 - j2) j2 (by omega) (by omega) (by omega)]; congr 1; apply Fin.ext; dsimp only; omega
          exact add_right_cancel (heq.trans h1)
        exact hno_start_in_R s1 hs1 (j1 - j2) (by omega) (by omega) (hs2_eq ▸ hs2)
    have hRcard : ∀ s ∈ S, (R s).card = last s + q + 1 := fun s hs => by
      have hlt := hlast_lt s hs
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      have h2 := congrArg Fin.val (add_left_cancel hab); dsimp only at h2
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    have hCcard : ∀ s ∈ S, (C s).card = (Js s).card := fun s hs => by
      rw [Finset.card_image_of_injOn]
      intro a ha b hb hab
      have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have h1 := congrArg Fin.val (add_left_cancel hab); dsimp only at h1
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    let eff : Fin L → ℕ := fun s => min (C s).card (p - 1)
    have heff_sum : ∀ s ∈ S, ∑ z ∈ C s, (deg z - 1) ≤ eff s * (M - 1) := by
      intro s hs
      have hlt := hlast_lt s hs; have hCc := hCcard s hs
      have hC_le_p : (C s).card ≤ p := by rw [hCc]; exact le_trans (Finset.card_filter_le _ _) (by simp)
      by_cases hfull : (C s).card ≤ p - 1
      · rw [show eff s = (C s).card from min_eq_left hfull]
        calc ∑ z ∈ C s, (deg z - 1) ≤ ∑ _z ∈ C s, (M - 1) := Finset.sum_le_sum (fun z _ => Nat.sub_le_sub_right (hM z) 1)
          _ = (C s).card * (M - 1) := by simp
      · rw [show eff s = p - 1 from min_eq_right (by omega)]
        have hCp : (C s).card = p := by omega
        have hJp : Js s = Finset.range p := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp; omega)
        have hlast_eq : last s = p - 1 := by
          have := hlast_le s hs (p - 1) (by rw [hJp]; exact Finset.mem_range.mpr (by omega)); omega
        let z0 : Fin L := s; let z1 : Fin L := s + ⟨p - 1, by omega⟩
        have hz0_in : z0 ∈ C s := Finset.mem_image.mpr ⟨0, by rw [hJp]; exact Finset.mem_range.mpr (by omega), by apply Fin.ext; simp [z0]⟩
        have hz1_in : z1 ∈ C s := Finset.mem_image.mpr ⟨p - 1, by rw [hJp]; exact Finset.mem_range.mpr (by omega), by rw [fin_mk_mod_eq (p - 1) (by omega)]⟩
        have hz_ne : z0 ≠ z1 := fun h => by
          have h0 : (⟨p - 1, by omega⟩ : Fin L) = 0 := (add_left_cancel (by simpa [z0, z1] using h : z0 + 0 = z0 + ⟨p - 1, by omega⟩)).symm
          have := congrArg Fin.val h0; simp at this; omega
        let Pair : Finset (Fin L) := {z0, z1}
        have hPsub : Pair ⊆ C s := fun z hz => by simp only [Pair, Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
        have hsumP : ∑ z ∈ Pair, (deg z - 1) ≤ M - 1 := by
          rw [Finset.sum_pair hz_ne]
          have hd := hdisj_end s
          have hdeg0 : 2 ≤ deg z0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
          have hz1H : z1 ∈ Heavy := by
            have hmem := (Finset.mem_filter.mp (hlast_mem s hs)).2
            rw [hlast_eq, fin_mk_mod_eq (p - 1) (by omega)] at hmem; exact hmem
          have hdeg1 : 2 ≤ deg z1 := (Finset.mem_filter.mp hz1H).2
          dsimp only [z0, z1] at hdeg0 hdeg1 ⊢; omega
        have hRc : (C s \ Pair).card = p - 2 := by
          have := Finset.card_sdiff_add_card_eq_card hPsub; rw [Finset.card_pair hz_ne] at this; omega
        have hsumR : ∑ z ∈ C s \ Pair, (deg z - 1) ≤ (p - 2) * (M - 1) := by
          calc ∑ z ∈ C s \ Pair, (deg z - 1) ≤ ∑ _z ∈ C s \ Pair, (M - 1) := Finset.sum_le_sum (fun z _ => Nat.sub_le_sub_right (hM z) 1)
            _ = (p - 2) * (M - 1) := by simp [hRc]
        have hsp := (Finset.sum_sdiff hPsub (f := fun z => deg z - 1)).symm
        have hadd : (p - 2) * (M - 1) + (M - 1) = (p - 1) * (M - 1) := by
          have : p - 2 + 1 = p - 1 := by omega
          calc (p - 2) * (M - 1) + (M - 1) = (p - 2 + 1) * (M - 1) := by ring
            _ = (p - 1) * (M - 1) := by rw [this]
        omega
    have heff_R : ∀ s ∈ S, eff s + q ≤ (R s).card := fun s hs => by
      have hRc := hRcard s hs; have hCc := hCcard s hs
      have hJ_le : (Js s).card ≤ last s + 1 := by
        simpa using Finset.card_le_card (show Js s ⊆ Finset.range (last s + 1) from fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (hlast_le s hs j hj)))
      dsimp only [eff]; omega
    have hE_le1 : ∑ s ∈ S, eff s ≤ S.card * (p - 1) := by
      calc ∑ s ∈ S, eff s ≤ ∑ _s ∈ S, (p - 1) := Finset.sum_le_sum (fun s _ => min_le_right _ _)
        _ = S.card * (p - 1) := by simp
    have hE_le2 : (∑ s ∈ S, eff s) + S.card * q ≤ L := by
      calc (∑ s ∈ S, eff s) + S.card * q = ∑ s ∈ S, (eff s + q) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ s ∈ S, (R s).card := Finset.sum_le_sum heff_R
        _ = (S.biUnion R).card := (Finset.card_biUnion hRdisj).symm
        _ ≤ L := by have := Finset.card_le_univ (S.biUnion R); simpa using this
    let pm := p - 1
    let t0 := L / (pm + q)
    let r := L % (pm + q)
    have hdiv_eq : t0 * (pm + q) + r = L := by
      have h := Nat.div_add_mod L (pm + q); dsimp only [t0, r]; linarith
    have hr_lt : r < pm + q := Nat.mod_lt L (by dsimp only [pm]; omega)
    have hE_bound : ∑ s ∈ S, eff s ≤ max (min pm L) (t0 * pm + (r - q)) := by
      by_cases hkt : S.card ≤ t0
      · have h1 : S.card * pm ≤ t0 * pm := Nat.mul_le_mul_right pm hkt
        have hE1' : ∑ s ∈ S, eff s ≤ S.card * pm := hE_le1
        exact le_trans (le_trans hE1' h1) (le_trans (Nat.le_add_right _ _) (le_max_right _ _))
      · have hk1 : t0 + 1 ≤ S.card := by omega
        have hqmul : (t0 + 1) * q ≤ S.card * q := Nat.mul_le_mul_right q hk1
        have h2 : ∑ s ∈ S, eff s ≤ t0 * pm + (r - q) := by
          have hsub : (∑ s ∈ S, eff s) + (t0 + 1) * q ≤ t0 * (pm + q) + r := by linarith
          by_cases hrq : q ≤ r
          · have : t0 * (pm + q) + r = t0 * pm + (t0 + 1) * q + (r - q) := by
              have : r = q + (r - q) := by omega
              nlinarith
            omega
          · have hzero : r - q = 0 := by omega
            rw [hzero, add_zero]
            have : t0 * (pm + q) + r < t0 * pm + (t0 + 1) * q := by nlinarith
            omega
        exact le_trans h2 (le_max_right _ _)
    have hbiu : ∀ (U : Finset (Fin L)), ∑ z ∈ U.biUnion C, (deg z - 1) ≤ ∑ s ∈ U, ∑ z ∈ C s, (deg z - 1) := by
      intro U; induction U using Finset.induction_on with
      | empty => simp
      | insert a U ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have := Finset.sum_union_inter (s₁ := C a) (s₂ := U.biUnion C) (f := fun z => deg z - 1); omega
    calc ∑ z ∈ Heavy, (deg z - 1)
        ≤ ∑ z ∈ S.biUnion C, (deg z - 1) := Finset.sum_le_sum_of_subset hcover
      _ ≤ ∑ s ∈ S, ∑ z ∈ C s, (deg z - 1) := hbiu S
      _ ≤ ∑ s ∈ S, eff s * (M - 1) := Finset.sum_le_sum heff_sum
      _ = (∑ s ∈ S, eff s) * (M - 1) := (Finset.sum_mul _ _ _).symm
      _ ≤ max (min pm L) (t0 * pm + (r - q)) * (M - 1) := Nat.mul_le_mul_right _ hE_bound

/-- Full `asym_dfly_induce_paths` including `B`-side paths up to `min (2 * A.card) (2 * B.card - 2)`. -/
private lemma asym_dfly_induce_paths_full {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (A B : Finset V) (hdisj : Disjoint A B)
    (hA3 : 3 ≤ A.card) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) :
    let S := A ∪ B
    (∀ u v : ↑S, u.val ∈ A → v.val ∈ A → u ≠ v →
      ∀ l, 2 ≤ l → l ≤ 2 * A.card - 2 → l % 2 = 0 → GraphLib.HasPath (G.induce (S : Set V)) u v l) ∧
    (∀ u v : ↑S, u.val ∈ B → v.val ∈ B → u ≠ v →
      ∀ l, 2 ≤ l → l ≤ min (2 * A.card) (2 * B.card - 2) → l % 2 = 0 → GraphLib.HasPath (G.induce (S : Set V)) u v l) ∧
    (∀ u v : ↑S, u.val ∈ A → v.val ∈ B →
      ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) ∧
    (∀ u v : ↑S, u.val ∈ B → v.val ∈ A →
      ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) := by
  intro S
  let H : SimpleGraph (↑S) :=
    { Adj := fun x y => G.Adj x.val y.val ∧ ((x.val ∈ A ∧ y.val ∈ B) ∨ (x.val ∈ B ∧ y.val ∈ A))
      symm := ⟨fun _ _ ⟨hadj, hside⟩ => ⟨hadj.symm, hside.symm.imp (fun ⟨h1, h2⟩ => ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => ⟨h2, h1⟩)⟩⟩
      loopless := ⟨fun x ⟨hadj, _⟩ => G.loopless.irrefl _ hadj⟩ }
  let Xh : Finset (↑S) := (Finset.univ : Finset (↑S)).filter (fun x => x.val ∈ A)
  let Yh : Finset (↑S) := (Finset.univ : Finset (↑S)).filter (fun x => x.val ∈ B)
  have hXh_card : Xh.card = A.card := Finset.card_bij (fun x _ => x.val) (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, Finset.mem_union_left B ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
  have hYh_card : Yh.card = B.card := Finset.card_bij (fun x _ => x.val) (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, Finset.mem_union_right A hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩)
  let Bip : GraphLib.Bipartition H :=
    { X := Xh, Y := Yh
      hdisj := Finset.disjoint_left.mpr (fun x hx hy => Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
      hcover := by ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Xh, Yh, Finset.mem_filter, true_and]; exact Finset.mem_union.mp x.2
      hedge := fun u v ⟨_, hside⟩ => by
        rcases hside with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
        · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩⟩
        · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA⟩⟩ }
  have hdegX : ∀ x ∈ Bip.X, (Bip.Y.card + 1) / 2 + 1 ≤ H.degree x := fun x hx => by
    have hxA : x.val ∈ A := (Finset.mem_filter.mp hx).2
    rw [← H.card_neighborFinset_eq_degree, show Bip.Y.card = B.card from hYh_card]
    refine le_trans (hdegA x.val hxA) (Finset.card_le_card_of_injOn (fun b => if hb : b ∈ B then ⟨b, Finset.mem_union_right A hb⟩ else x) ?_ ?_)
    · intro b hb; simp only [Finset.mem_coe, Finset.mem_filter] at hb
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, hb.1, ↓reduceDIte]; exact ⟨hb.2, Or.inl ⟨hxA, hb.1⟩⟩
    · intro b1 hb1 b2 hb2 heq; simp only [Finset.mem_coe, Finset.mem_filter] at hb1 hb2
      simp only [hb1.1, hb2.1, ↓reduceDIte] at heq; exact congrArg Subtype.val heq
  have hdegY : ∀ y ∈ Bip.Y, (Bip.X.card + 1) / 2 + 1 ≤ H.degree y := fun y hy => by
    have hyB : y.val ∈ B := (Finset.mem_filter.mp hy).2
    rw [← H.card_neighborFinset_eq_degree, show Bip.X.card = A.card from hXh_card]
    refine le_trans (hdegB y.val hyB) (Finset.card_le_card_of_injOn (fun a => if ha : a ∈ A then ⟨a, Finset.mem_union_left B ha⟩ else y) ?_ ?_)
    · intro a ha; simp only [Finset.mem_coe, Finset.mem_filter] at ha
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, ha.1, ↓reduceDIte]; exact ⟨ha.2, Or.inr ⟨hyB, ha.1⟩⟩
    · intro a1 ha1 a2 ha2 heq; simp only [Finset.mem_coe, Finset.mem_filter] at ha1 ha2
      simp only [ha1.1, ha2.1, ↓reduceDIte] at heq; exact congrArg Subtype.val heq
  have hdfly := GraphLib.asym_dfly_bipanconnected Bip (by rw [show Bip.X.card = A.card from hXh_card]; omega)
    (by rw [show Bip.X.card = A.card from hXh_card, show Bip.Y.card = B.card from hYh_card]; exact hAB) hdegX hdegY
  have hlift : ∀ {u v : ↑S} {l : ℕ}, GraphLib.HasPath H u v l → GraphLib.HasPath (G.induce (S : Set V)) u v l := by
    intro u v l ⟨p, hp, hlen⟩
    let hom : H →g G.induce (S : Set V) := ⟨id, fun h => h.1⟩
    exact ⟨p.map hom, SimpleGraph.Walk.IsPath.mk' (by rw [SimpleGraph.Walk.support_map]; exact hp.support_nodup.map (fun _ _ h => h)), by simp [hlen]⟩
  exact ⟨fun u v hu hv hne l hl1 hl2 hpar => hlift (hdfly.1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩) v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hne l hl1 (by rw [show Bip.X.card = A.card from hXh_card]; exact hl2) hpar),
         fun u v hu hv hne l hl1 hl2 hpar => hlift (hdfly.2.2.2 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩) v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hne l hl1 (by rw [show Bip.X.card = A.card from hXh_card, show Bip.Y.card = B.card from hYh_card]; exact hl2) hpar),
         fun u v hu hv l hl1 hl2 hpar => hlift (hdfly.2.1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩) v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) l hl1 (by rw [show Bip.X.card = A.card from hXh_card]; exact hl2) hpar),
         fun u v hu hv l hl1 hl2 hpar => hlift (hdfly.2.2.1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩) v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) l hl1 (by rw [show Bip.X.card = A.card from hXh_card]; exact hl2) hpar)⟩

/-- **Exact `R_cluster_eff` + `ncap` + per-vertex `cap` AsymDFLY Cross-Edge Bound:**
Matches `c1, c2, cb` of `dfly_cr_for_np` directly (returning a 3-way split on `eB = 0`, `eA = 0`, `both > 0`). -/
theorem asym_dfly_R_cluster_cap {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 5 ≤ k) (hd_lo : 2 ≤ d) (hd_ev : Even d)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (A B : Finset V) (hdisj : Disjoint A B)
    (hdisjO : ∀ u ∈ A ∪ B, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (hA3 : 3 ≤ A.card) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card)
    (cap : ℕ) (hcap : ∀ u ∈ A ∪ B, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card ≤ cap) :
    let L := 2 * k + 1 + d
    let eA := ∑ u ∈ A, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card
    let eB := ∑ v ∈ B, (Finset.univ.filter (fun x : Fin L => G.Adj v (f x))).card
    let p := d / 2 + 2
    let qA := min (d / 2 + A.card) ((L - 1) / 2)
    let qB := min (d / 2 + A.card + (if A.card < B.card then 1 else 0)) ((L - 1) / 2)
    let wA := RClusterEff L p qA
    let wB := RClusterEff L p qB
    let m_forb := min (A.card - 1) (k - 2)
    let ncap := L - 2 * m_forb
    let wA2 := min wA ncap
    let wB2 := min wB ncap
    (eB = 0 → eA + eB ≤ min (wA * A.card + (L - wA)) (A.card * cap)) ∧
    (eA = 0 → eA + eB ≤ min (wB * B.card + (L - wB)) (B.card * cap)) ∧
    (0 < eA → 0 < eB → eA + eB ≤
      min (wA2 * A.card + (ncap - wA2)) (A.card * cap) +
      min (wB2 * B.card + (ncap - wB2)) (B.card * cap)) := by
  intro L eA eB p qA qB wA wB m_forb ncap wA2 wB2
  have hLdef : L = 2 * k + 1 + d := rfl
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  rcases hd_ev with ⟨d2, hd_eq⟩
  have hd2_eq : d / 2 = d2 := by omega
  have hp_def : p = d2 + 2 := by dsimp only [p]; omega
  have hLodd : Odd L := ⟨k + d2, by omega⟩
  let g : ℕ := d2 + 1
  have h2g : 2 * g = d + 2 := by omega
  let S := A ∪ B
  have hpaths := asym_dfly_induce_paths_full A B hdisj hA3 hAB hdegA hdegB
  let dbl : Fin L → Fin L := fun z => z + z
  have hdbl_bij : Function.Bijective dbl := doubling_bijective hLodd
  let degW : Finset V → Fin L → ℕ := fun W z => (W.filter (fun u => G.Adj u (f (dbl z)))).card
  have hsum_dbl : ∀ W : Finset V, ∑ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card = ∑ z : Fin L, degW W z := by
    intro W
    have h1 : ∀ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card =
        (Finset.univ.filter (fun z : Fin L => G.Adj u (f (dbl z)))).card := fun u _ => by
      symm; refine Finset.card_bij (fun z _ => dbl z)
        (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
        (fun _ _ _ _ h => hdbl_bij.1 h)
        (fun x hx => by obtain ⟨z, rfl⟩ := hdbl_bij.2 x; exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
    rw [Finset.sum_congr rfl h1]; simp only [degW, Finset.card_filter]; exact Finset.sum_comm
  have hcap_sum : ∀ W : Finset V, W ⊆ S → ∑ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card ≤ W.card * cap := fun W hWS => by
    calc ∑ u ∈ W, _ ≤ ∑ _u ∈ W, cap := Finset.sum_le_sum (fun u hu => hcap u (hWS hu))
      _ = W.card * cap := by simp
  have hside_excess : ∀ (W : Finset V) (q : ℕ), W ⊆ S → 1 ≤ W.card → q ≤ (L - 1) / 2 →
      (∀ u v : ↑S, u.val ∈ W → v.val ∈ W → u ≠ v →
        ∀ j : ℕ, 1 ≤ j → g + j ≤ q → GraphLib.HasPath (G.induce (S : Set V)) u v (2 * j)) →
      ∑ z ∈ (Finset.univ : Finset (Fin L)).filter (fun z => 2 ≤ degW W z), (degW W z - 1) ≤
        RClusterEff L p q * (W.card - 1) := by
    intro W q hWS hW1 hqhalf hWp
    refine excess_le_RClusterEff (L := L) (p := p) (q := q) (M := W.card)
      (by omega) (by omega) hqhalf hW1 (degW W)
      (fun z => Finset.card_filter_le _ _) ?_ ?_
    · intro z1 hz1 z2 hz2 r hr1 hr2 hzeq
      dsimp only [degW] at hz1 hz2
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (W.filter (fun u => G.Adj u (f (dbl z1)))).card)
      have huW := (Finset.mem_filter.mp hu).1; have hu_adj := (Finset.mem_filter.mp hu).2
      have her_pos : 0 < ((W.filter (fun v => G.Adj v (f (dbl z2)))).erase u).card := by
        by_cases hm : u ∈ W.filter (fun v => G.Adj v (f (dbl z2)))
        · rw [Finset.card_erase_of_mem hm]; omega
        · rw [Finset.erase_eq_of_notMem hm]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp her_pos
      have huv := (Finset.mem_erase.mp hv).1; have hvW := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).1
      have hv_adj := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
      let j := r - g
      have h2r : 2 * r < L := by omega
      have hdbl_eq : dbl z2 = dbl z1 + ⟨2 * r, h2r⟩ := by
        rw [hzeq, fin_mk_mod_eq r (by omega)]; exact doubling_add_mk z1 r h2r
      have hpath := hWp ⟨u, hWS huW⟩ ⟨v, hWS hvW⟩ huW hvW (fun h => huv (congrArg Subtype.val h).symm) j
        (by dsimp only [j, g]; omega) (by dsimp only [j, g]; omega)
      exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega)
        (by dsimp only [j, g]; omega) hfinj hcyc hdisjO hpath hdbl_eq hu_adj hv_adj)
    · intro z
      let F1 := W.filter (fun u => G.Adj u (f (dbl z)))
      let F2 := W.filter (fun u => G.Adj u (f (dbl (z + ⟨p - 1, by omega⟩))))
      have hdisjF : Disjoint F1 F2 := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        have huW := (Finset.mem_filter.mp hu1).1
        have h1 := (Finset.mem_filter.mp hu1).2; have h2 := (Finset.mem_filter.mp hu2).2
        have hpg : (⟨p - 1, by omega⟩ : Fin L) = ⟨g, by dsimp only [g]; omega⟩ := Fin.ext (by dsimp only [g]; omega)
        rw [hpg] at h2
        have hdbl_g : dbl (z + ⟨g, by dsimp only [g]; omega⟩) = dbl z + ⟨d + 2, by omega⟩ := by
          dsimp only [dbl]; rw [doubling_add_mk z g (by dsimp only [g]; omega)]; congr 1; apply Fin.ext; exact h2g
        rw [hdbl_g] at h2
        exact single_no_gap_d2 (by omega) hd_lo hno hfinj hcyc (hdisjO u (hWS huW)) h1 h2
      have hc := Finset.card_le_card (Finset.union_subset
        (Finset.filter_subset (fun u => G.Adj u (f (dbl z))) W)
        (Finset.filter_subset (fun u => G.Adj u (f (dbl (z + ⟨p - 1, by omega⟩)))) W))
      rwa [Finset.card_union_of_disjoint hdisjF] at hc
  have hExA : ∑ z ∈ (Finset.univ : Finset (Fin L)).filter (fun z => 2 ≤ degW A z), (degW A z - 1) ≤ wA * (A.card - 1) :=
    hside_excess A qA Finset.subset_union_left (by omega) (min_le_right _ _) (fun u v hu hv hne j hj1 hj2 =>
      hpaths.1 u v hu hv hne (2 * j) (by omega) (by dsimp only [qA, g] at hj2; omega) (by omega))
  have hExB : ∑ z ∈ (Finset.univ : Finset (Fin L)).filter (fun z => 2 ≤ degW B z), (degW B z - 1) ≤ wB * (B.card - 1) :=
    hside_excess B qB Finset.subset_union_right (by omega) (min_le_right _ _) (fun u v hu hv hne j hj1 hj2 =>
      hpaths.2.1 u v hu hv hne (2 * j) (by omega) (by dsimp only [qB, g] at hj2; split_ifs at hj2 <;> omega) (by omega))
  have hcomb : ∀ (W : Finset V) (w supBnd : ℕ), 1 ≤ W.card →
      ((Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW W z)).card ≤ supBnd →
      ∑ z ∈ (Finset.univ : Finset (Fin L)).filter (fun z => 2 ≤ degW W z), (degW W z - 1) ≤ w * (W.card - 1) →
      ∑ z : Fin L, degW W z ≤ min w supBnd * W.card + (supBnd - min w supBnd) := by
    intro W w supBnd hW1 hSup hEx
    let Supp := (Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW W z)
    let Heavy := (Finset.univ : Finset (Fin L)).filter (fun z => 2 ≤ degW W z)
    have hsplit : ∑ z : Fin L, degW W z = Supp.card + ∑ z ∈ Heavy, (degW W z - 1) := by
      have h1 : ∀ z : Fin L, degW W z = (if z ∈ Supp then 1 else 0) + (if z ∈ Heavy then degW W z - 1 else 0) := fun z => by
        simp only [Supp, Heavy, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> omega
      rw [Finset.sum_congr rfl (fun z _ => h1 z), Finset.sum_add_distrib,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.sum_ite_mem, Finset.univ_inter]
    have hEx2 : ∑ z ∈ Heavy, (degW W z - 1) ≤ supBnd * (W.card - 1) := by
      have hsub : Heavy ⊆ Supp := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hz).2; omega⟩
      calc ∑ z ∈ Heavy, (degW W z - 1) ≤ ∑ _z ∈ Heavy, (W.card - 1) :=
            Finset.sum_le_sum (fun z _ => Nat.sub_le_sub_right (Finset.card_filter_le _ _) 1)
        _ = Heavy.card * (W.card - 1) := by simp
        _ ≤ supBnd * (W.card - 1) := Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card hsub) hSup)
    have hExMin : ∑ z ∈ Heavy, (degW W z - 1) ≤ min w supBnd * (W.card - 1) := by
      rcases le_total w supBnd with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    have hmin_le : min w supBnd ≤ supBnd := min_le_right _ _
    have hid : supBnd + min w supBnd * (W.card - 1) = min w supBnd * W.card + (supBnd - min w supBnd) := by
      have hW_eq : W.card - 1 + 1 = W.card := by omega
      have h1 : min w supBnd * (W.card - 1) + min w supBnd = min w supBnd * W.card := by
        calc min w supBnd * (W.card - 1) + min w supBnd = min w supBnd * (W.card - 1 + 1) := by ring
          _ = min w supBnd * W.card := by rw [hW_eq]
      omega
    have hSupp_le : Supp.card ≤ supBnd := hSup
    omega
  have hsupp_opp : ∀ (W1 W2 : Finset V), W1 ⊆ S → W2 ⊆ S →
      (∀ u v : ↑S, u.val ∈ W1 → v.val ∈ W2 → ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      (∀ u v : ↑S, u.val ∈ W2 → v.val ∈ W1 → ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      (0 < ∑ v ∈ W2, (Finset.univ.filter (fun x : Fin L => G.Adj v (f x))).card) →
      ((Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW W1 z)).card ≤ ncap := by
    intro W1 W2 hW1 hW2 hp12 hp21 hpos2
    rw [hsum_dbl W2] at hpos2
    obtain ⟨z0, _, hz0pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ z : Fin L, degW W2 z ≠ 0)
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz0pos)
    have hv0W := (Finset.mem_filter.mp hv0).1; have hv0_adj := (Finset.mem_filter.mp hv0).2
    let Forb : Finset (Fin L) :=
      ((Finset.Icc 1 m_forb).image (fun j => z0 + ⟨k - 1 - j, by omega⟩)) ∪
      ((Finset.Icc 1 m_forb).image (fun j => z0 - ⟨k - 1 - j, by omega⟩))
    have hFdisj : Disjoint ((Finset.Icc 1 m_forb).image (fun j => z0 + ⟨k - 1 - j, by omega⟩))
        ((Finset.Icc 1 m_forb).image (fun j => z0 - ⟨k - 1 - j, by omega⟩)) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨j2, hj2, h2e⟩ := Finset.mem_image.mp h2
      simp only [Finset.mem_Icc] at hj1 hj2
      have hsum0 : (⟨k - 1 - j1, by omega⟩ : Fin L) + ⟨k - 1 - j2, by omega⟩ = 0 := by
        have h' : z0 + ⟨k - 1 - j1, by omega⟩ + ⟨k - 1 - j2, by omega⟩ = z0 := by rw [← h2e, sub_add_cancel]
        exact add_left_cancel (a := z0) (by rw [← add_assoc, h', add_zero])
      have hv := congrArg Fin.val hsum0; rw [Fin.val_add] at hv; simp only [Fin.val_zero] at hv
      rw [Nat.mod_eq_of_lt (by dsimp only [m_forb] at *; omega)] at hv
      dsimp only [m_forb] at *; omega
    have hFcard : Forb.card = 2 * m_forb := by
      rw [Finset.card_union_of_disjoint hFdisj, Finset.card_image_of_injOn, Finset.card_image_of_injOn, Nat.card_Icc]
      · omega
      · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        have hv := congrArg Fin.val (sub_right_inj.mp hab); dsimp only at hv; dsimp only [m_forb] at *; omega
      · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        have hv := congrArg Fin.val (add_left_cancel hab); dsimp only at hv; dsimp only [m_forb] at *; omega
    have hdisj_supp : Disjoint ((Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW W1 z)) Forb := by
      rw [Finset.disjoint_left]; intro z hzS hzF
      obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hzS).2; omega : 0 < degW W1 z)
      have hu0W := (Finset.mem_filter.mp hu0).1; have hu0_adj := (Finset.mem_filter.mp hu0).2
      rcases Finset.mem_union.mp hzF with h1 | h2
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1; simp only [Finset.mem_Icc] at hj
        let m := k - 1 - j
        have h2m : 2 * m < L := by dsimp only [m]; omega
        have hdbl_eq : dbl z0 = dbl (z0 + ⟨m, by omega⟩) + ⟨L - 2 * m, by omega⟩ := by
          have hd : dbl (z0 + ⟨m, by omega⟩) = dbl z0 + ⟨2 * m, h2m⟩ := doubling_add_mk z0 m h2m
          rw [hd, add_assoc]
          have h0 : (⟨2 * m, h2m⟩ : Fin L) + ⟨L - 2 * m, by omega⟩ = 0 := by
            apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]; rw [show 2 * m + (L - 2 * m) = L by omega, Nat.mod_self]
          rw [h0, add_zero]
        have hpath := hp12 ⟨u0, hW1 hu0W⟩ ⟨v0, hW2 hv0W⟩ hu0W hv0W (2 * j + 1) (by omega) (by dsimp only [m_forb] at hj; omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by dsimp only [m, m_forb] at *; omega)
          (by dsimp only [m]; omega) hfinj hcyc hdisjO hpath hdbl_eq hu0_adj hv0_adj)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2; simp only [Finset.mem_Icc] at hj
        let m := k - 1 - j
        have h2m : 2 * m < L := by dsimp only [m]; omega
        have hdbl_eq : dbl (z0 - ⟨m, by omega⟩) = dbl z0 + ⟨L - 2 * m, by omega⟩ := by
          have hd : dbl ((z0 - ⟨m, by omega⟩) + ⟨m, by omega⟩) = dbl (z0 - ⟨m, by omega⟩) + ⟨2 * m, h2m⟩ :=
            doubling_add_mk (z0 - ⟨m, by omega⟩) m h2m
          rw [sub_add_cancel] at hd
          rw [hd, add_assoc]
          have h0 : (⟨2 * m, h2m⟩ : Fin L) + ⟨L - 2 * m, by omega⟩ = 0 := by
            apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]; rw [show 2 * m + (L - 2 * m) = L by omega, Nat.mod_self]
          rw [h0, add_zero]
        have hpath := hp21 ⟨v0, hW2 hv0W⟩ ⟨u0, hW1 hu0W⟩ hv0W hu0W (2 * j + 1) (by omega) (by dsimp only [m_forb] at hj; omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by dsimp only [m, m_forb] at *; omega)
          (by dsimp only [m]; omega) hfinj hcyc hdisjO hpath hdbl_eq hv0_adj hu0_adj)
    have hle := Finset.card_le_univ (((Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW W1 z)) ∪ Forb)
    rw [Finset.card_union_of_disjoint hdisj_supp, hFcard, Fintype.card_fin] at hle
    dsimp only [ncap]; omega
  have hRCE_le_L : ∀ q : ℕ, RClusterEff L p q ≤ L := fun q => by
    dsimp only [RClusterEff]; split_ifs with h1 h2 h3
    · exact le_refl L
    · exact min_le_right _ _
    · exact min_le_left _ _
    · apply max_le (min_le_right _ _)
      have hdiv : L / (p - 1 + q) * (p - 1 + q) + L % (p - 1 + q) = L := by have := Nat.div_add_mod L (p - 1 + q); linarith
      have hqge : 1 ≤ q := by omega
      have h1' : L / (p - 1 + q) * (p - 1) + L / (p - 1 + q) * q + L % (p - 1 + q) = L := by nlinarith
      have h2' : L % (p - 1 + q) - q ≤ L % (p - 1 + q) := Nat.sub_le _ _
      omega
  refine ⟨fun hB0 => ?_, fun hA0 => ?_, fun hApos hBpos => ?_⟩
  · rw [hB0, add_zero]
    refine le_min ?_ (hcap_sum A Finset.subset_union_left)
    have hSupL : ((Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW A z)).card ≤ L := by
      have := Finset.card_le_univ ((Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW A z)); simpa using this
    have hc := hcomb A wA L (by omega) hSupL hExA
    rw [min_eq_left (hRCE_le_L qA)] at hc
    dsimp only [eA]; rwa [hsum_dbl A]
  · rw [hA0, zero_add]
    refine le_min ?_ (hcap_sum B Finset.subset_union_right)
    have hSupL : ((Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW B z)).card ≤ L := by
      have := Finset.card_le_univ ((Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW B z)); simpa using this
    have hc := hcomb B wB L (by omega) hSupL hExB
    rw [min_eq_left (hRCE_le_L qB)] at hc
    dsimp only [eB]; rwa [hsum_dbl B]
  · have hSupA := hsupp_opp A B Finset.subset_union_left Finset.subset_union_right hpaths.2.2.1 hpaths.2.2.2 hBpos
    have hSupB := hsupp_opp B A Finset.subset_union_right Finset.subset_union_left hpaths.2.2.2 hpaths.2.2.1 hApos
    have hA_le : eA ≤ min (wA2 * A.card + (ncap - wA2)) (A.card * cap) :=
      le_min (by dsimp only [eA]; rw [hsum_dbl A]; exact hcomb A wA ncap (by omega) hSupA hExA) (hcap_sum A Finset.subset_union_left)
    have hB_le : eB ≤ min (wB2 * B.card + (ncap - wB2)) (B.card * cap) :=
      le_min (by dsimp only [eB]; rw [hsum_dbl B]; exact hcomb B wB ncap (by omega) hSupB hExB) (hcap_sum B Finset.subset_union_right)
    exact add_le_add hA_le hB_le

/-- Helper: build `cycleGraph (2*k + 1) ⊑ G` from a path of length `2*k - 3` in `S` plus 3 distinct vertices `f c1, f c2, f c3` on `O`. -/
private lemma cycle_of_path_and_3 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L k : ℕ} [NeZero L] (hk : 5 ≤ k)
    {f : Fin L → V} (hfinj : Function.Injective f)
    {S : Finset V} (hdisj : ∀ u ∈ S, ∀ i : Fin L, u ≠ f i)
    {u v : ↑S} (hp : GraphLib.HasPath (G.induce (S : Set V)) u v (2 * k - 3))
    {c1 c2 c3 : Fin L} (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3)
    (hv1 : G.Adj v.val (f c1)) (ha12 : G.Adj (f c1) (f c2)) (ha23 : G.Adj (f c2) (f c3)) (h3u : G.Adj (f c3) u.val) :
    cycleGraph (2 * k + 1) ⊑ G := by
  let n := 2 * k + 1
  have : NeZero n := ⟨by omega⟩
  obtain ⟨p, hpath, hplen⟩ := hp
  have hsup_len : p.support.length = 2 * k - 2 := by rw [SimpleGraph.Walk.length_support, hplen]; omega
  let g : Fin n → V := fun i =>
    if h : i.val < 2 * k - 2 then (p.support[i.val]'(by omega)).val
    else if i.val = 2 * k - 2 then f c1
    else if i.val = 2 * k - 1 then f c2
    else f c3
  have hg_inj : Function.Injective g := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    by_cases ha1 : a.val < 2 * k - 2 <;> by_cases hb1 : b.val < 2 * k - 2
    · simp only [g, ha1, hb1, ↓reduceDIte] at hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hpath.support_nodup).mp (Subtype.ext hab))
    · simp only [g, ha1, hb1, ↓reduceDIte] at hab
      split_ifs at hab <;> exact absurd hab (hdisj _ (p.support[a.val]'(by omega)).2 _)
    · simp only [g, ha1, hb1, ↓reduceDIte] at hab
      split_ifs at hab <;> exact absurd hab.symm (hdisj _ (p.support[b.val]'(by omega)).2 _)
    · simp only [g, ha1, hb1, ↓reduceDIte] at hab
      split_ifs at hab with h1 h2 h3 h4 h5 h6
      · exact Fin.ext (by omega)
      · exact absurd (hfinj hab) h12
      · exact absurd (hfinj hab) h13
      · exact absurd (hfinj hab).symm h12
      · exact Fin.ext (by omega)
      · exact absurd (hfinj hab) h23
      · exact absurd (hfinj hab).symm h13
      · exact absurd (hfinj hab).symm h23
      · exact Fin.ext (by omega)
  have hg_adj : ∀ i : Fin n, G.Adj (g i) (g (i + 1)) := by
    intro i; have hi := i.isLt
    have hsucc : (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := GraphLib.fin_val_add_one (by omega) i
    by_cases h1 : i.val < 2 * k - 3
    · have ha1 : i.val < 2 * k - 2 := by omega
      have hb1 : (i + 1).val < 2 * k - 2 := by rw [hsucc]; split_ifs <;> omega
      have hval2 : (i + 1).val = i.val + 1 := by rw [hsucc]; split_ifs <;> omega
      simp only [g, ha1, hb1, ↓reduceDIte]
      have hstep := (List.isChain_iff_getElem.mp p.isChain_adj_support) i.val (by omega)
      have heq2 : p.support[(i + 1).val]'(by omega) = p.support[i.val + 1]'(by omega) := by simp only [hval2]
      rw [heq2]; exact hstep
    · by_cases h2 : i.val = 2 * k - 3
      · have ha1 : i.val < 2 * k - 2 := by omega
        have hb1 : ¬ (i + 1).val < 2 * k - 2 := by rw [hsucc]; split_ifs <;> omega
        have hval2 : (i + 1).val = 2 * k - 2 := by rw [hsucc]; split_ifs <;> omega
        dsimp only [g]; rw [dif_pos ha1, dif_neg hb1, if_pos hval2]
        have hlast : p.support[i.val]'(by omega) = v := by
          have := SimpleGraph.Walk.getLast_support p; rw [List.getLast_eq_getElem] at this; convert this using 2; omega
        rw [hlast]; exact hv1
      · by_cases h3 : i.val = 2 * k - 2
        · have ha1 : ¬ i.val < 2 * k - 2 := by omega
          have hb1 : ¬ (i + 1).val < 2 * k - 2 := by rw [hsucc]; split_ifs <;> omega
          have hval2 : (i + 1).val = 2 * k - 1 := by rw [hsucc]; split_ifs <;> omega
          dsimp only [g]; rw [dif_neg ha1, if_pos h3, dif_neg hb1, if_neg (by omega), if_pos hval2]
          exact ha12
        · by_cases h4 : i.val = 2 * k - 1
          · have ha1 : ¬ i.val < 2 * k - 2 := by omega
            have hb1 : ¬ (i + 1).val < 2 * k - 2 := by rw [hsucc]; split_ifs <;> omega
            have hval2 : (i + 1).val = 2 * k := by rw [hsucc]; split_ifs <;> omega
            dsimp only [g]; rw [dif_neg ha1, if_neg (by omega), if_pos h4, dif_neg hb1, if_neg (by omega), if_neg (by omega)]
            exact ha23
          · have h5 : i.val = 2 * k := by omega
            have ha1 : ¬ i.val < 2 * k - 2 := by omega
            have hval2 : (i + 1).val = 0 := by rw [hsucc]; split_ifs <;> omega
            have hb1 : (i + 1).val < 2 * k - 2 := by omega
            dsimp only [g]; rw [dif_neg ha1, if_neg (by omega), if_neg (by omega), dif_pos hb1]
            have hhead : p.support[(i + 1).val]'(by omega) = u := by
              simp only [hval2]; have := SimpleGraph.Walk.head_support p; rw [List.head_eq_getElem_zero] at this; convert this using 2
            rw [hhead]; exact h3u
  exact GraphLib.cycleGraph_of_fin_adj (by omega) g hg_inj hg_adj

/-- **External-Vertex Cap for `d = 2, a >= k + 1`:**
If BOTH `e(A, O) > 0` and `e(B, O) > 0`, then EVERY vertex `w ∉ A ∪ B ∪ O` that has at least one
neighbor in `A ∪ B` satisfies `degO(w) <= 4`! -/
theorem asym_dfly_dp2_hi_a_ext_deg4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 5 ≤ k)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 3) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 3), G.Adj (f i) (f (i + 1)))
    (A B : Finset V) (hdisj : Disjoint A B)
    (hdisjO : ∀ u ∈ A ∪ B, ∀ i : Fin (2 * k + 3), u ≠ f i)
    (hA_lo : k + 1 ≤ A.card) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card)
    (hApos : 0 < ∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * k + 3) => G.Adj u (f x))).card)
    (hBpos : 0 < ∑ v ∈ B, (Finset.univ.filter (fun x : Fin (2 * k + 3) => G.Adj v (f x))).card)
    (w : V) (hw_notS : w ∉ A ∪ B) (hw_notO : ∀ i : Fin (2 * k + 3), w ≠ f i)
    (hw_adj : ∃ u ∈ A ∪ B, G.Adj w u) :
    (Finset.univ.filter (fun x : Fin (2 * k + 3) => G.Adj w (f x))).card ≤ 4 := by
  let L := 2 * k + 3
  have hLdef : L = 2 * k + 3 := rfl
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  have hLodd : Odd L := ⟨k + 1, by omega⟩
  let S := A ∪ B
  have hpaths := asym_dfly_induce_paths A B hdisj (by omega) hAB hdegA hdegB
  let dbl : Fin L → Fin L := fun z => z + z
  have hdbl_bij : Function.Bijective dbl := doubling_bijective hLodd
  let Sw := insert w S
  have hdisjSw : ∀ u ∈ Sw, ∀ i : Fin L, u ≠ f i := fun u hu i => by
    rcases Finset.mem_insert.mp hu with rfl | huS
    · exact hw_notO i
    · exact hdisjO u huS i
  -- Lift an odd path of length `2*j - 1` from `x1 ∈ S` to `u0 ∈ S` into an even path `2*j` from `w` to `u0` in `Sw`!
  have hmain : ∀ (u0 : V) (hu0S : u0 ∈ S) (z0 : Fin L), G.Adj u0 (f (dbl z0)) →
      (∀ j : ℕ, 2 ≤ j → j ≤ k - 1 →
        GraphLib.HasPath (G.induce (Sw : Set V)) ⟨w, Finset.mem_insert_self w S⟩ ⟨u0, Finset.mem_insert_of_mem hu0S⟩ (2 * j) ∧
        GraphLib.HasPath (G.induce (Sw : Set V)) ⟨u0, Finset.mem_insert_of_mem hu0S⟩ ⟨w, Finset.mem_insert_self w S⟩ (2 * j)) →
      (Finset.univ.filter (fun x : Fin L => G.Adj w (f x))).card ≤ 4 := by
    intro u0 hu0S z0 hu0z hwp
    let NZw : Finset (Fin L) := Finset.univ.filter (fun z => G.Adj w (f (dbl z)))
    have hNZc : NZw.card = (Finset.univ.filter (fun x : Fin L => G.Adj w (f x))).card :=
      Finset.card_bij (fun z _ => dbl z) (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
        (fun _ _ _ _ h => hdbl_bij.1 h)
        (fun x hx => by obtain ⟨z, rfl⟩ := hdbl_bij.2 x; exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
    have hforb : ∀ z ∈ NZw, (z - z0).val ≤ 3 ∨ L - 3 ≤ (z - z0).val := by
      intro z hz; by_contra hmid; push Not at hmid
      have hlt := (z - z0).isLt
      by_cases hhalf : (z - z0).val ≤ k + 1
      · let r := (z - z0).val
        let j := r - 2
        have h2r : 2 * r < L := by omega
        have hdbl_eq : dbl z = dbl z0 + ⟨2 * r, h2r⟩ := by
          have hzeq : z = z0 + ⟨r, hlt⟩ := (add_sub_cancel z0 z).symm
          rw [hzeq]; exact doubling_add_mk z0 r h2r
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by dsimp only [j, r]; omega)
          hfinj hcyc hdisjSw (hwp j (by dsimp only [j, r]; omega) (by dsimp only [j, r]; omega)).2 hdbl_eq hu0z (Finset.mem_filter.mp hz).2)
      · have hrev : (z0 - z).val = L - (z - z0).val := by
          have h1 : (z - z0) + (z0 - z) = 0 := by abel
          have h2 := congrArg Fin.val h1; rw [Fin.val_add] at h2; simp only [Fin.val_zero] at h2
          have := (z0 - z).isLt
          by_cases hlt' : (z - z0).val + (z0 - z).val < L
          · rw [Nat.mod_eq_of_lt hlt'] at h2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
        let r := (z0 - z).val
        let j := r - 2
        have h2r : 2 * r < L := by omega
        have hdbl_eq : dbl z0 = dbl z + ⟨2 * r, h2r⟩ := by
          have hzeq : z0 = z + ⟨r, (z0 - z).isLt⟩ := (add_sub_cancel z z0).symm
          rw [hzeq]; exact doubling_add_mk z r h2r
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by dsimp only [j, r]; omega)
          hfinj hcyc hdisjSw (hwp j (by dsimp only [j, r]; omega) (by dsimp only [j, r]; omega)).1 hdbl_eq (Finset.mem_filter.mp hz).2 hu0z)
    have hno2 : ∀ z ∈ NZw, z + ⟨2, by omega⟩ ∉ NZw := fun z hz h2 => by
      have h1 := (Finset.mem_filter.mp hz).2; have h2' := (Finset.mem_filter.mp h2).2
      have hdbl4 : dbl (z + ⟨2, by omega⟩) = dbl z + ⟨4, by omega⟩ := doubling_add_mk z 2 (by omega)
      rw [hdbl4] at h2'
      exact single_no_gap_d2 (k := k) (d := 2) (by omega) (by omega) hno hfinj hcyc hw_notO h1 h2'
    -- Map NZw into range 7 via z ↦ (z - z0 + 3).val, avoiding +2!
    let M : Finset ℕ := NZw.image (fun z => (z - z0 + ⟨3, by omega⟩).val)
    have hMc : M.card = NZw.card := Finset.card_image_of_injective _ (fun a b hab => sub_left_inj.mp (add_right_cancel (Fin.ext hab)))
    have hMsub : M ⊆ Finset.range 7 := fun t ht => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
      rw [Fin.val_add]; dsimp only
      have hlt := (z - z0).isLt
      rcases hforb z hz with hlo | hhi
      · rw [Nat.mod_eq_of_lt (by omega)]; exact Finset.mem_range.mpr (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; exact Finset.mem_range.mpr (by omega)
    have hMno2 : ∀ t ∈ M, t + 2 ∉ M := fun t ht ht2 => by
      obtain ⟨z1, hz1, ht1⟩ := Finset.mem_image.mp ht; obtain ⟨z2, hz2, ht2'⟩ := Finset.mem_image.mp ht2
      have htlt : t < 7 := Finset.mem_range.mp (hMsub ht)
      have hz2eq : z2 = z1 + ⟨2, by omega⟩ := by
        have h1 : z2 - z0 + ⟨3, by omega⟩ = (z1 - z0 + ⟨3, by omega⟩) + ⟨2, by omega⟩ := by
          apply Fin.ext; rw [ht2', Fin.val_add, ht1]; dsimp only; exact (Nat.mod_eq_of_lt (by omega)).symm
        have h2 : z2 - z0 = z1 - z0 + ⟨2, by omega⟩ := by
          apply add_right_cancel (b := (⟨3, by omega⟩ : Fin L))
          calc (z2 - z0) + ⟨3, by omega⟩ = (z1 - z0 + ⟨3, by omega⟩) + ⟨2, by omega⟩ := h1
            _ = (z1 - z0 + ⟨2, by omega⟩) + ⟨3, by omega⟩ := by abel
        have h3 : z2 - z0 = (z1 + ⟨2, by omega⟩) - z0 := by rw [h2]; abel
        exact sub_left_inj.mp h3
      exact hno2 z1 hz1 (hz2eq ▸ hz2)
    -- 4-pair cover of range 7: {0,2}, {4,6}, {1,3}, {5} -> M.card <= 4!
    have hpair : ∀ a b : ℕ, b = a + 2 → (M ∩ {a, b}).card ≤ 1 := fun a b hab => by
      by_contra hgt; push Not at hgt
      have hsub2 : ({a, b} : Finset ℕ) ⊆ M := by
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := M) (s₂ := {a, b}))
        have h2 : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
        have heq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := M) (s₂ := {a, b})) (by omega)
        rw [← heq]; exact Finset.inter_subset_left
      exact hMno2 a (hsub2 (Finset.mem_insert_self _ _)) (hab ▸ hsub2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hcov : M ⊆ (M ∩ {0, 2}) ∪ (M ∩ {4, 6}) ∪ (M ∩ {1, 3}) ∪ (M ∩ {5}) := fun t ht => by
      have hlt : t < 7 := Finset.mem_range.mp (hMsub ht)
      interval_cases t <;> simp [ht]
    have hc1 := Finset.card_le_card hcov
    have hc2 := Finset.card_union_le ((M ∩ {0, 2}) ∪ (M ∩ {4, 6}) ∪ (M ∩ {1, 3})) (M ∩ {5})
    have hc3 := Finset.card_union_le ((M ∩ {0, 2}) ∪ (M ∩ {4, 6})) (M ∩ {1, 3})
    have hc4 := Finset.card_union_le (M ∩ {0, 2}) (M ∩ {4, 6})
    have hp1 := hpair 0 2 rfl; have hp2 := hpair 4 6 rfl; have hp3 := hpair 1 3 rfl
    have hp4 : (M ∩ {5}).card ≤ 1 := le_trans (Finset.card_le_card Finset.inter_subset_right) (by simp)
    omega
  -- Helper to prepend w - x1 to any path in S from x1 to u0:
  have hprepend : ∀ (x1 u0 : V) (hx1S : x1 ∈ S) (hu0S : u0 ∈ S) (hadj : G.Adj w x1) (l : ℕ),
      GraphLib.HasPath (G.induce (S : Set V)) ⟨x1, hx1S⟩ ⟨u0, hu0S⟩ l →
      GraphLib.HasPath (G.induce (Sw : Set V)) ⟨w, Finset.mem_insert_self w S⟩ ⟨u0, Finset.mem_insert_of_mem hu0S⟩ (l + 1) ∧
      GraphLib.HasPath (G.induce (Sw : Set V)) ⟨u0, Finset.mem_insert_of_mem hu0S⟩ ⟨w, Finset.mem_insert_self w S⟩ (l + 1) := by
    intro x1 u0 hx1S hu0S hadj l ⟨p, hp, hlen⟩
    let emb : G.induce (S : Set V) →g G.induce (Sw : Set V) := ⟨fun y => ⟨y.val, Finset.mem_insert_of_mem y.2⟩, fun h => h⟩
    let p' := p.map emb
    have hp' : p'.IsPath := SimpleGraph.Walk.IsPath.mk' (by rw [SimpleGraph.Walk.support_map]; exact hp.support_nodup.map (fun (a b : ↑S) (h : emb a = emb b) => Subtype.ext (congrArg (Subtype.val : ↑Sw → V) h)))
    have hnotw : (⟨w, Finset.mem_insert_self w S⟩ : ↑Sw) ∉ p'.support := by
      rw [SimpleGraph.Walk.support_map, List.mem_map]; rintro ⟨y, _, hy⟩
      have hval : y.val = w := congrArg Subtype.val hy
      exact hw_notS (hval ▸ y.2)
    let pw := SimpleGraph.Walk.cons (show (G.induce (Sw : Set V)).Adj ⟨w, Finset.mem_insert_self w S⟩ ⟨x1, Finset.mem_insert_of_mem hx1S⟩ from hadj) p'
    have hpw : pw.IsPath := SimpleGraph.Walk.IsPath.cons hp' hnotw
    have hlen_pw : pw.length = l + 1 := by simp [pw, p', hlen]
    exact ⟨⟨pw, hpw, hlen_pw⟩, ⟨pw.reverse, hpw.reverse, by simp [hlen_pw]⟩⟩
  obtain ⟨x1, hx1S, hwx1⟩ := hw_adj
  change 0 < ∑ u ∈ A, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card at hApos
  change 0 < ∑ v ∈ B, (Finset.univ.filter (fun x : Fin L => G.Adj v (f x))).card at hBpos
  rcases Finset.mem_union.mp hx1S with hx1A | hx1B
  · -- x1 ∈ A: pick u0 ∈ B with an edge to O!
    obtain ⟨u0, hu0B, hu0pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ v ∈ B, (Finset.univ.filter (fun x : Fin L => G.Adj v (f x))).card ≠ 0)
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hu0pos)
    obtain ⟨z0, hz0⟩ := hdbl_bij.2 x0
    exact hmain u0 (Finset.mem_union_right A hu0B) z0 (hz0 ▸ (Finset.mem_filter.mp hx0).2) (fun j hj1 hj2 => by
      have hp := hpaths.2.2.1 ⟨x1, hx1S⟩ ⟨u0, Finset.mem_union_right A hu0B⟩ hx1A hu0B (2 * j - 1) (by omega) (by omega) (by omega)
      have := hprepend x1 u0 hx1S (Finset.mem_union_right A hu0B) hwx1 (2 * j - 1) hp
      rwa [show 2 * j - 1 + 1 = 2 * j by omega] at this)
  · -- x1 ∈ B: pick u0 ∈ A with an edge to O!
    obtain ⟨u0, hu0A, hu0pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ u ∈ A, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card ≠ 0)
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hu0pos)
    obtain ⟨z0, hz0⟩ := hdbl_bij.2 x0
    exact hmain u0 (Finset.mem_union_left B hu0A) z0 (hz0 ▸ (Finset.mem_filter.mp hx0).2) (fun j hj1 hj2 => by
      have hp := hpaths.2.2.2 ⟨x1, hx1S⟩ ⟨u0, Finset.mem_union_left B hu0A⟩ hx1B hu0A (2 * j - 1) (by omega) (by omega) (by omega)
      have := hprepend x1 u0 hx1S (Finset.mem_union_left B hu0A) hwx1 (2 * j - 1) hp
      rwa [show 2 * j - 1 + 1 = 2 * j by omega] at this)

/-- **Sharp `d = 2, a >= k + 1` Both-Sides Active AsymDFLY Bound (`2*a + 2*b`) + Exact Turán/Indep Kill for `n ∈ {11, 13, 15}`:**
When `d = 2` (`L = 2*k + 3`, `k >= 5`), `k + 1 <= a <= b`, and BOTH `e(A, O) > 0` and `e(B, O) > 0`:
1. Always `e(A, O) <= 2 * A.card` and `e(B, O) <= 2 * B.card`.
2. If `A, B` are independent sets in `G`, `alpha(G) <= hi`:
   - If `B.card = hi`: `False`!
   - If `B.card + 1 = hi ∧ e(O) < (2 * k - 1) * (2 * k - 2) / 2`: `e(B, O) <= B.card + 4` (hence `e(A, O) + e(B, O) <= 2 * A.card + B.card + 4`).
   - If `B.card + 2 = hi ∧ A.card = B.card ∧ ((k = 5 ∧ e(O) <= 26) ∨ (k = 6 ∧ e(O) <= 39) ∨ (k = 7 ∧ e(O) <= 52))`:
     `e(A, B) + e(A, O) + e(B, O) <= A.card * B.card + 2 * A.card + B.card + 4`! -/
private lemma asym_dfly_dp2_side_struct {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 5 ≤ k)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 3) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 3), G.Adj (f i) (f (i + 1)))
    (A B : Finset V) (hdisj : Disjoint A B)
    (hdisjO : ∀ u ∈ A ∪ B, ∀ i : Fin (2 * k + 3), u ≠ f i)
    (hA_lo : k + 1 ≤ A.card) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card)
    (hApos : 0 < ∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * k + 3) => G.Adj u (f x))).card)
    (hBpos : 0 < ∑ v ∈ B, (Finset.univ.filter (fun x : Fin (2 * k + 3) => G.Adj v (f x))).card) :
    let L := 2 * k + 3
    let S := A ∪ B
    let dbl : Fin L → Fin L := fun z => z + z
    let degW : Finset V → Fin L → ℕ := fun W z => (W.filter (fun u => G.Adj u (f (dbl z)))).card
    (∀ W ⊆ S, ∀ z : Fin L, degW W z + degW W (z + ⟨2, by omega⟩) ≤ W.card) ∧
    (∀ (W1 W2 : Finset V), W1 ⊆ S → W2 ⊆ S →
      (∀ u v : ↑S, u.val ∈ W1 → v.val ∈ W2 → ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      (∀ u v : ↑S, u.val ∈ W2 → v.val ∈ W1 → ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      ∀ u ∈ W1, ∀ v ∈ W2, ∀ z1 z2 : Fin L, G.Adj u (f (dbl z1)) → G.Adj v (f (dbl z2)) →
      ((z2 - z1).val = 0 ∨ (k - 1 ≤ (z2 - z1).val ∧ (z2 - z1).val ≤ k + 4)) ∧
      (G.Adj u v → (z2 - z1).val = 0 ∨ (k ≤ (z2 - z1).val ∧ (z2 - z1).val ≤ k + 3))) ∧
    (let e1 := ∑ u ∈ A, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card
     let Supp1 := (Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW A z)
     Supp1.card ≤ 7 ∧ e1 ≤ 2 * A.card ∧
     (A.card + 4 < e1 → ∃ s : Fin L, Supp1 ⊆ {s, s + ⟨1, by omega⟩, s + ⟨2, by omega⟩, s + ⟨3, by omega⟩} ∧ 2 ≤ Supp1.card)) ∧
    (let e1 := ∑ u ∈ B, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card
     let Supp1 := (Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW B z)
     Supp1.card ≤ 7 ∧ e1 ≤ 2 * B.card ∧
     (B.card + 4 < e1 → ∃ s : Fin L, Supp1 ⊆ {s, s + ⟨1, by omega⟩, s + ⟨2, by omega⟩, s + ⟨3, by omega⟩} ∧ 2 ≤ Supp1.card)) := by
  intro L S dbl degW
  have hLdef : L = 2 * k + 3 := rfl
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  have hLodd : Odd L := ⟨k + 1, by omega⟩
  have hpaths := asym_dfly_induce_paths A B hdisj (by omega) hAB hdegA hdegB
  have hdbl_bij : Function.Bijective dbl := doubling_bijective hLodd
  have hsum_dbl : ∀ W : Finset V, ∑ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card = ∑ z : Fin L, degW W z := by
    intro W
    have h1 : ∀ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card =
        (Finset.univ.filter (fun z : Fin L => G.Adj u (f (dbl z)))).card := fun u _ => by
      symm; refine Finset.card_bij (fun z _ => dbl z)
        (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
        (fun _ _ _ _ h => hdbl_bij.1 h)
        (fun x hx => by obtain ⟨z, rfl⟩ := hdbl_bij.2 x; exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
    rw [Finset.sum_congr rfl h1]; simp only [degW, Finset.card_filter]; exact Finset.sum_comm
  have hdisj2 : ∀ (W : Finset V), W ⊆ S → ∀ z : Fin L, degW W z + degW W (z + ⟨2, by omega⟩) ≤ W.card := by
    intro W hWS z
    let F1 := W.filter (fun u => G.Adj u (f (dbl z)))
    let F2 := W.filter (fun u => G.Adj u (f (dbl (z + ⟨2, by omega⟩))))
    have hd : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      have h1 := (Finset.mem_filter.mp hu1).2; have h2 := (Finset.mem_filter.mp hu2).2
      have hdbl4 : dbl (z + ⟨2, by omega⟩) = dbl z + ⟨4, by omega⟩ := doubling_add_mk z 2 (by omega)
      rw [hdbl4] at h2
      exact single_no_gap_d2 (k := k) (d := 2) (by omega) (by omega) hno hfinj hcyc (hdisjO u (hWS (Finset.mem_filter.mp hu1).1)) h1 h2
    have hc := Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset (fun u => G.Adj u (f (dbl z))) W)
      (Finset.filter_subset (fun u => G.Adj u (f (dbl (z + ⟨2, by omega⟩)))) W))
    rwa [Finset.card_union_of_disjoint hd] at hc
  have hsame_close : ∀ (W : Finset V), W ⊆ S →
      (∀ u v : ↑S, u.val ∈ W → v.val ∈ W → u ≠ v →
        ∀ l, 2 ≤ l → l ≤ 2 * A.card - 2 → l % 2 = 0 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      ∀ u ∈ W, ∀ v ∈ W, u ≠ v → ∀ z1 z2 : Fin L, G.Adj u (f (dbl z1)) → G.Adj v (f (dbl z2)) →
      (z2 - z1).val ≤ 2 ∨ L - 2 ≤ (z2 - z1).val := by
    intro W hWS hWp u huW v hvW huv z1 z2 h1 h2
    by_contra hmid; push Not at hmid
    have hlt := (z2 - z1).isLt
    by_cases hhalf : (z2 - z1).val ≤ k + 1
    · let r := (z2 - z1).val; let j := r - 2
      have h2r : 2 * r < L := by omega
      have hjeq : z2 = z1 + ⟨r, hlt⟩ := (add_sub_cancel z1 z2).symm
      have hdbl_eq : dbl z2 = dbl z1 + ⟨2 * r, h2r⟩ := by rw [hjeq]; exact doubling_add_mk z1 r h2r
      have hpath := hWp ⟨u, hWS huW⟩ ⟨v, hWS hvW⟩ huW hvW (fun h => huv (congrArg Subtype.val h))
        (2 * j) (by dsimp only [j, r]; omega) (by dsimp only [j, r]; omega) (by omega)
      exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by dsimp only [j, r]; omega)
        hfinj hcyc hdisjO hpath hdbl_eq h1 h2)
    · have hrev : (z1 - z2).val = L - (z2 - z1).val := by
        have h1' : (z2 - z1) + (z1 - z2) = 0 := by abel
        have h2' := congrArg Fin.val h1'; rw [Fin.val_add] at h2'; simp only [Fin.val_zero] at h2'
        have := (z1 - z2).isLt
        by_cases hlt' : (z2 - z1).val + (z1 - z2).val < L
        · rw [Nat.mod_eq_of_lt hlt'] at h2'; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2'; omega
      let r := (z1 - z2).val; let j := r - 2
      have h2r : 2 * r < L := by omega
      have hjeq : z1 = z2 + ⟨r, (z1 - z2).isLt⟩ := (add_sub_cancel z2 z1).symm
      have hdbl_eq : dbl z1 = dbl z2 + ⟨2 * r, h2r⟩ := by rw [hjeq]; exact doubling_add_mk z2 r h2r
      have hpath := hWp ⟨v, hWS hvW⟩ ⟨u, hWS huW⟩ hvW huW (fun h => huv (congrArg Subtype.val h).symm)
        (2 * j) (by dsimp only [j, r]; omega) (by dsimp only [j, r]; omega) (by omega)
      exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by dsimp only [j, r]; omega)
        hfinj hcyc hdisjO hpath hdbl_eq h2 h1)
  have hopp_allow : ∀ (W1 W2 : Finset V), W1 ⊆ S → W2 ⊆ S →
      (∀ u v : ↑S, u.val ∈ W1 → v.val ∈ W2 → ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      (∀ u v : ↑S, u.val ∈ W2 → v.val ∈ W1 → ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      ∀ u ∈ W1, ∀ v ∈ W2, ∀ z1 z2 : Fin L, G.Adj u (f (dbl z1)) → G.Adj v (f (dbl z2)) →
      ((z2 - z1).val = 0 ∨ (k - 1 ≤ (z2 - z1).val ∧ (z2 - z1).val ≤ k + 4)) ∧
      (G.Adj u v → (z2 - z1).val = 0 ∨ (k ≤ (z2 - z1).val ∧ (z2 - z1).val ≤ k + 3)) := by
    intro W1 W2 hW1 hW2 hp12 hp21 u huW v hvW z1 z2 h1 h2
    have hforb_m : ∀ (m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k - 1),
        (m ≤ k - 2 ∨ G.Adj u v) → (z2 - z1).val ≠ m ∧ (z1 - z2).val ≠ m := by
      intro m hm hmk hcond
      have h2m : 2 * m < L := by omega
      have hpath12 : GraphLib.HasPath (G.induce (S : Set V)) ⟨u, hW1 huW⟩ ⟨v, hW2 hvW⟩ (2 * (k - 1 - m) + 1) := by
        rcases hcond with hle | hadj
        · exact hp12 ⟨u, hW1 huW⟩ ⟨v, hW2 hvW⟩ huW hvW _ (by omega) (by omega) (by omega)
        · by_cases hle : m ≤ k - 2
          · exact hp12 ⟨u, hW1 huW⟩ ⟨v, hW2 hvW⟩ huW hvW _ (by omega) (by omega) (by omega)
          · have h1m : 2 * (k - 1 - m) + 1 = 1 := by omega
            rw [h1m]
            exact ⟨SimpleGraph.Walk.cons (show (G.induce (S : Set V)).Adj ⟨u, hW1 huW⟩ ⟨v, hW2 hvW⟩ from hadj) SimpleGraph.Walk.nil,
                   SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [G.ne_of_adj hadj]), rfl⟩
      have hpath21 : GraphLib.HasPath (G.induce (S : Set V)) ⟨v, hW2 hvW⟩ ⟨u, hW1 huW⟩ (2 * (k - 1 - m) + 1) := by
        rcases hcond with hle | hadj
        · exact hp21 ⟨v, hW2 hvW⟩ ⟨u, hW1 huW⟩ hvW huW _ (by omega) (by omega) (by omega)
        · by_cases hle : m ≤ k - 2
          · exact hp21 ⟨v, hW2 hvW⟩ ⟨u, hW1 huW⟩ hvW huW _ (by omega) (by omega) (by omega)
          · have h1m : 2 * (k - 1 - m) + 1 = 1 := by omega
            rw [h1m]
            exact ⟨SimpleGraph.Walk.cons (show (G.induce (S : Set V)).Adj ⟨v, hW2 hvW⟩ ⟨u, hW1 huW⟩ from hadj.symm) SimpleGraph.Walk.nil,
                   SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [(G.ne_of_adj hadj).symm]), rfl⟩
      refine ⟨fun heq => ?_, fun heq => ?_⟩
      · have hmeq : z2 = z1 + ⟨m, by omega⟩ := (add_sub_cancel z1 z2).symm.trans (by congr 1; exact Fin.ext heq)
        have hdbl_eq : dbl z1 = dbl z2 + ⟨L - 2 * m, by omega⟩ := by
          have h' : dbl z2 = dbl z1 + ⟨2 * m, h2m⟩ := by rw [hmeq]; exact doubling_add_mk z1 m h2m
          rw [h', add_assoc]
          have h0 : (⟨2 * m, h2m⟩ : Fin L) + ⟨L - 2 * m, by omega⟩ = 0 := by
            apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]; rw [show 2 * m + (L - 2 * m) = L by omega, Nat.mod_self]
          rw [h0, add_zero]
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath21 hdbl_eq h2 h1)
      · have hmeq : z1 = z2 + ⟨m, by omega⟩ := (add_sub_cancel z2 z1).symm.trans (by congr 1; exact Fin.ext heq)
        have hdbl_eq : dbl z2 = dbl z1 + ⟨L - 2 * m, by omega⟩ := by
          have h' : dbl z1 = dbl z2 + ⟨2 * m, h2m⟩ := by rw [hmeq]; exact doubling_add_mk z2 m h2m
          rw [h', add_assoc]
          have h0 : (⟨2 * m, h2m⟩ : Fin L) + ⟨L - 2 * m, by omega⟩ = 0 := by
            apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]; rw [show 2 * m + (L - 2 * m) = L by omega, Nat.mod_self]
          rw [h0, add_zero]
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath12 hdbl_eq h1 h2)
    have hrev : (z2 - z1).val ≠ 0 → (z1 - z2).val = L - (z2 - z1).val := fun hne => by
      have h1' : (z2 - z1) + (z1 - z2) = 0 := by abel
      have h2' := congrArg Fin.val h1'; rw [Fin.val_add] at h2'; simp only [Fin.val_zero] at h2'
      have := (z2 - z1).isLt; have := (z1 - z2).isLt
      by_cases hlt' : (z2 - z1).val + (z1 - z2).val < L
      · rw [Nat.mod_eq_of_lt hlt'] at h2'; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2'; omega
    refine ⟨?_, fun hadj => ?_⟩
    · by_cases h0 : (z2 - z1).val = 0
      · exact Or.inl h0
      · right; have hr := hrev h0; have hlt := (z2 - z1).isLt
        by_contra hbad; push Not at hbad
        by_cases hlo : (z2 - z1).val ≤ k - 2
        · exact (hforb_m (z2 - z1).val (by omega) (by omega) (Or.inl hlo)).1 rfl
        · exact (hforb_m (z1 - z2).val (by omega) (by omega) (Or.inl (by omega))).2 rfl
    · by_cases h0 : (z2 - z1).val = 0
      · exact Or.inl h0
      · right; have hr := hrev h0; have hlt := (z2 - z1).isLt
        by_contra hbad; push Not at hbad
        by_cases hlo : (z2 - z1).val ≤ k - 1
        · exact (hforb_m (z2 - z1).val (by omega) hlo (Or.inr hadj)).1 rfl
        · exact (hforb_m (z1 - z2).val (by omega) (by omega) (Or.inr hadj)).2 rfl
  -- Helper for Fin L subtraction: (z - w).val = L - t -> z = w - ⟨t, _⟩!
  have hfin_sub_neg : ∀ (z w : Fin L) (t : ℕ) (ht1 : 1 ≤ t) (htL : t < L), (z - w).val = L - t → z = w - ⟨t, htL⟩ := by
    intro z w t ht1 htL h
    have h1 : (z - w) + ⟨t, htL⟩ = 0 := by
      apply Fin.ext; rw [Fin.val_add, h]; simp only [Fin.val_zero]
      rw [show L - t + t = L by omega, Nat.mod_self]
    have h2 : z - w = -⟨t, htL⟩ := eq_neg_of_add_eq_zero_left h1
    have h3 : z = (z - w) + w := (sub_add_cancel z w).symm
    rw [h3, h2]; abel
  -- Structure of a single side W1 (|W1| >= 6) when opposite side W2 has > 0 edges:
  -- 1. Supp1.card <= 7 ALWAYS.
  -- 2. e1 <= 2 * W1.card ALWAYS.
  -- 3. If W1.card + 4 < e1, then ∃ s, Supp1 ⊆ {s, s+1, s+2, s+3} ∧ 2 <= Supp1.card!
  have hside_struct : ∀ (W1 W2 : Finset V), W1 ⊆ S → W2 ⊆ S → 6 ≤ W1.card →
      (∀ u v : ↑S, u.val ∈ W1 → v.val ∈ W1 → u ≠ v →
        ∀ l, 2 ≤ l → l ≤ 2 * A.card - 2 → l % 2 = 0 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      (∀ u v : ↑S, u.val ∈ W1 → v.val ∈ W2 → ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      (∀ u v : ↑S, u.val ∈ W2 → v.val ∈ W1 → ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      (0 < ∑ v ∈ W2, (Finset.univ.filter (fun x : Fin L => G.Adj v (f x))).card) →
      let e1 := ∑ u ∈ W1, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card
      let Supp1 := (Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW W1 z)
      Supp1.card ≤ 7 ∧ e1 ≤ 2 * W1.card ∧
      (W1.card + 4 < e1 → ∃ s : Fin L, Supp1 ⊆ {s, s + ⟨1, by omega⟩, s + ⟨2, by omega⟩, s + ⟨3, by omega⟩} ∧ 2 ≤ Supp1.card) := by
    intro W1 W2 hW1 hW2 hW1_6 hWp1 hp12 hp21 hpos2 e1 Supp1
    rw [hsum_dbl W2] at hpos2
    obtain ⟨z0, _, hz0pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ z : Fin L, degW W2 z ≠ 0)
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz0pos)
    have hv0W := (Finset.mem_filter.mp hv0).1; have hv0_adj := (Finset.mem_filter.mp hv0).2
    have hSupp_le7 : Supp1.card ≤ 7 := by
      have hsub : Supp1.image (fun z => (z - z0).val) ⊆ insert 0 (Finset.Icc (k - 1) (k + 4)) := by
        intro t ht; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hz).2; omega : 0 < degW W1 z)
        have ha := (hopp_allow W2 W1 hW2 hW1 hp21 hp12 v0 hv0W u (Finset.mem_filter.mp hu).1 z0 z hv0_adj (Finset.mem_filter.mp hu).2).1
        rcases ha with h0 | hI
        · exact h0.symm ▸ Finset.mem_insert_self 0 _
        · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr hI)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun a b hab => sub_left_inj.mp (Fin.ext hab))] at hc
      have h2 := Finset.card_insert_le 0 (Finset.Icc (k - 1) (k + 4)); rw [Nat.card_Icc] at h2; omega
    let Heavy1 := (Finset.univ : Finset (Fin L)).filter (fun z => 2 ≤ degW W1 z)
    have hSupp_near_Heavy : ∀ w ∈ Heavy1, ∀ z ∈ Supp1, (z - w).val ≤ 2 ∨ L - 2 ≤ (z - w).val := by
      intro w hw z hz
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hz).2; omega : 0 < degW W1 z)
      have huW := (Finset.mem_filter.mp hu).1; have hu_adj := (Finset.mem_filter.mp hu).2
      have hgw := (Finset.mem_filter.mp hw).2
      dsimp only [degW] at hgw
      have her_pos : 0 < ((W1.filter (fun v => G.Adj v (f (dbl w)))).erase u).card := by
        by_cases hm : u ∈ W1.filter (fun v => G.Adj v (f (dbl w)))
        · rw [Finset.card_erase_of_mem hm]; omega
        · rw [Finset.erase_eq_of_notMem hm]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp her_pos
      exact hsame_close W1 hW1 hWp1 v (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).1 u huW
        (Finset.mem_erase.mp hv).1 w z (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2 hu_adj
    have he1_eq : e1 = ∑ z ∈ Supp1, degW W1 z := by
      dsimp only [e1]; rw [hsum_dbl W1]
      symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun z _ => ?_); split_ifs <;> omega
    by_cases hH0 : Heavy1.card = 0
    · have hle : e1 ≤ 7 := by
        rw [he1_eq]
        calc ∑ z ∈ Supp1, degW W1 z ≤ ∑ _z ∈ Supp1, 1 := Finset.sum_le_sum (fun z _ => by
              by_contra hgt; have : z ∈ Heavy1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
              rw [Finset.card_eq_zero.mp hH0] at this; exact Finset.notMem_empty _ this)
          _ = Supp1.card := by simp
          _ ≤ 7 := hSupp_le7
      exact ⟨hSupp_le7, by omega, fun hgt => by omega⟩
    · by_cases hH1 : Heavy1.card = 1
      · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hH1
        have hwH : w ∈ Heavy1 := hw ▸ Finset.mem_singleton_self w
        have hSupp_le5 : Supp1.card ≤ 5 := by
          have hsub : Supp1 ⊆ {w - ⟨2, by omega⟩, w - ⟨1, by omega⟩, w, w + ⟨1, by omega⟩, w + ⟨2, by omega⟩} := by
            intro z hz; rcases hSupp_near_Heavy w hwH z hz with hlo | hhi
            · have hcases : (z - w).val = 0 ∨ (z - w).val = 1 ∨ (z - w).val = 2 := by omega
              rcases hcases with h | h | h
              · have : z = w := sub_eq_zero.mp (Fin.ext h); simp [this]
              · have : z = w + ⟨1, by omega⟩ := (add_sub_cancel w z).symm.trans (by congr 1; exact Fin.ext h); simp [this]
              · have : z = w + ⟨2, by omega⟩ := (add_sub_cancel w z).symm.trans (by congr 1; exact Fin.ext h); simp [this]
            · have hlt := (z - w).isLt
              have hcases : (z - w).val = L - 2 ∨ (z - w).val = L - 1 := by omega
              rcases hcases with h | h
              · have := hfin_sub_neg z w 2 (by omega) (by omega) h; simp [this]
              · have := hfin_sub_neg z w 1 (by omega) (by omega) h; simp [this]
          have h5 : ({w - ⟨2, by omega⟩, w - ⟨1, by omega⟩, w, w + ⟨1, by omega⟩, w + ⟨2, by omega⟩} : Finset (Fin L)).card ≤ 5 := by
            have := Finset.card_insert_le (w - ⟨2, by omega⟩) {w - ⟨1, by omega⟩, w, w + ⟨1, by omega⟩, w + ⟨2, by omega⟩}
            have := Finset.card_insert_le (w - ⟨1, by omega⟩) {w, w + ⟨1, by omega⟩, w + ⟨2, by omega⟩}
            have := Finset.card_insert_le w {w + ⟨1, by omega⟩, w + ⟨2, by omega⟩}
            have := Finset.card_le_two (a := w + ⟨1, by omega⟩) (b := w + ⟨2, by omega⟩); omega
          exact le_trans (Finset.card_le_card hsub) h5
        have hle : e1 ≤ W1.card + 4 := by
          rw [he1_eq]
          have hwS : w ∈ Supp1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hwH).2; omega⟩
          rw [← Finset.add_sum_erase _ _ hwS]
          have hdw : degW W1 w ≤ W1.card := Finset.card_filter_le _ _
          have hrest : ∑ z ∈ Supp1.erase w, degW W1 z ≤ (Supp1.erase w).card := by
            calc ∑ z ∈ Supp1.erase w, degW W1 z ≤ ∑ _z ∈ Supp1.erase w, 1 := Finset.sum_le_sum (fun z hz => by
                  have hne := (Finset.mem_erase.mp hz).1
                  by_contra hgt; have : z ∈ Heavy1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
                  rw [hw, Finset.mem_singleton] at this; exact hne this)
              _ = (Supp1.erase w).card := by simp
          rw [Finset.card_erase_of_mem hwS] at hrest
          have hpos : 1 ≤ Supp1.card := Finset.card_pos.mpr ⟨w, hwS⟩
          omega
        exact ⟨hSupp_le7, by omega, fun hgt => by omega⟩
      · obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by omega : 0 < Heavy1.card)
        obtain ⟨w2, hw2'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw1]; omega : 0 < (Heavy1.erase w1).card)
        have hw2ne : w2 ≠ w1 := (Finset.mem_erase.mp hw2').1
        have hw2 : w2 ∈ Heavy1 := (Finset.mem_erase.mp hw2').2
        have hw1S : w1 ∈ Supp1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hw1).2; omega⟩
        have hw2S : w2 ∈ Supp1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hw2).2; omega⟩
        have hSupp_ge2 : 2 ≤ Supp1.card := by
          have := Finset.card_le_card (show ({w1, w2} : Finset (Fin L)) ⊆ Supp1 from fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
          rw [Finset.card_pair hw2ne.symm] at this; exact this
        have hdist12 := hSupp_near_Heavy w1 hw1 w2 hw2S
        have hne0 : (w2 - w1).val ≠ 0 := fun h => hw2ne (sub_eq_zero.mp (Fin.ext h))
        have hfin_add_sub : ∀ (a : Fin L) (t : ℕ) (ht1 : t + 1 < L), (a - ⟨1, by omega⟩) + ⟨t + 1, ht1⟩ = a + ⟨t, by omega⟩ := fun a t ht1 => by
          have h1 : (⟨t + 1, ht1⟩ : Fin L) = ⟨1, by omega⟩ + ⟨t, by omega⟩ := by
            apply Fin.ext; rw [Fin.val_add]; simp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [h1, ← add_assoc, sub_add_cancel]
        have hex_pair : ∃ s : Fin L, Supp1 ⊆ {s, s + ⟨1, by omega⟩, s + ⟨2, by omega⟩, s + ⟨3, by omega⟩} := by
          have hlt12 := (w2 - w1).isLt
          have hcases : (w2 - w1).val = 1 ∨ (w2 - w1).val = 2 ∨ (w2 - w1).val = L - 2 ∨ (w2 - w1).val = L - 1 := by omega
          have h1step : ∀ a b : Fin L, a ∈ Heavy1 → b ∈ Heavy1 → b = a + ⟨1, by omega⟩ →
              Supp1 ⊆ {a - ⟨1, by omega⟩, a, a + ⟨1, by omega⟩, a + ⟨2, by omega⟩} := by
            intro a b ha hb hba z hz
            have hda := hSupp_near_Heavy a ha z hz; have hdb := hSupp_near_Heavy b hb z hz
            have hzb : (z - b).val = ((z - a).val + (L - 1)) % L := by
              have h1 : z - b = (z - a) + ⟨L - 1, by omega⟩ := by
                have h0 : (⟨1, by omega⟩ : Fin L) + ⟨L - 1, by omega⟩ = 0 := by
                  apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]; rw [show 1 + (L - 1) = L by omega, Nat.mod_self]
                rw [hba, sub_add_eq_sub_sub]; apply eq_of_sub_eq_zero
                calc (z - a - ⟨1, by omega⟩) - ((z - a) + ⟨L - 1, by omega⟩) = -((⟨1, by omega⟩ : Fin L) + ⟨L - 1, by omega⟩) := by abel
                  _ = 0 := by rw [h0, neg_zero]
              rw [h1, Fin.val_add]
            have hltza := (z - a).isLt
            have hcasesz : (z - a).val = 0 ∨ (z - a).val = 1 ∨ (z - a).val = 2 ∨ (z - a).val = L - 1 := by
              rcases hda with h1 | h2
              · omega
              · have h12 : (z - a).val = L - 2 ∨ (z - a).val = L - 1 := by omega
                rcases h12 with h | h
                · exfalso; rw [h, show L - 2 + (L - 1) = L + (L - 3) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hzb; omega
                · right; right; right; exact h
            rcases hcasesz with h | h | h | h
            · have : z = a := sub_eq_zero.mp (Fin.ext h); simp [this]
            · have : z = a + ⟨1, by omega⟩ := (add_sub_cancel a z).symm.trans (by congr 1; exact Fin.ext h); simp [this]
            · have : z = a + ⟨2, by omega⟩ := (add_sub_cancel a z).symm.trans (by congr 1; exact Fin.ext h); simp [this]
            · have := hfin_sub_neg z a 1 (by omega) (by omega) h; simp [this]
          have h2step : ∀ a b : Fin L, a ∈ Heavy1 → b ∈ Heavy1 → b = a + ⟨2, by omega⟩ →
              Supp1 ⊆ {a, a + ⟨1, by omega⟩, a + ⟨2, by omega⟩, a + ⟨3, by omega⟩} := by
            intro a b ha hb hba z hz
            have hda := hSupp_near_Heavy a ha z hz; have hdb := hSupp_near_Heavy b hb z hz
            have hzb : (z - b).val = ((z - a).val + (L - 2)) % L := by
              have h1 : z - b = (z - a) + ⟨L - 2, by omega⟩ := by
                have h0 : (⟨2, by omega⟩ : Fin L) + ⟨L - 2, by omega⟩ = 0 := by
                  apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]; rw [show 2 + (L - 2) = L by omega, Nat.mod_self]
                rw [hba, sub_add_eq_sub_sub]; apply eq_of_sub_eq_zero
                calc (z - a - ⟨2, by omega⟩) - ((z - a) + ⟨L - 2, by omega⟩) = -((⟨2, by omega⟩ : Fin L) + ⟨L - 2, by omega⟩) := by abel
                  _ = 0 := by rw [h0, neg_zero]
              rw [h1, Fin.val_add]
            have hltza := (z - a).isLt
            have hcasesz : (z - a).val = 0 ∨ (z - a).val = 1 ∨ (z - a).val = 2 := by
              rcases hda with h1 | h2
              · omega
              · exfalso
                have h12 : (z - a).val = L - 2 ∨ (z - a).val = L - 1 := by omega
                rcases h12 with h | h
                · rw [h, show L - 2 + (L - 2) = L + (L - 4) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hzb; omega
                · rw [h, show L - 1 + (L - 2) = L + (L - 3) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hzb; omega
            rcases hcasesz with h | h | h
            · have : z = a := sub_eq_zero.mp (Fin.ext h); simp [this]
            · have : z = a + ⟨1, by omega⟩ := (add_sub_cancel a z).symm.trans (by congr 1; exact Fin.ext h); simp [this]
            · have : z = a + ⟨2, by omega⟩ := (add_sub_cancel a z).symm.trans (by congr 1; exact Fin.ext h); simp [this]
          rcases hcases with h | h | h | h
          · refine ⟨w1 - ⟨1, by omega⟩, ?_⟩
            have hsub := h1step w1 w2 hw1 hw2 ((add_sub_cancel w1 w2).symm.trans (by congr 1; exact Fin.ext h))
            intro z hz; have hz' := hsub hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
            rcases hz' with rfl | rfl | rfl | rfl
            · left; rfl
            · right; left; rw [sub_add_cancel]
            · right; right; left; exact (hfin_add_sub w1 1 (by omega)).symm
            · right; right; right; exact (hfin_add_sub w1 2 (by omega)).symm
          · exact ⟨w1, h2step w1 w2 hw1 hw2 ((add_sub_cancel w1 w2).symm.trans (by congr 1; exact Fin.ext h))⟩
          · have h12 : w1 = w2 + ⟨2, by omega⟩ := by
              have h' : w1 - w2 = ⟨2, by omega⟩ := by
                have hsum : (w2 - w1) + (w1 - w2) = 0 := by abel
                have hv := congrArg Fin.val hsum; rw [Fin.val_add, h] at hv; simp only [Fin.val_zero] at hv
                have := (w1 - w2).isLt; apply Fin.ext; dsimp only
                by_cases hlt' : L - 2 + (w1 - w2).val < L
                · rw [Nat.mod_eq_of_lt hlt'] at hv; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
              exact (add_sub_cancel w2 w1).symm.trans (by rw [h'])
            exact ⟨w2, h2step w2 w1 hw2 hw1 h12⟩
          · have h12 : w1 = w2 + ⟨1, by omega⟩ := by
              have h' : w1 - w2 = ⟨1, by omega⟩ := by
                have hsum : (w2 - w1) + (w1 - w2) = 0 := by abel
                have hv := congrArg Fin.val hsum; rw [Fin.val_add, h] at hv; simp only [Fin.val_zero] at hv
                have := (w1 - w2).isLt; apply Fin.ext; dsimp only
                by_cases hlt' : L - 1 + (w1 - w2).val < L
                · rw [Nat.mod_eq_of_lt hlt'] at hv; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
              exact (add_sub_cancel w2 w1).symm.trans (by rw [h'])
            refine ⟨w2 - ⟨1, by omega⟩, ?_⟩
            have hsub := h1step w2 w1 hw2 hw1 h12
            intro z hz; have hz' := hsub hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
            rcases hz' with rfl | rfl | rfl | rfl
            · left; rfl
            · right; left; rw [sub_add_cancel]
            · right; right; left; exact (hfin_add_sub w2 1 (by omega)).symm
            · right; right; right; exact (hfin_add_sub w2 2 (by omega)).symm
        obtain ⟨s, hSsub⟩ := hex_pair
        have hle2W : e1 ≤ 2 * W1.card := by
          rw [he1_eq]
          let Q4 : Finset (Fin L) := {s, s + ⟨1, by omega⟩, s + ⟨2, by omega⟩, s + ⟨3, by omega⟩}
          have h1 : ∑ z ∈ Supp1, degW W1 z ≤ ∑ z ∈ Q4, degW W1 z := Finset.sum_le_sum_of_subset hSsub
          have hne : ∀ (a b : ℕ) (ha : a < 4) (hb : b < 4), a ≠ b → s + ⟨a, by omega⟩ ≠ s + ⟨b, by omega⟩ := fun a b ha hb hne heq => by
            have := congrArg Fin.val (add_left_cancel heq); dsimp only at this; exact hne this
          have hQ4sum : ∑ z ∈ Q4, degW W1 z = degW W1 s + degW W1 (s + ⟨1, by omega⟩) + degW W1 (s + ⟨2, by omega⟩) + degW W1 (s + ⟨3, by omega⟩) := by
            have hs0 : s = s + ⟨0, by omega⟩ := by apply Fin.ext; simp
            rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
            · omega
            · simp only [Finset.mem_singleton]; exact hne 2 3 (by omega) (by omega) (by omega)
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hne 1 2 (by omega) (by omega) (by omega), hne 1 3 (by omega) (by omega) (by omega)⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hne 0 1 (by omega) (by omega) (by omega) (hs0.symm.trans h),
                     fun h => hne 0 2 (by omega) (by omega) (by omega) (hs0.symm.trans h),
                     fun h => hne 0 3 (by omega) (by omega) (by omega) (hs0.symm.trans h)⟩
          have hd0 := hdisj2 W1 hW1 s
          have hd1 := hdisj2 W1 hW1 (s + ⟨1, by omega⟩)
          have h13 : (s + ⟨1, by omega⟩) + ⟨2, by omega⟩ = s + ⟨3, by omega⟩ := by
            rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
          rw [h13] at hd1; omega
        exact ⟨hSupp_le7, hle2W, fun _ => ⟨s, hSsub, hSupp_ge2⟩⟩
  have hstA := hside_struct A B Finset.subset_union_left Finset.subset_union_right (by omega) hpaths.1 hpaths.2.2.1 hpaths.2.2.2 hBpos
  have hstB := hside_struct B A Finset.subset_union_right Finset.subset_union_left (by omega) hpaths.2.1 hpaths.2.2.2 hpaths.2.2.1 hApos
  exact ⟨hdisj2, hopp_allow, hstA, hstB⟩

private lemma asym_dfly_dp2_turan2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 5 ≤ k)
    {f : Fin (2 * k + 3) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 3), G.Adj (f i) (f (i + 1)))
    (S W : Finset V) (s0 : Fin (2 * k + 3)) (hi : ℕ)
    (hWS : W ⊆ S) (hW2 : W.card + 2 = hi)
    (hWind : ∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj x y)
    (hWsub : (Finset.univ.filter (fun z : Fin (2 * k + 3) => 1 ≤ (W.filter (fun u => G.Adj u (f (z + z)))).card)) ⊆
      {s0, s0 + ⟨1, by omega⟩})
    (hR_indep : ∀ I : Finset (Fin (2 * k + 3)),
      I ⊆ Finset.univ \ (Finset.univ.filter (fun z : Fin (2 * k + 3) => 1 ≤ (W.filter (fun u => G.Adj u (f (z + z)))).card)) →
      (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj (f (a + a)) (f (b + b))) → W.card + I.card ≤ hi)
    (hk567 : (k = 5 ∧ (G.induce ((Finset.univ.image f : Finset V) : Set V)).edgeFinset.card ≤ 26) ∨
             (k = 6 ∧ (G.induce ((Finset.univ.image f : Finset V) : Set V)).edgeFinset.card ≤ 39) ∨
             (k = 7 ∧ (G.induce ((Finset.univ.image f : Finset V) : Set V)).edgeFinset.card ≤ 52)) : False := by
  let L := 2 * k + 3
  have hLdef : L = 2 * k + 3 := rfl
  have : NeZero L := ⟨by omega⟩
  have hLodd : Odd L := ⟨k + 1, by omega⟩
  let Oset : Finset V := Finset.univ.image f
  let eO := (G.induce (Oset : Set V)).edgeFinset.card
  let dbl : Fin L → Fin L := fun z => z + z
  have hdbl_bij : Function.Bijective dbl := doubling_bijective hLodd
  let degW : Finset V → Fin L → ℕ := fun W z => (W.filter (fun u => G.Adj u (f (dbl z)))).card
  let P2 : Finset (Fin L) := {s0, s0 + ⟨1, by omega⟩}
  let R : Finset (Fin L) := Finset.univ \ P2
  have hs0_ne : s0 ≠ s0 + ⟨1, by omega⟩ := fun h => by
    have h0 : (⟨1, by omega⟩ : Fin L) = 0 := (add_left_cancel (by simpa using h : s0 + 0 = s0 + ⟨1, by omega⟩)).symm
    have := congrArg Fin.val h0; simp at this
  have hP2c : P2.card = 2 := Finset.card_pair hs0_ne
  have hRcard : R.card = 2 * k + 1 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P2)
    rw [Finset.card_univ, Fintype.card_fin, hP2c] at this
    change R.card + 2 = L at this; omega
  have hR_sub_comp : R ⊆ Finset.univ \ (Finset.univ.filter (fun z : Fin L => 1 ≤ degW W z)) :=
    Finset.sdiff_subset_sdiff (le_refl _) hWsub
  let degR : Fin L → ℕ := fun a => (R.filter (fun b => G.Adj (f (dbl a)) (f (dbl b)))).card
  obtain ⟨a0, ha0R, ha0_min⟩ := Finset.exists_min_image R degR (Finset.card_pos.mp (by omega))
  let d := degR a0
  have hd_le : d ≤ 2 * k := by
    have := Finset.card_le_card (show R.filter (fun b => G.Adj (f (dbl a0)) (f (dbl b))) ⊆ R.erase a0 from
      fun b hb => Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl _ (h ▸ (Finset.mem_filter.mp hb).2), (Finset.mem_filter.mp hb).1⟩)
    rw [Finset.card_erase_of_mem ha0R, hRcard] at this; exact this
  let M : Finset (Fin L) := (R.erase a0).filter (fun b => ¬ G.Adj (f (dbl a0)) (f (dbl b)))
  have hM_card : M.card = 2 * k - d := by
    have hsp := Finset.card_filter_add_card_filter_not (s := R.erase a0) (p := fun b => G.Adj (f (dbl a0)) (f (dbl b)))
    have heq_nb : ((R.erase a0).filter (fun b => G.Adj (f (dbl a0)) (f (dbl b)))).card = d := by
      dsimp only [d, degR]; congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hb⟩, hadj⟩ => ⟨hb, hadj⟩, fun ⟨hb, hadj⟩ => ⟨⟨fun h => G.loopless.irrefl _ (h ▸ hadj), hb⟩, hadj⟩⟩
    rw [Finset.card_erase_of_mem ha0R, hRcard, heq_nb] at hsp
    change d + M.card = 2 * k at hsp; omega
  have hM_clique : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → G.Adj (f (dbl x)) (f (dbl y)) := fun x hx y hy hxy => by
    by_contra hnadj
    have hxR := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2; have hxne := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1; have hxna := (Finset.mem_filter.mp hx).2
    have hyR := (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).2; have hyne := (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1; have hyna := (Finset.mem_filter.mp hy).2
    let T3 : Finset (Fin L) := {a0, x, y}
    have hT3c : T3.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hxne.symm, hyne.symm⟩
    have hT3ind := hR_indep T3 (fun z hz => hR_sub_comp (by
      simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)) (fun u hu v hv hadj => by
      simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hxna hadj
      · exact hyna hadj
      · exact hxna hadj.symm
      · exact G.loopless.irrefl _ hadj
      · exact hnadj hadj
      · exact hyna hadj.symm
      · exact hnadj hadj.symm
      · exact G.loopless.irrefl _ hadj)
    omega
  have hM_deg : ∀ x ∈ M, 2 * k - 1 - d ≤ degR x := fun x hx => by
    have hsub : M.erase x ⊆ R.filter (fun b => G.Adj (f (dbl x)) (f (dbl b))) := fun y hy =>
      Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).1).2,
        hM_clique x hx y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1.symm⟩
    have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hx, hM_card] at hc
    change 2 * k - 1 - d ≤ (R.filter _).card; omega
  have hM_sub : M ⊆ R := fun x hx => (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2
  have hsumR_ge : (d + 1) * d + (2 * k - d) * (2 * k - 1 - d) ≤ ∑ a ∈ R, degR a := by
    have hsp := (Finset.sum_sdiff hM_sub (f := degR)).symm
    have h1 : (2 * k - d) * (2 * k - 1 - d) ≤ ∑ x ∈ M, degR x := by
      calc (2 * k - d) * (2 * k - 1 - d) = M.card * (2 * k - 1 - d) := by rw [hM_card]
        _ = ∑ _x ∈ M, (2 * k - 1 - d) := by simp
        _ ≤ ∑ x ∈ M, degR x := Finset.sum_le_sum hM_deg
    have h2 : (d + 1) * d ≤ ∑ x ∈ R \ M, degR x := by
      have hRc : (R \ M).card = d + 1 := by have := Finset.card_sdiff_add_card_eq_card hM_sub; rw [hRcard, hM_card] at this; omega
      calc (d + 1) * d = (R \ M).card * d := by rw [hRc]
        _ = ∑ _x ∈ R \ M, d := by simp
        _ ≤ ∑ x ∈ R \ M, degR x := Finset.sum_le_sum (fun x hx => ha0_min x (Finset.mem_sdiff.mp hx).1)
    omega
  -- Add 4 cycle edges between P2 and R (contributing +8 to sum of degrees in O!):
  let H := G.induce (Oset : Set V)
  have hsumO := H.sum_degrees_eq_twice_card_edges
  have hHdeg_sum : (∑ a ∈ R, degR a) + 8 ≤ ∑ x : ↑Oset, H.degree x := by
    have hbij_O : ∑ x : ↑Oset, H.degree x = ∑ z : Fin L, H.degree ⟨f (dbl z), Finset.mem_image.mpr ⟨dbl z, Finset.mem_univ _, rfl⟩⟩ := by
      symm; refine Finset.sum_bij (fun z _ => ⟨f (dbl z), Finset.mem_image.mpr ⟨dbl z, Finset.mem_univ _, rfl⟩⟩)
        (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => hdbl_bij.1 (hfinj (congrArg Subtype.val h)))
        (fun x _ => by obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.2; obtain ⟨z, rfl⟩ := hdbl_bij.2 i; exact ⟨z, Finset.mem_univ _, Subtype.ext hi⟩)
        (fun _ _ => rfl)
    rw [hbij_O]
    have hpart := (Finset.sum_sdiff (Finset.subset_univ P2) (f := fun z : Fin L => H.degree ⟨f (dbl z), Finset.mem_image.mpr ⟨dbl z, Finset.mem_univ _, rfl⟩⟩)).symm
    rw [hpart]
    have hcyc_in_R : ∀ z ∈ P2, ∃ c1 c2 : Fin L, c1 ≠ c2 ∧ c1 ∈ R ∧ c2 ∈ R ∧
        G.Adj (f (dbl z)) (f (dbl c1)) ∧ G.Adj (f (dbl z)) (f (dbl c2)) := by
      intro z hz
      obtain ⟨c1, hc1⟩ := hdbl_bij.2 (dbl z + 1)
      obtain ⟨c2, hc2⟩ := hdbl_bij.2 (dbl z - 1)
      have hne12 : c1 ≠ c2 := fun h => by
        have h1 : dbl z + 1 = dbl z - 1 := by rw [← hc1, h, hc2]
        have h2 : (1 : Fin L) + 1 = 0 := by
          have : (dbl z + 1) - (dbl z - 1) = 0 := sub_eq_zero.mpr h1
          have : (1 : Fin L) + 1 = (dbl z + 1) - (dbl z - 1) := by abel
          omega
        have hv := congrArg Fin.val h2; rw [Fin.val_add] at hv; simp only [Fin.val_zero, Fin.val_one'] at hv
        rw [Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega : 1 + 1 < L)] at hv; omega
      have hnotP2 : ∀ w : Fin L, dbl w = dbl z + 1 ∨ dbl w = dbl z - 1 → w ∉ P2 := fun w hw hmem => by
        simp only [P2, Finset.mem_insert, Finset.mem_singleton] at hz hmem
        have hstep : dbl (s0 + ⟨1, by omega⟩) = dbl s0 + ⟨2, by omega⟩ := doubling_add_mk s0 1 (by omega)
        have hdbl_diff : (dbl w - dbl z).val = 0 ∨ (dbl w - dbl z).val = 2 ∨ (dbl w - dbl z).val = L - 2 := by
          rcases hz with hz0 | hz1 <;> rcases hmem with hm0 | hm1
          · rw [hz0, hm0]; left; simp
          · rw [hz0, hm1, hstep, add_sub_cancel_left]; right; left; rfl
          · rw [hz1, hm0, hstep]; right; right
            have hsub : dbl s0 - (dbl s0 + ⟨2, by omega⟩) = -(⟨2, by omega⟩ : Fin L) := by abel
            have hneg2 : -(⟨2, by omega⟩ : Fin L) = ⟨L - 2, by omega⟩ := neg_eq_iff_add_eq_zero.mpr (by
              apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]; rw [show (2 : ℕ) + (L - 2) = L by omega, Nat.mod_self])
            rw [hsub, hneg2]
          · rw [hz1, hm1]; left; simp
        rcases hw with h | h <;> rw [h] at hdbl_diff
        · have h1v : (dbl z + 1 - dbl z).val = 1 := by
            rw [add_sub_cancel_left, Fin.val_one']; exact Nat.mod_eq_of_lt (by omega : 1 < L)
          rw [h1v] at hdbl_diff; omega
        · have hm1v : (dbl z - 1 - dbl z).val = L - 1 := by
            have hsub : dbl z - 1 - dbl z = -(1 : Fin L) := by abel
            have hneg1 : -(1 : Fin L) = ⟨L - 1, by omega⟩ := neg_eq_iff_add_eq_zero.mpr (by
              apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero, Fin.val_one']
              rw [Nat.mod_eq_of_lt (by omega : 1 < L), show (1 : ℕ) + (L - 1) = L by omega, Nat.mod_self])
            rw [hsub, hneg1]
          rw [hm1v] at hdbl_diff; omega
      have ha2 : G.Adj (f (dbl z)) (f (dbl c2)) := by
        rw [hc2]; have h := hcyc (dbl z - 1); rw [sub_add_cancel] at h; exact h.symm
      exact ⟨c1, c2, hne12, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotP2 c1 (Or.inl hc1)⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotP2 c2 (Or.inr hc2)⟩, by rw [hc1]; exact hcyc (dbl z), ha2⟩
    have hP2_deg : 4 ≤ ∑ z ∈ P2, H.degree ⟨f (dbl z), Finset.mem_image.mpr ⟨dbl z, Finset.mem_univ _, rfl⟩⟩ := by
      rw [Finset.sum_pair hs0_ne]
      have h2 : ∀ z ∈ P2, 2 ≤ H.degree ⟨f (dbl z), Finset.mem_image.mpr ⟨dbl z, Finset.mem_univ _, rfl⟩⟩ := fun z hz => by
        obtain ⟨c1, c2, hne, _, _, ha1, ha2⟩ := hcyc_in_R z hz
        rw [← H.card_neighborFinset_eq_degree]
        have hsub : ({⟨f (dbl c1), Finset.mem_image.mpr ⟨dbl c1, Finset.mem_univ _, rfl⟩⟩,
                     ⟨f (dbl c2), Finset.mem_image.mpr ⟨dbl c2, Finset.mem_univ _, rfl⟩⟩} : Finset ↑Oset) ⊆
                     H.neighborFinset ⟨f (dbl z), Finset.mem_image.mpr ⟨dbl z, Finset.mem_univ _, rfl⟩⟩ := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> simp [SimpleGraph.mem_neighborFinset, H, ha1, ha2]
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair (fun h => hne (hdbl_bij.1 (hfinj (congrArg Subtype.val h))))] at hc; exact hc
      have := h2 s0 (Finset.mem_insert_self _ _); have := h2 (s0 + ⟨1, by omega⟩) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)); omega
    have hR_deg : (∑ a ∈ R, degR a) + 4 ≤ ∑ a ∈ R, H.degree ⟨f (dbl a), Finset.mem_image.mpr ⟨dbl a, Finset.mem_univ _, rfl⟩⟩ := by
      have hper : ∀ a ∈ R, degR a + (P2.filter (fun p => G.Adj (f (dbl a)) (f (dbl p)))).card ≤
          H.degree ⟨f (dbl a), Finset.mem_image.mpr ⟨dbl a, Finset.mem_univ _, rfl⟩⟩ := fun a _ => by
        rw [← H.card_neighborFinset_eq_degree]
        let N1 := R.filter (fun b => G.Adj (f (dbl a)) (f (dbl b)))
        let N2 := P2.filter (fun p => G.Adj (f (dbl a)) (f (dbl p)))
        have hdisjN : Disjoint N1 N2 := Finset.disjoint_left.mpr (fun z h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1)
        calc degR a + N2.card = (N1 ∪ N2).card := (Finset.card_union_of_disjoint hdisjN).symm
          _ ≤ (H.neighborFinset _).card := by
            refine Finset.card_le_card_of_injOn (fun b => ⟨f (dbl b), Finset.mem_image.mpr ⟨dbl b, Finset.mem_univ _, rfl⟩⟩) ?_ ?_
            · intro b hb; simp only [Finset.mem_coe, Finset.mem_union, N1, N2, Finset.mem_filter] at hb
              simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, H]
              rcases hb with ⟨_, hadj⟩ | ⟨_, hadj⟩ <;> exact hadj
            · intro b1 _ b2 _ h; exact hdbl_bij.1 (hfinj (congrArg Subtype.val h))
      have hcross : 4 ≤ ∑ a ∈ R, (P2.filter (fun p => G.Adj (f (dbl a)) (f (dbl p)))).card := by
        have hswap : ∑ a ∈ R, (P2.filter (fun p => G.Adj (f (dbl a)) (f (dbl p)))).card =
            ∑ p ∈ P2, (R.filter (fun a => G.Adj (f (dbl p)) (f (dbl a)))).card := by
          simp only [Finset.card_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun a _ => by simp [G.adj_comm]))
        rw [hswap, Finset.sum_pair hs0_ne]
        have h2 : ∀ p ∈ P2, 2 ≤ (R.filter (fun a => G.Adj (f (dbl p)) (f (dbl a)))).card := fun p hp => by
          obtain ⟨c1, c2, hne, hr1, hr2, ha1, ha2⟩ := hcyc_in_R p hp
          have hsub : ({c1, c2} : Finset (Fin L)) ⊆ R.filter (fun a => G.Adj (f (dbl p)) (f (dbl a))) := fun y hy => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
          have := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at this
        have := h2 s0 (Finset.mem_insert_self _ _); have := h2 (s0 + ⟨1, by omega⟩) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)); omega
      have hsum_le := Finset.sum_le_sum hper; rw [Finset.sum_add_distrib] at hsum_le; omega
    change (∑ a ∈ R, degR a) + 4 ≤ ∑ x ∈ Finset.univ \ P2, H.degree ⟨f (dbl x), Finset.mem_image.mpr ⟨dbl x, Finset.mem_univ _, rfl⟩⟩ at hR_deg
    omega
  change ∑ x : ↑Oset, H.degree x = 2 * eO at hsumO
  change (k = 5 ∧ eO ≤ 26) ∨ (k = 6 ∧ eO ≤ 39) ∨ (k = 7 ∧ eO ≤ 52) at hk567
  rcases hk567 with ⟨rfl, he26⟩ | ⟨rfl, he39⟩ | ⟨rfl, he52⟩ <;> interval_cases d <;> omega

private lemma asym_dfly_dp2_h32_kill {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 5 ≤ k)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 3) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 3), G.Adj (f i) (f (i + 1)))
    (S W1 W2 : Finset V) (hdisjO : ∀ u ∈ S, ∀ i : Fin (2 * k + 3), u ≠ f i)
    (hW1 : W1 ⊆ S) (hW2 : W2 ⊆ S)
    (hopp : ∀ u ∈ W1, ∀ v ∈ W2, ∀ z1 z2 : Fin (2 * k + 3),
      G.Adj u (f (z1 + z1)) → G.Adj v (f (z2 + z2)) →
      G.Adj u v → (z2 - z1).val = 0 ∨ (k ≤ (z2 - z1).val ∧ (z2 - z1).val ≤ k + 3))
    (s1 s2 : Fin (2 * k + 3)) (m1 M1 m2 M2 : ℕ)
    (hm1 : m1 < 4) (hM1 : M1 < 4) (hm2 : m2 < 4) (hM2 : M2 < 4) (hd1 : M1 - m1 = 3) (hd2 : M2 - m2 = 2)
    (hpos_m1 : 1 ≤ (W1.filter (fun u => G.Adj u (f ((s1 + ⟨m1, by omega⟩) + (s1 + ⟨m1, by omega⟩))))).card)
    (hpos_M1 : 1 ≤ (W1.filter (fun u => G.Adj u (f ((s1 + ⟨M1, by omega⟩) + (s1 + ⟨M1, by omega⟩))))).card)
    (hlo_eq : ((s2 + ⟨m2, by omega⟩) - (s1 + ⟨M1, by omega⟩)).val = k - 1)
    (hhi_eq : ((s2 + ⟨M2, by omega⟩) - (s1 + ⟨m1, by omega⟩)).val = k + 4)
    (hW2sub : (Finset.univ.filter (fun z : Fin (2 * k + 3) => 1 ≤ (W2.filter (fun u => G.Adj u (f (z + z)))).card)) ⊆
      {s2 + ⟨m2, by omega⟩, s2 + ⟨m2 + 1, by omega⟩, s2 + ⟨M2, by omega⟩}) :
    (∑ u ∈ W1, (W2.filter (G.Adj u)).card) + ∑ v ∈ W2, (Finset.univ.filter (fun x : Fin (2 * k + 3) => G.Adj v (f x))).card ≤
      W1.card * W2.card + W2.card := by
  let L := 2 * k + 3
  have hLdef : L = 2 * k + 3 := rfl
  have : NeZero L := ⟨by omega⟩
  have hLodd : Odd L := ⟨k + 1, by omega⟩
  let dbl : Fin L → Fin L := fun z => z + z
  have hdbl_bij : Function.Bijective dbl := doubling_bijective hLodd
  let degW : Finset V → Fin L → ℕ := fun W z => (W.filter (fun u => G.Adj u (f (dbl z)))).card
  have hsum_dbl : ∀ W : Finset V, ∑ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card = ∑ z : Fin L, degW W z := by
    intro W
    have h1 : ∀ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card =
        (Finset.univ.filter (fun z : Fin L => G.Adj u (f (dbl z)))).card := fun u _ => by
      symm; refine Finset.card_bij (fun z _ => dbl z)
        (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
        (fun _ _ _ _ h => hdbl_bij.1 h)
        (fun x hx => by obtain ⟨z, rfl⟩ := hdbl_bij.2 x; exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
    rw [Finset.sum_congr rfl h1]; simp only [degW, Finset.card_filter]; exact Finset.sum_comm
  have hpm1' : 1 ≤ degW W1 (s1 + ⟨m1, by omega⟩) := hpos_m1
  have hpM1' : 1 ≤ degW W1 (s1 + ⟨M1, by omega⟩) := hpos_M1
  have hW2sub' : (Finset.univ.filter (fun z : Fin L => 1 ≤ degW W2 z)) ⊆ {s2 + ⟨m2, by omega⟩, s2 + ⟨m2 + 1, by omega⟩, s2 + ⟨M2, by omega⟩} := hW2sub
  obtain ⟨uM, huM⟩ := Finset.card_pos.mp (by omega : 0 < degW W1 (s1 + ⟨M1, by omega⟩))
  obtain ⟨um, hum⟩ := Finset.card_pos.mp (by omega : 0 < degW W1 (s1 + ⟨m1, by omega⟩))
  have huMW := (Finset.mem_filter.mp huM).1; have huM_adj := (Finset.mem_filter.mp huM).2
  have humW := (Finset.mem_filter.mp hum).1; have hum_adj := (Finset.mem_filter.mp hum).2
  let Nlo := W2.filter (fun v => G.Adj v (f (dbl (s2 + ⟨m2, by omega⟩))))
  let Nhi := W2.filter (fun v => G.Adj v (f (dbl (s2 + ⟨M2, by omega⟩))))
  -- No edge from uM to Nlo, and no edge from um to Nhi!
  have hno_lo : ∀ v ∈ Nlo, ¬ G.Adj uM v := fun v hv hadj => by
    have h := hopp uM huMW v (Finset.mem_filter.mp hv).1 _ _ huM_adj (Finset.mem_filter.mp hv).2 hadj
    rw [hlo_eq] at h; omega
  have hno_hi : ∀ v ∈ Nhi, ¬ G.Adj um v := fun v hv hadj => by
    have h := hopp um humW v (Finset.mem_filter.mp hv).1 _ _ hum_adj (Finset.mem_filter.mp hv).2 hadj
    rw [hhi_eq] at h; omega
  have hNdisj : Disjoint Nlo Nhi := Finset.disjoint_left.mpr (fun v hv1 hv2 => by
    have h1 := (Finset.mem_filter.mp hv1).2; have h2 := (Finset.mem_filter.mp hv2).2
    have hstep : s2 + ⟨M2, by omega⟩ = (s2 + ⟨m2, by omega⟩) + ⟨2, by omega⟩ := by
      rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; simp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hstep] at h2
    have hd4 : dbl ((s2 + ⟨m2, by omega⟩) + ⟨2, by omega⟩) = dbl (s2 + ⟨m2, by omega⟩) + ⟨4, by omega⟩ :=
      doubling_add_mk (s2 + ⟨m2, by omega⟩) 2 (by omega)
    rw [hd4] at h2
    exact single_no_gap_d2 (k := k) (d := 2) (by omega) (by omega) hno hfinj hcyc (hdisjO v (hW2 (Finset.mem_filter.mp hv1).1)) h1 h2)
  -- Count missing edges in W1 × W2:
  have he12_le : ∑ u ∈ W1, (W2.filter (G.Adj u)).card + Nlo.card + Nhi.card ≤ W1.card * W2.card := by
    have heq_prod : ∑ u ∈ W1, (W2.filter (G.Adj u)).card = ((W1 ×ˢ W2).filter (fun p => G.Adj p.1 p.2)).card := by
      rw [Finset.card_filter, Finset.sum_product]; refine Finset.sum_congr rfl (fun u _ => by rw [Finset.card_filter])
    rw [heq_prod]
    let Bad1 := Nlo.image (fun v => (uM, v)); let Bad2 := Nhi.image (fun v => (um, v))
    have hBdisj : Disjoint Bad1 Bad2 := Finset.disjoint_left.mpr (fun p hp1 hp2 => by
      obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.mp hp1; obtain ⟨v2, hv2, h2e⟩ := Finset.mem_image.mp hp2
      have hv21 : v2 = v1 := congrArg Prod.snd h2e
      exact Finset.disjoint_left.mp hNdisj hv1 (hv21 ▸ hv2))
    have hBadSub : Bad1 ∪ Bad2 ⊆ (W1 ×ˢ W2) \ ((W1 ×ˢ W2).filter (fun p => G.Adj p.1 p.2)) := fun p hp => by
      rcases Finset.mem_union.mp hp with h1 | h2
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h1
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨huMW, (Finset.mem_filter.mp hv).1⟩, fun hf => hno_lo v hv (Finset.mem_filter.mp hf).2⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨humW, (Finset.mem_filter.mp hv).1⟩, fun hf => hno_hi v hv (Finset.mem_filter.mp hf).2⟩
    have hB1c : Bad1.card = Nlo.card := Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    have hB2c : Bad2.card = Nhi.card := Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    have hc := Finset.card_le_card hBadSub
    rw [Finset.card_union_of_disjoint hBdisj, hB1c, hB2c] at hc
    have hsd := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun p : V × V => G.Adj p.1 p.2) (W1 ×ˢ W2))
    rw [Finset.card_product] at hsd; omega
  have he2_le : ∑ v ∈ W2, (Finset.univ.filter (fun x : Fin L => G.Adj v (f x))).card ≤ W2.card + Nlo.card + Nhi.card := by
    rw [hsum_dbl W2]
    have hfilt : ∑ z : Fin L, degW W2 z = ∑ z ∈ Finset.univ.filter (fun z : Fin L => 1 ≤ degW W2 z), degW W2 z := by
      symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun z _ => ?_); split_ifs <;> omega
    rw [hfilt]
    have h1 := Finset.sum_le_sum_of_subset (f := degW W2) hW2sub'
    have hne : ∀ (a b : ℕ) (ha : a < 4) (hb : b < 4), a ≠ b → s2 + ⟨a, by omega⟩ ≠ s2 + ⟨b, by omega⟩ := fun a b ha hb hne h => by
      have := congrArg Fin.val (add_left_cancel h); dsimp only at this; exact hne this
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at h1
    · have hmid : degW W2 (s2 + ⟨m2 + 1, by omega⟩) ≤ W2.card := Finset.card_filter_le _ _
      have hNlo : degW W2 (s2 + ⟨m2, by omega⟩) = Nlo.card := rfl
      have hNhi : degW W2 (s2 + ⟨M2, by omega⟩) = Nhi.card := rfl
      omega
    · simp only [Finset.mem_singleton]; exact hne (m2 + 1) M2 (by omega) (by omega) (by omega)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne m2 (m2 + 1) (by omega) (by omega) (by omega), hne m2 M2 (by omega) (by omega) (by omega)⟩
  have he2_le' : ∑ v ∈ W2, (Finset.univ.filter (fun x : Fin (2 * k + 3) => G.Adj v (f x))).card ≤ W2.card + Nlo.card + Nhi.card := he2_le
  omega

private lemma asym_dfly_dp2_case22_kill {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 5 ≤ k)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 3) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 3), G.Adj (f i) (f (i + 1)))
    (A B : Finset V) (hdisj : Disjoint A B)
    (hdisjO : ∀ u ∈ A ∪ B, ∀ i : Fin (2 * k + 3), u ≠ f i)
    (hA_lo : k + 1 ≤ A.card) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card)
    (hi : ℕ)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ hi)
    (hBind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hBhi2 : B.card + 2 = hi)
    (x0 y0 : Fin (2 * k + 3))
    (hx0A : 1 ≤ (A.filter (fun u => G.Adj u (f (x0 + x0)))).card)
    (hx1A : 1 ≤ (A.filter (fun u => G.Adj u (f ((x0 + ⟨1, by omega⟩) + (x0 + ⟨1, by omega⟩))))).card)
    (hx2A : 1 ≤ (A.filter (fun u => G.Adj u (f ((x0 + ⟨2, by omega⟩) + (x0 + ⟨2, by omega⟩))))).card)
    (hy0B : 1 ≤ (B.filter (fun u => G.Adj u (f (y0 + y0)))).card)
    (hy1B : 1 ≤ (B.filter (fun u => G.Adj u (f ((y0 + ⟨1, by omega⟩) + (y0 + ⟨1, by omega⟩))))).card)
    (hy2B : 1 ≤ (B.filter (fun u => G.Adj u (f ((y0 + ⟨2, by omega⟩) + (y0 + ⟨2, by omega⟩))))).card)
    (hyx_lo : k + 1 ≤ (y0 - x0).val) (hyx_hi : (y0 - x0).val ≤ k + 2)
    (hAB_diff : ∀ x y : Fin (2 * k + 3),
      1 ≤ (A.filter (fun u => G.Adj u (f (x + x)))).card →
      1 ≤ (B.filter (fun u => G.Adj u (f (y + y)))).card →
      k - 1 ≤ (y - x).val ∧ (y - x).val ≤ k + 4) : False := by
  let L := 2 * k + 3
  have hLdef : L = 2 * k + 3 := rfl
  have : NeZero L := ⟨by omega⟩
  have hLodd : Odd L := ⟨k + 1, by omega⟩
  let S := A ∪ B
  have hpaths := asym_dfly_induce_paths A B hdisj (by omega) hAB hdegA hdegB
  let dbl : Fin L → Fin L := fun z => z + z
  have hdbl_bij : Function.Bijective dbl := doubling_bijective hLodd
  let degW : Finset V → Fin L → ℕ := fun W z => (W.filter (fun u => G.Adj u (f (dbl z)))).card
  let SuppA := (Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW A z)
  let SuppB := (Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW B z)
  have hx0A' : x0 ∈ SuppA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0A⟩
  have hx1A' : x0 + ⟨1, by omega⟩ ∈ SuppA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1A⟩
  have hx2A' : x0 + ⟨2, by omega⟩ ∈ SuppA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2A⟩
  have hy0B' : y0 ∈ SuppB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0B⟩
  have hy1B' : y0 + ⟨1, by omega⟩ ∈ SuppB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1B⟩
  have hy2B' : y0 + ⟨2, by omega⟩ ∈ SuppB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy2B⟩
  have hR_indep : ∀ (W : Finset V), W ⊆ S → (∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj x y) →
      let R : Finset (Fin L) := Finset.univ \ (Finset.univ.filter (fun z : Fin L => 1 ≤ degW W z))
      ∀ I : Finset (Fin L), I ⊆ R → (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj (f (dbl a)) (f (dbl b))) →
      W.card + I.card ≤ hi := by
    intro W hWS hWind R I hIR hIind
    let J := W ∪ I.image (fun z => f (dbl z))
    have hWJ : Disjoint W (I.image (fun z => f (dbl z))) := Finset.disjoint_left.mpr (fun x hxW hxI => by
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hxI; exact hdisjO x (hWS hxW) (dbl z) hz.symm)
    have hIinj : (I.image (fun z => f (dbl z))).card = I.card :=
      Finset.card_image_of_injective _ (fun a b h => hdbl_bij.1 (hfinj h))
    have hJind : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := fun x hx y hy hadj => by
      rcases Finset.mem_union.mp hx with hxW | hxI <;> rcases Finset.mem_union.mp hy with hyW | hyI
      · exact hWind x hxW y hyW hadj
      · obtain ⟨z, hzI, rfl⟩ := Finset.mem_image.mp hyI
        have hznot : ¬ (1 ≤ degW W z) := by have := (Finset.mem_sdiff.mp (hIR hzI)).2; simpa using this
        have hpos : 1 ≤ degW W z := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxW, hadj⟩⟩; omega
      · obtain ⟨z, hzI, rfl⟩ := Finset.mem_image.mp hxI
        have hznot : ¬ (1 ≤ degW W z) := by have := (Finset.mem_sdiff.mp (hIR hzI)).2; simpa using this
        have hpos : 1 ≤ degW W z := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyW, hadj.symm⟩⟩; omega
      · obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hxI; obtain ⟨z2, hz2, rfl⟩ := Finset.mem_image.mp hyI
        exact hIind z1 hz1 z2 hz2 hadj
    have hle := hind J hJind; rw [Finset.card_union_of_disjoint hWJ, hIinj] at hle; exact hle
  have hAB_diff' : ∀ x ∈ SuppA, ∀ y ∈ SuppB, k - 1 ≤ (y - x).val ∧ (y - x).val ≤ k + 4 :=
    fun x hx y hy => hAB_diff x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hno_chord_3 : ∀ (a : Fin L) (b : Fin L) (c2 : Fin L),
      a ∈ SuppA → b ∈ SuppB →
      dbl b ≠ c2 → dbl b ≠ dbl a → c2 ≠ dbl a →
      G.Adj (f (dbl b)) (f c2) → G.Adj (f c2) (f (dbl a)) → False := by
    intro a b c2 ha hb h12 h13 h23 ha12 ha23
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by have := (Finset.mem_filter.mp ha).2; omega : 0 < degW A a)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hb).2; omega : 0 < degW B b)
    have huA := (Finset.mem_filter.mp hu).1; have hvB := (Finset.mem_filter.mp hv).1
    have hp := hpaths.2.2.1 ⟨u, Finset.mem_union_left B huA⟩ ⟨v, Finset.mem_union_right A hvB⟩ huA hvB
      (2 * k - 3) (by omega) (by omega) (by omega)
    exact hno (cycle_of_path_and_3 hk hfinj hdisjO hp h12 h13 h23 (Finset.mem_filter.mp hv).2 ha12 ha23 (Finset.mem_filter.mp hu).2.symm)
  -- Helper: dbl(x0 + t) = p + 2*t where p = dbl x0!
  let p : Fin L := dbl x0
  have hp_add : ∀ (t : ℕ) (ht : t ≤ 2), dbl (x0 + ⟨t, by omega⟩) = p + ⟨2 * t, by omega⟩ := fun t ht => doubling_add_mk x0 t (by omega)
  have hne_p : ∀ (r1 r2 : ℕ) (h1 : r1 < L) (h2 : r2 < L), r1 ≠ r2 → p + ⟨r1, h1⟩ ≠ p + ⟨r2, h2⟩ := fun r1 r2 h1 h2 hne h => by
    have := congrArg Fin.val (add_left_cancel h); dsimp only at this; exact hne this
  have hcyc_step : ∀ (q : Fin L) (r : ℕ) (hr : r + 1 < L), G.Adj (f (q + ⟨r, by omega⟩)) (f (q + ⟨r + 1, hr⟩)) := fun q r hr => by
    have h1 : q + ⟨r + 1, hr⟩ = (q + ⟨r, by omega⟩) + 1 := by
      rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add, Fin.val_one']; simp only
      rw [Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hr]
    rw [h1]; exact hcyc _
  have hd_y0x0 : (y0 - x0).val = k + 1 ∨ (y0 - x0).val = k + 2 := by omega
  have hind3 : ¬ G.Adj (f (dbl x0)) (f (dbl (x0 + ⟨1, by omega⟩))) ∧
               ¬ G.Adj (f (dbl (x0 + ⟨1, by omega⟩))) (f (dbl (x0 + ⟨2, by omega⟩))) ∧
               ¬ G.Adj (f (dbl x0)) (f (dbl (x0 + ⟨2, by omega⟩))) := by
    rcases hd_y0x0 with hyx | hyx
    · -- y0 = x0 + (k + 1) => dbl y0 = p + (2k + 2) = p - 1, dbl (y0 + 1) = p + 1, dbl (y0 + 2) = p + 3!
      have hy_eq : y0 = x0 + ⟨k + 1, by omega⟩ := (add_sub_cancel x0 y0).symm.trans (by congr 1; exact Fin.ext hyx)
      have hdb0 : dbl y0 = p + ⟨L - 1, by omega⟩ := by
        have hyval : y0.val = (x0.val + (k + 1)) % L := by
          have := congrArg Fin.val hy_eq; rwa [Fin.val_add] at this
        apply Fin.ext; dsimp only [dbl, p]; rw [Fin.val_add, Fin.val_add, hyval]
        dsimp only; rw [Nat.mod_add_mod, Nat.add_mod_mod]
        have : x0.val + (k + 1) + (x0.val + (k + 1)) = (x0.val + x0.val) + (L - 1) := by omega
        rw [this, Fin.val_add, Nat.mod_add_mod]
      have hdb1 : dbl (y0 + ⟨1, by omega⟩) = p + ⟨1, by omega⟩ := by
        have hd := doubling_add_mk (L := L) y0 1 (by omega)
        change dbl (y0 + ⟨1, by omega⟩) = dbl y0 + ⟨2, by omega⟩ at hd
        rw [hd, hdb0, add_assoc]; congr 1
        apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show L - 1 + 2 = L + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hdb2 : dbl (y0 + ⟨2, by omega⟩) = p + ⟨3, by omega⟩ := by
        have hd := doubling_add_mk (L := L) y0 2 (by omega)
        change dbl (y0 + ⟨2, by omega⟩) = dbl y0 + ⟨4, by omega⟩ at hd
        rw [hd, hdb0, add_assoc]; congr 1
        apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show L - 1 + 4 = L + 3 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hp0' : p = p + ⟨0, by omega⟩ := by apply Fin.ext; simp
      have hp0 : dbl x0 = p + ⟨0, by omega⟩ := hp0'
      have hp2 := hp_add 1 (by omega); have hp4 := hp_add 2 (by omega)
      have hcyc_m1_0 : G.Adj (f (p + ⟨L - 1, by omega⟩)) (f p) := by
        have h1 : (p + ⟨L - 1, by omega⟩) + 1 = p := by
          rw [add_assoc]; have h0 : (⟨L - 1, by omega⟩ : Fin L) + 1 = 0 := by
            apply Fin.ext; rw [Fin.val_add, Fin.val_one']; simp only [Fin.val_zero]
            rw [Nat.mod_eq_of_lt (by omega : 1 < L), show L - 1 + 1 = L by omega, Nat.mod_self]
          rw [h0, add_zero]
        have := hcyc (p + ⟨L - 1, by omega⟩); rwa [h1] at this
      have h2L : 2 < L := by omega
      have h4L : 4 < L := by omega
      refine ⟨fun hadj => ?_, fun hadj => ?_, fun hadj => ?_⟩
      · exact hno_chord_3 (x0 + ⟨1, by omega⟩) y0 p hx1A' hy0B'
          (by rw [hdb0]; exact fun h => hne_p (L - 1) 0 (by omega) (by omega) (by omega) (h.trans hp0'))
          (by rw [hdb0, hp2]; exact hne_p (L - 1) 2 (by omega) (by omega) (by omega))
          (by rw [hp2]; exact fun h => hne_p 0 2 (by omega) (by omega) (by omega) (hp0'.symm.trans h))
          (by rw [hdb0]; exact hcyc_m1_0) hadj
      · exact hno_chord_3 (x0 + ⟨2, by omega⟩) (y0 + ⟨1, by omega⟩) (p + ⟨2, h2L⟩) hx2A' hy1B'
          (by rw [hdb1]; exact hne_p 1 2 (by omega) (by omega) (by omega))
          (by rw [hdb1, hp4]; exact hne_p 1 4 (by omega) (by omega) (by omega))
          (by rw [hp4]; exact hne_p 2 4 (by omega) (by omega) (by omega))
          (by rw [hdb1]; exact hcyc_step p 1 (by omega)) (by rw [← hp2]; exact hadj)
      · exact hno_chord_3 x0 (y0 + ⟨2, by omega⟩) (p + ⟨4, h4L⟩) hx0A' hy2B'
          (by rw [hdb2]; exact hne_p 3 4 (by omega) (by omega) (by omega))
          (by rw [hdb2, hp0]; exact hne_p 3 0 (by omega) (by omega) (by omega))
          (by rw [hp0]; exact hne_p 4 0 (by omega) (by omega) (by omega))
          (by rw [hdb2]; exact hcyc_step p 3 (by omega)) (by rw [← hp4]; exact hadj.symm)
    · -- y0 = x0 + (k + 2) => dbl y0 = p + 1, dbl (y0 + 1) = p + 3, dbl (y0 + 2) = p + 5!
      have hy_eq : y0 = x0 + ⟨k + 2, by omega⟩ := (add_sub_cancel x0 y0).symm.trans (by congr 1; exact Fin.ext hyx)
      have hdb0 : dbl y0 = p + ⟨1, by omega⟩ := by
        have hyval : y0.val = (x0.val + (k + 2)) % L := by
          have := congrArg Fin.val hy_eq; rwa [Fin.val_add] at this
        apply Fin.ext; dsimp only [dbl, p]; rw [Fin.val_add, Fin.val_add, hyval]
        dsimp only; rw [Nat.mod_add_mod, Nat.add_mod_mod]
        have : x0.val + (k + 2) + (x0.val + (k + 2)) = (x0.val + x0.val + 1) + L := by omega
        rw [this, Nat.add_mod_right, Fin.val_add, Nat.mod_add_mod]
      have hdb1 : dbl (y0 + ⟨1, by omega⟩) = p + ⟨3, by omega⟩ := by
        have hd := doubling_add_mk (L := L) y0 1 (by omega)
        change dbl (y0 + ⟨1, by omega⟩) = dbl y0 + ⟨2, by omega⟩ at hd
        rw [hd, hdb0, add_assoc]; congr 1
        apply Fin.ext; rw [Fin.val_add]; simp only; exact Nat.mod_eq_of_lt (by omega)
      have hdb2 : dbl (y0 + ⟨2, by omega⟩) = p + ⟨5, by omega⟩ := by
        have hd := doubling_add_mk (L := L) y0 2 (by omega)
        change dbl (y0 + ⟨2, by omega⟩) = dbl y0 + ⟨4, by omega⟩ at hd
        rw [hd, hdb0, add_assoc]; congr 1
        apply Fin.ext; rw [Fin.val_add]; simp only; exact Nat.mod_eq_of_lt (by omega)
      have hp0' : p = p + ⟨0, by omega⟩ := by apply Fin.ext; simp
      have hp0 : dbl x0 = p + ⟨0, by omega⟩ := hp0'
      have hp2 := hp_add 1 (by omega); have hp4 := hp_add 2 (by omega)
      have h2L : 2 < L := by omega
      have h4L : 4 < L := by omega
      refine ⟨fun hadj => ?_, fun hadj => ?_, fun hadj => ?_⟩
      · exact hno_chord_3 x0 (y0 + ⟨1, by omega⟩) (p + ⟨2, h2L⟩) hx0A' hy1B'
          (by rw [hdb1]; exact hne_p 3 2 (by omega) (by omega) (by omega))
          (by rw [hdb1, hp0]; exact hne_p 3 0 (by omega) (by omega) (by omega))
          (by rw [hp0]; exact hne_p 2 0 (by omega) (by omega) (by omega))
          (by rw [hdb1]; exact (hcyc_step p 2 (by omega)).symm) (by rw [← hp2]; exact hadj.symm)
      · exact hno_chord_3 (x0 + ⟨1, by omega⟩) (y0 + ⟨2, by omega⟩) (p + ⟨4, h4L⟩) hx1A' hy2B'
          (by rw [hdb2]; exact hne_p 5 4 (by omega) (by omega) (by omega))
          (by rw [hdb2, hp2]; exact hne_p 5 2 (by omega) (by omega) (by omega))
          (by rw [hp2]; exact hne_p 4 2 (by omega) (by omega) (by omega))
          (by rw [hdb2]; exact (hcyc_step p 4 (by omega)).symm) (by rw [← hp4]; exact hadj.symm)
      · exact hno_chord_3 (x0 + ⟨2, by omega⟩) y0 p hx2A' hy0B'
          (by rw [hdb0]; exact fun h => hne_p 1 0 (by omega) (by omega) (by omega) (h.trans hp0'))
          (by rw [hdb0, hp4]; exact hne_p 1 4 (by omega) (by omega) (by omega))
          (by rw [hp4]; exact fun h => hne_p 0 4 (by omega) (by omega) (by omega) (hp0'.symm.trans h))
          (by rw [hdb0]; have h := (hcyc_step p 0 (by omega)).symm; rwa [← hp0'] at h) hadj
  -- Finally, {x0, x0+1, x0+2} is disjoint from SuppB (since any z ∈ SuppA ∩ SuppB has (z - z).val = 0, contradicting hAB_diff)!
  let T3 : Finset (Fin L) := {x0, x0 + ⟨1, by omega⟩, x0 + ⟨2, by omega⟩}
  have hT3sub : T3 ⊆ Finset.univ \ SuppB := fun z hz => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzB => by
    have hzA : z ∈ SuppA := by simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
    have := hAB_diff' z hzA z hzB; simp at this; omega⟩
  have hT3c : T3.card = 3 := by
    have hne : ∀ (a b : ℕ) (ha : a < 3) (hb : b < 3), a ≠ b → x0 + ⟨a, by omega⟩ ≠ x0 + ⟨b, by omega⟩ := fun a b ha hb hne h => by
      have := congrArg Fin.val (add_left_cancel h); dsimp only at this; exact hne this
    have hx0_0 : x0 = x0 + ⟨0, by omega⟩ := by apply Fin.ext; simp
    rw [Finset.card_insert_of_notMem, Finset.card_pair (hne 1 2 (by omega) (by omega) (by omega))]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hne 0 1 (by omega) (by omega) (by omega) (hx0_0.symm.trans h),
           fun h => hne 0 2 (by omega) (by omega) (by omega) (hx0_0.symm.trans h)⟩
  have hT3ind := hR_indep B Finset.subset_union_right hBind T3 hT3sub (fun u hu v hv hadj => by
    simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact G.loopless.irrefl _ hadj
    · exact hind3.1 hadj
    · exact hind3.2.2 hadj
    · exact hind3.1 hadj.symm
    · exact G.loopless.irrefl _ hadj
    · exact hind3.2.1 hadj
    · exact hind3.2.2 hadj.symm
    · exact hind3.2.1 hadj.symm
    · exact G.loopless.irrefl _ hadj)
  omega

-- =============================================================================
-- Sharp `L = 19, d = 2` (`C_17`-free) `a = 4, b = 4` AsymDFLY Bound (`<= 40`)
-- =============================================================================



private lemma asym_dfly_dp2_case3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 5 ≤ k)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 3) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 3), G.Adj (f i) (f (i + 1)))
    (A B : Finset V) (hdisj : Disjoint A B)
    (hdisjO : ∀ u ∈ A ∪ B, ∀ i : Fin (2 * k + 3), u ≠ f i)
    (hA_lo : k + 1 ≤ A.card) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card)
    (hApos : 0 < ∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * k + 3) => G.Adj u (f x))).card)
    (hBpos : 0 < ∑ v ∈ B, (Finset.univ.filter (fun x : Fin (2 * k + 3) => G.Adj v (f x))).card)
    (hi : ℕ)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ hi)
    (hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hBind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hBhi2 : B.card + 2 = hi) (hAeqB : A.card = B.card)
    (hk567 : (k = 5 ∧ (G.induce ((Finset.univ.image f : Finset V) : Set V)).edgeFinset.card ≤ 26) ∨
             (k = 6 ∧ (G.induce ((Finset.univ.image f : Finset V) : Set V)).edgeFinset.card ≤ 39) ∨
             (k = 7 ∧ (G.induce ((Finset.univ.image f : Finset V) : Set V)).edgeFinset.card ≤ 52)) :
    (∑ u ∈ A, (B.filter (G.Adj u)).card) +
    (∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * k + 3) => G.Adj u (f x))).card) +
    (∑ v ∈ B, (Finset.univ.filter (fun x : Fin (2 * k + 3) => G.Adj v (f x))).card) ≤
      A.card * B.card + 2 * A.card + B.card + 4 := by
  let eA := ∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * k + 3) => G.Adj u (f x))).card
  let eB := ∑ v ∈ B, (Finset.univ.filter (fun x : Fin (2 * k + 3) => G.Adj v (f x))).card
  let eAB := ∑ u ∈ A, (B.filter (G.Adj u)).card
  let Oset : Finset V := Finset.univ.image f
  let eO := (G.induce (Oset : Set V)).edgeFinset.card
  change eAB + eA + eB ≤ A.card * B.card + 2 * A.card + B.card + 4
  let L := 2 * k + 3
  have hLdef : L = 2 * k + 3 := rfl
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  have hLodd : Odd L := ⟨k + 1, by omega⟩
  let S := A ∪ B
  have hpaths := asym_dfly_induce_paths A B hdisj (by omega) hAB hdegA hdegB
  let dbl : Fin L → Fin L := fun z => z + z
  have hdbl_bij : Function.Bijective dbl := doubling_bijective hLodd
  let degW : Finset V → Fin L → ℕ := fun W z => (W.filter (fun u => G.Adj u (f (dbl z)))).card
  have hsum_dbl : ∀ W : Finset V, ∑ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card = ∑ z : Fin L, degW W z := by
    intro W
    have h1 : ∀ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card =
        (Finset.univ.filter (fun z : Fin L => G.Adj u (f (dbl z)))).card := fun u _ => by
      symm; refine Finset.card_bij (fun z _ => dbl z)
        (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
        (fun _ _ _ _ h => hdbl_bij.1 h)
        (fun x hx => by obtain ⟨z, rfl⟩ := hdbl_bij.2 x; exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
    rw [Finset.sum_congr rfl h1]; simp only [degW, Finset.card_filter]; exact Finset.sum_comm
  obtain ⟨hdisj2, hopp_allow, hstA, hstB⟩ := asym_dfly_dp2_side_struct hk hno hfinj hcyc A B hdisj hdisjO hA_lo hAB hdegA hdegB hApos hBpos
  let SuppA := (Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW A z)
  let SuppB := (Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW B z)
  have hR_indep : ∀ (W : Finset V), W ⊆ S → (∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj x y) →
      let R : Finset (Fin L) := Finset.univ \ (Finset.univ.filter (fun z : Fin L => 1 ≤ degW W z))
      ∀ I : Finset (Fin L), I ⊆ R → (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj (f (dbl a)) (f (dbl b))) →
      W.card + I.card ≤ hi := by
    intro W hWS hWind R I hIR hIind
    let J := W ∪ I.image (fun z => f (dbl z))
    have hWJ : Disjoint W (I.image (fun z => f (dbl z))) := Finset.disjoint_left.mpr (fun x hxW hxI => by
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hxI; exact hdisjO x (hWS hxW) (dbl z) hz.symm)
    have hIinj : (I.image (fun z => f (dbl z))).card = I.card :=
      Finset.card_image_of_injective _ (fun a b h => hdbl_bij.1 (hfinj h))
    have hJind : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := fun x hx y hy hadj => by
      rcases Finset.mem_union.mp hx with hxW | hxI <;> rcases Finset.mem_union.mp hy with hyW | hyI
      · exact hWind x hxW y hyW hadj
      · obtain ⟨z, hzI, rfl⟩ := Finset.mem_image.mp hyI
        have hznot : ¬ (1 ≤ degW W z) := by have := (Finset.mem_sdiff.mp (hIR hzI)).2; simpa using this
        have hpos : 1 ≤ degW W z := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxW, hadj⟩⟩; omega
      · obtain ⟨z, hzI, rfl⟩ := Finset.mem_image.mp hxI
        have hznot : ¬ (1 ≤ degW W z) := by have := (Finset.mem_sdiff.mp (hIR hzI)).2; simpa using this
        have hpos : 1 ≤ degW W z := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyW, hadj.symm⟩⟩; omega
      · obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hxI; obtain ⟨z2, hz2, rfl⟩ := Finset.mem_image.mp hyI
        exact hIind z1 hz1 z2 hz2 hadj
    have hle := hind J hJind; rw [Finset.card_union_of_disjoint hWJ, hIinj] at hle; exact hle
  -- 5-line Turán impossibility when |Supp(W)| <= 2 ({s0, s0 + 1}) and W.card + 2 = hi and k ∈ {5, 6, 7}:
  have hturan2 : ∀ (W : Finset V) (s0 : Fin L), W ⊆ S → W.card + 2 = hi →
      (∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj x y) →
      (Finset.univ.filter (fun z : Fin L => 1 ≤ degW W z)) ⊆ {s0, s0 + ⟨1, by omega⟩} →
      ((k = 5 ∧ eO ≤ 26) ∨ (k = 6 ∧ eO ≤ 39) ∨ (k = 7 ∧ eO ≤ 52)) → False :=
    fun W s0 hWS hW2 hWind hWsub hk567 =>
      asym_dfly_dp2_turan2 hk hfinj hcyc S W s0 hi hWS hW2 hWind hWsub (hR_indep W hWS hWind) hk567
  by_contra hgt; push Not at hgt
  have heAB_le : eAB ≤ A.card * B.card := by
    calc ∑ u ∈ A, (B.filter (G.Adj u)).card ≤ ∑ _u ∈ A, B.card := Finset.sum_le_sum (fun _ _ => Finset.card_filter_le _ _)
      _ = A.card * B.card := by simp
  have hA2 : eA ≤ 2 * A.card := hstA.2.1
  have hB2 : eB ≤ 2 * B.card := hstB.2.1
  have heA_gt : A.card + 4 < eA := by omega
  have heB_gt : B.card + 4 < eB := by omega
  obtain ⟨sA, hSAsub, hSA2⟩ := hstA.2.2 heA_gt
  obtain ⟨sB, hSBsub, hSB2⟩ := hstB.2.2 heB_gt
  have hSA2' : 2 ≤ SuppA.card := hSA2
  have hSB2' : 2 ≤ SuppB.card := hSB2
  -- Every x ∈ SuppA, y ∈ SuppB has (y - x).val ∈ [k - 1, k + 4] (cannot be 0 since |SuppA| >= 2 and diam <= 3)!
  have hAB_diff : ∀ x ∈ SuppA, ∀ y ∈ SuppB, k - 1 ≤ (y - x).val ∧ (y - x).val ≤ k + 4 := by
    intro x hx y hy
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hx).2; omega : 0 < degW A x)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hy).2; omega : 0 < degW B y)
    have hopt := (hopp_allow A B Finset.subset_union_left Finset.subset_union_right hpaths.2.2.1 hpaths.2.2.2
      u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 x y (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2).1
    rcases hopt with h0 | hI
    · exfalso
      have hxy : y = x := sub_eq_zero.mp (Fin.ext h0)
      obtain ⟨x2, hx2'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega : 0 < (SuppA.erase x).card)
      have hx2ne := (Finset.mem_erase.mp hx2').1; have hx2 := (Finset.mem_erase.mp hx2').2
      obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hx2).2; omega : 0 < degW A x2)
      have hopt2 := (hopp_allow A B Finset.subset_union_left Finset.subset_union_right hpaths.2.2.1 hpaths.2.2.2
        u2 (Finset.mem_filter.mp hu2).1 v (Finset.mem_filter.mp hv).1 x2 y (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hv).2).1
      have h1s := hSAsub hx; have h2s := hSAsub hx2
      have hto_idx : ∀ z : Fin L, z ∈ ({sA, sA + ⟨1, by omega⟩, sA + ⟨2, by omega⟩, sA + ⟨3, by omega⟩} : Finset (Fin L)) →
          ∃ (i : ℕ) (hi : i < 4), z = sA + ⟨i, by omega⟩ := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨0, by omega, by apply Fin.ext; simp⟩
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
        · exact ⟨3, by omega, rfl⟩
      obtain ⟨i1, hi1, hx1eq⟩ := hto_idx x h1s; obtain ⟨i2, hi2, hx2eq⟩ := hto_idx x2 h2s
      have hclose : ((sA + ⟨i1, by omega⟩) - (sA + ⟨i2, by omega⟩)).val ≤ 3 ∨ L - 3 ≤ ((sA + ⟨i1, by omega⟩) - (sA + ⟨i2, by omega⟩)).val := by
        rw [show (sA + ⟨i1, by omega⟩) - (sA + ⟨i2, by omega⟩) = ⟨i1, by omega⟩ - ⟨i2, by omega⟩ by abel]
        by_cases hle : i2 ≤ i1
        · left; have h1 : (⟨i1, by omega⟩ : Fin L) - ⟨i2, by omega⟩ = ⟨i1 - i2, by omega⟩ := by
            symm; apply eq_sub_of_add_eq; apply Fin.ext; rw [Fin.val_add]; simp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [h1]; dsimp only; omega
        · right; have h1 : (⟨i1, by omega⟩ : Fin L) - ⟨i2, by omega⟩ = ⟨L - (i2 - i1), by omega⟩ := by
            symm; apply eq_sub_of_add_eq; apply Fin.ext; rw [Fin.val_add]; simp only
            rw [show L - (i2 - i1) + i2 = L + i1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [h1]; dsimp only; omega
      rw [hxy, hx1eq, hx2eq] at hopt2
      rcases hopt2 with h0' | hI'
      · exact hx2ne (by rw [hx1eq, hx2eq]; exact (sub_eq_zero.mp (Fin.ext h0')).symm)
      · omega
    · exact hI
  let IA : Finset ℕ := (Finset.range 4).filter (fun i => sA + ⟨i % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∈ SuppA)
  let IB : Finset ℕ := (Finset.range 4).filter (fun j => sB + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∈ SuppB)
  have hIA_card : IA.card = SuppA.card := Finset.card_bij (fun i _ => sA + ⟨i % L, Nat.mod_lt _ (NeZero.pos L)⟩)
    (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun a ha b hb h => by
      have ha4 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb4 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hv := congrArg Fin.val (add_left_cancel h); dsimp only at hv
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv)
    (fun z hz => by
      have h := hSAsub hz; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with hz0 | hz1 | hz2 | hz3
      · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
          rw [fin_mk_mod_eq 0 (by omega)]; have h0 : sA + (⟨0, by omega⟩ : Fin L) = sA := by apply Fin.ext; simp
          rw [h0, ← hz0]; exact hz⟩, by rw [fin_mk_mod_eq 0 (by omega), hz0]; apply Fin.ext; simp⟩
      · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [fin_mk_mod_eq 1 (by omega), ← hz1]; exact hz⟩,
          by rw [fin_mk_mod_eq 1 (by omega), hz1]⟩
      · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [fin_mk_mod_eq 2 (by omega), ← hz2]; exact hz⟩,
          by rw [fin_mk_mod_eq 2 (by omega), hz2]⟩
      · exact ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [fin_mk_mod_eq 3 (by omega), ← hz3]; exact hz⟩,
          by rw [fin_mk_mod_eq 3 (by omega), hz3]⟩)
  have hIB_card : IB.card = SuppB.card := Finset.card_bij (fun i _ => sB + ⟨i % L, Nat.mod_lt _ (NeZero.pos L)⟩)
    (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun a ha b hb h => by
      have ha4 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb4 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hv := congrArg Fin.val (add_left_cancel h); dsimp only at hv
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv)
    (fun z hz => by
      have h := hSBsub hz; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with hz0 | hz1 | hz2 | hz3
      · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
          rw [fin_mk_mod_eq 0 (by omega)]; have h0 : sB + (⟨0, by omega⟩ : Fin L) = sB := by apply Fin.ext; simp
          rw [h0, ← hz0]; exact hz⟩, by rw [fin_mk_mod_eq 0 (by omega), hz0]; apply Fin.ext; simp⟩
      · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [fin_mk_mod_eq 1 (by omega), ← hz1]; exact hz⟩,
          by rw [fin_mk_mod_eq 1 (by omega), hz1]⟩
      · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [fin_mk_mod_eq 2 (by omega), ← hz2]; exact hz⟩,
          by rw [fin_mk_mod_eq 2 (by omega), hz2]⟩
      · exact ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [fin_mk_mod_eq 3 (by omega), ← hz3]; exact hz⟩,
          by rw [fin_mk_mod_eq 3 (by omega), hz3]⟩)
  have hIAne : IA.Nonempty := Finset.card_pos.mp (by omega)
  have hIBne : IB.Nonempty := Finset.card_pos.mp (by omega)
  let aMin := IA.min' hIAne; let aMax := IA.max' hIAne
  let bMin := IB.min' hIBne; let bMax := IB.max' hIBne
  have haMin_m := Finset.min'_mem IA hIAne; have haMax_m := Finset.max'_mem IA hIAne
  have hbMin_m := Finset.min'_mem IB hIBne; have hbMax_m := Finset.max'_mem IB hIBne
  have ha_lt : aMin ≤ aMax ∧ aMax < 4 := ⟨Finset.min'_le IA aMax haMax_m, Finset.mem_range.mp (Finset.mem_filter.mp haMax_m).1⟩
  have hb_lt : bMin ≤ bMax ∧ bMax < 4 := ⟨Finset.min'_le IB bMax hbMax_m, Finset.mem_range.mp (Finset.mem_filter.mp hbMax_m).1⟩
  have h1 := hAB_diff (sA + ⟨aMax, by omega⟩) (by rw [← fin_mk_mod_eq aMax (by omega)]; exact (Finset.mem_filter.mp haMax_m).2)
    (sB + ⟨bMin, by omega⟩) (by rw [← fin_mk_mod_eq bMin (by omega)]; exact (Finset.mem_filter.mp hbMin_m).2)
  have h2 := hAB_diff (sA + ⟨aMin, by omega⟩) (by rw [← fin_mk_mod_eq aMin (by omega)]; exact (Finset.mem_filter.mp haMin_m).2)
    (sB + ⟨bMax, by omega⟩) (by rw [← fin_mk_mod_eq bMax (by omega)]; exact (Finset.mem_filter.mp hbMax_m).2)
  have hdiff_eq : ((sB + ⟨bMax, by omega⟩) - (sA + ⟨aMin, by omega⟩)).val =
      ((sB + ⟨bMin, by omega⟩) - (sA + ⟨aMax, by omega⟩)).val + ((aMax - aMin) + (bMax - bMin)) := by
    have hfeq : (sB + ⟨bMax, by omega⟩) - (sA + ⟨aMin, by omega⟩) =
        ((sB + ⟨bMin, by omega⟩) - (sA + ⟨aMax, by omega⟩)) + ⟨(aMax - aMin) + (bMax - bMin), by omega⟩ := by
      have hae : (⟨aMax, by omega⟩ : Fin L) = ⟨aMin, by omega⟩ + ⟨aMax - aMin, by omega⟩ := by
        apply Fin.ext; rw [Fin.val_add]; simp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hbe : (⟨bMax, by omega⟩ : Fin L) = ⟨bMin, by omega⟩ + ⟨bMax - bMin, by omega⟩ := by
        apply Fin.ext; rw [Fin.val_add]; simp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hsum : (⟨(aMax - aMin) + (bMax - bMin), by omega⟩ : Fin L) = ⟨aMax - aMin, by omega⟩ + ⟨bMax - bMin, by omega⟩ := by
        apply Fin.ext; rw [Fin.val_add]; simp only; rw [Nat.mod_eq_of_lt (by omega)]
      rw [hae, hbe, hsum]; abel
    rw [hfeq, Fin.val_add]; dsimp only
    by_cases hltL : ((sB + ⟨bMin, by omega⟩) - (sA + ⟨aMax, by omega⟩)).val + ((aMax - aMin) + (bMax - bMin)) < L
    · exact Nat.mod_eq_of_lt hltL
    · exfalso
      have hmod := congrArg Fin.val hfeq; rw [Fin.val_add] at hmod; dsimp only at hmod
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
  have hdiam_le5 : (aMax - aMin) + (bMax - bMin) ≤ 5 := by omega
  -- Neither side can have diameter <= 1 (killed by hturan2)!
  have hIA_to_S : ∀ (i : ℕ) (hi : i ∈ IA), sA + ⟨i, by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega⟩ ∈ SuppA := fun i hi => by
    rw [← fin_mk_mod_eq i (by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)]; exact (Finset.mem_filter.mp hi).2
  have hIB_to_S : ∀ (i : ℕ) (hi : i ∈ IB), sB + ⟨i, by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega⟩ ∈ SuppB := fun i hi => by
    rw [← fin_mk_mod_eq i (by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)]; exact (Finset.mem_filter.mp hi).2
  have hmem_IA : ∀ z ∈ SuppA, ∃ (i : ℕ) (hi : i ∈ IA), z = sA + ⟨i, by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega⟩ := fun z hz => by
    have hz' := hSAsub hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with hz0 | hz1 | hz2 | hz3
    · refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · rw [fin_mk_mod_eq 0 (by omega)]; have h0 : sA + (⟨0, by omega⟩ : Fin L) = sA := by apply Fin.ext; simp
        rw [h0, ← hz0]; exact hz
      · exact hz0.trans (by apply Fin.ext; simp)
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [fin_mk_mod_eq 1 (by omega), ← hz1]; exact hz⟩, hz1⟩
    · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [fin_mk_mod_eq 2 (by omega), ← hz2]; exact hz⟩, hz2⟩
    · exact ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [fin_mk_mod_eq 3 (by omega), ← hz3]; exact hz⟩, hz3⟩
  have hmem_IB : ∀ z ∈ SuppB, ∃ (i : ℕ) (hi : i ∈ IB), z = sB + ⟨i, by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega⟩ := fun z hz => by
    have hz' := hSBsub hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with hz0 | hz1 | hz2 | hz3
    · refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · rw [fin_mk_mod_eq 0 (by omega)]; have h0 : sB + (⟨0, by omega⟩ : Fin L) = sB := by apply Fin.ext; simp
        rw [h0, ← hz0]; exact hz
      · exact hz0.trans (by apply Fin.ext; simp)
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [fin_mk_mod_eq 1 (by omega), ← hz1]; exact hz⟩, hz1⟩
    · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [fin_mk_mod_eq 2 (by omega), ← hz2]; exact hz⟩, hz2⟩
    · exact ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [fin_mk_mod_eq 3 (by omega), ← hz3]; exact hz⟩, hz3⟩
  have hAd2 : 2 ≤ aMax - aMin := by
    by_contra hlt; push Not at hlt
    refine hturan2 A (sA + ⟨aMin, by omega⟩) Finset.subset_union_left (by omega) hAind (fun z hz => ?_) hk567
    obtain ⟨i, hiIA, hzeq⟩ := hmem_IA z hz
    have hlo := Finset.min'_le IA i hiIA; have hhi := Finset.le_max' IA i hiIA
    have h01 : i = aMin ∨ i = aMin + 1 := by omega
    rw [hzeq]; rcases h01 with rfl | rfl
    · simp
    · simp only [Finset.mem_insert, Finset.mem_singleton]; right
      rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; simp only; rw [Nat.mod_eq_of_lt (by omega)]
  have hBd2 : 2 ≤ bMax - bMin := by
    by_contra hlt; push Not at hlt
    refine hturan2 B (sB + ⟨bMin, by omega⟩) Finset.subset_union_right hBhi2 hBind (fun z hz => ?_) hk567
    obtain ⟨i, hiIB, hzeq⟩ := hmem_IB z hz
    have hlo := Finset.min'_le IB i hiIB; have hhi := Finset.le_max' IB i hiIB
    have h01 : i = bMin ∨ i = bMin + 1 := by omega
    rw [hzeq]; rcases h01 with rfl | rfl
    · simp
    · simp only [Finset.mem_insert, Finset.mem_singleton]; right
      rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; simp only; rw [Nat.mod_eq_of_lt (by omega)]
  -- Helper: if diam(W1) = 3 and diam(W2) = 2, then eAB + e(W2, O) <= A.card * B.card + W2.card!
  have h32_kill : ∀ (W1 W2 : Finset V) (s1 s2 : Fin L) (m1 M1 m2 M2 : ℕ),
      W1 ⊆ S → W2 ⊆ S →
      (∀ u v : ↑S, u.val ∈ W1 → v.val ∈ W2 → ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      (∀ u v : ↑S, u.val ∈ W2 → v.val ∈ W1 → ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      ∀ (hm1 : m1 < 4) (hM1 : M1 < 4) (hm2 : m2 < 4) (hM2 : M2 < 4), M1 - m1 = 3 → M2 - m2 = 2 →
      1 ≤ degW W1 (s1 + ⟨m1, by omega⟩) → 1 ≤ degW W1 (s1 + ⟨M1, by omega⟩) →
      ((s2 + ⟨m2, by omega⟩) - (s1 + ⟨M1, by omega⟩)).val = k - 1 →
      ((s2 + ⟨M2, by omega⟩) - (s1 + ⟨m1, by omega⟩)).val = k + 4 →
      (Finset.univ.filter (fun z : Fin L => 1 ≤ degW W2 z)) ⊆ {s2 + ⟨m2, by omega⟩, s2 + ⟨m2 + 1, by omega⟩, s2 + ⟨M2, by omega⟩} →
      (∑ u ∈ W1, (W2.filter (G.Adj u)).card) + ∑ v ∈ W2, (Finset.univ.filter (fun x : Fin L => G.Adj v (f x))).card ≤
        W1.card * W2.card + W2.card :=
    fun W1 W2 s1 s2 m1 M1 m2 M2 hW1 hW2 hp12 hp21 hm1 hM1 hm2 hM2 hd1 hd2 hpm1 hpM1 hlo hhi hW2s =>
      asym_dfly_dp2_h32_kill hk hno hfinj hcyc S W1 W2 hdisjO hW1 hW2
        (fun u hu v hv z1 z2 h1 h2 => (hopp_allow W1 W2 hW1 hW2 hp12 hp21 u hu v hv z1 z2 h1 h2).2)
        s1 s2 m1 M1 m2 M2 hm1 hM1 hm2 hM2 hd1 hd2 hpm1 hpM1 hlo hhi hW2s
  by_cases hAd3 : aMax - aMin = 3
  · have hBd2eq : bMax - bMin = 2 := by omega
    have hlo_eq : ((sB + ⟨bMin, by omega⟩) - (sA + ⟨aMax, by omega⟩)).val = k - 1 := by omega
    have hhi_eq : ((sB + ⟨bMax, by omega⟩) - (sA + ⟨aMin, by omega⟩)).val = k + 4 := by omega
    have hW2sub : SuppB ⊆ {sB + ⟨bMin, by omega⟩, sB + ⟨bMin + 1, by omega⟩, sB + ⟨bMax, by omega⟩} := fun z hz => by
      obtain ⟨i, hiIB, hzeq⟩ := hmem_IB z hz
      have hlo := Finset.min'_le IB i hiIB; have hhi := Finset.le_max' IB i hiIB
      have h012 : i = bMin ∨ i = bMin + 1 ∨ i = bMax := by omega
      rw [hzeq]; rcases h012 with rfl | rfl | rfl <;> simp
    have hres := h32_kill A B sA sB aMin aMax bMin bMax Finset.subset_union_left Finset.subset_union_right
      hpaths.2.2.1 hpaths.2.2.2 (by omega) (by omega) (by omega) (by omega) hAd3 hBd2eq
      (Finset.mem_filter.mp (hIA_to_S aMin haMin_m)).2 (Finset.mem_filter.mp (hIA_to_S aMax haMax_m)).2
      hlo_eq hhi_eq hW2sub
    have := hstA.2.1; change eAB + eB ≤ A.card * B.card + B.card at hres; omega
  · by_cases hBd3 : bMax - bMin = 3
    · have hAd2eq : aMax - aMin = 2 := by omega
      have hlo_eq : ((sB + ⟨bMin, by omega⟩) - (sA + ⟨aMax, by omega⟩)).val = k - 1 := by omega
      have hhi_eq : ((sB + ⟨bMax, by omega⟩) - (sA + ⟨aMin, by omega⟩)).val = k + 4 := by omega
      have hrev_val : ∀ x y : Fin L, (y - x).val ≠ 0 → (x - y).val = L - (y - x).val := fun x y hne => by
        have h1' : (y - x) + (x - y) = 0 := by abel
        have h2' := congrArg Fin.val h1'; rw [Fin.val_add] at h2'; simp only [Fin.val_zero] at h2'
        have := (y - x).isLt; have := (x - y).isLt
        by_cases hlt' : (y - x).val + (x - y).val < L
        · rw [Nat.mod_eq_of_lt hlt'] at h2'; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2'; omega
      have hlo_eq' : ((sA + ⟨aMin, by omega⟩) - (sB + ⟨bMax, by omega⟩)).val = k - 1 := by
        rw [hrev_val _ _ (by omega), hhi_eq]; omega
      have hhi_eq' : ((sA + ⟨aMax, by omega⟩) - (sB + ⟨bMin, by omega⟩)).val = k + 4 := by
        rw [hrev_val _ _ (by omega), hlo_eq]; omega
      have hW2sub : SuppA ⊆ {sA + ⟨aMin, by omega⟩, sA + ⟨aMin + 1, by omega⟩, sA + ⟨aMax, by omega⟩} := fun z hz => by
        obtain ⟨i, hiIA, hzeq⟩ := hmem_IA z hz
        have hlo := Finset.min'_le IA i hiIA; have hhi := Finset.le_max' IA i hiIA
        have h012 : i = aMin ∨ i = aMin + 1 ∨ i = aMax := by omega
        rw [hzeq]; rcases h012 with rfl | rfl | rfl <;> simp
      have hres := h32_kill B A sB sA bMin bMax aMin aMax Finset.subset_union_right Finset.subset_union_left
        hpaths.2.2.2 hpaths.2.2.1 (by omega) (by omega) (by omega) (by omega) hBd3 hAd2eq
        (Finset.mem_filter.mp (hIB_to_S bMin hbMin_m)).2 (Finset.mem_filter.mp (hIB_to_S bMax hbMax_m)).2
        hlo_eq' hhi_eq' hW2sub
      have hsymm : ∑ v ∈ B, (A.filter (G.Adj v)).card = eAB := by
        dsimp only [eAB]; simp only [Finset.card_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by simp [G.adj_comm]))
      rw [hsymm] at hres
      have := hstB.2.1; change eAB + eA ≤ B.card * A.card + A.card at hres
      rw [mul_comm] at hres; omega
    · -- Both aMax - aMin = 2 AND bMax - bMin = 2!
      have hAd2eq : aMax - aMin = 2 := by omega
      have hBd2eq : bMax - bMin = 2 := by omega
      let x0 : Fin L := sA + ⟨aMin, by omega⟩
      let y0 : Fin L := sB + ⟨bMin, by omega⟩
      have hx0_2 : sA + ⟨aMax, by omega⟩ = x0 + ⟨2, by omega⟩ := by
        dsimp only [x0]; rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; simp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hy0_2 : sB + ⟨bMax, by omega⟩ = y0 + ⟨2, by omega⟩ := by
        dsimp only [y0]; rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; simp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hx0A : x0 ∈ SuppA := hIA_to_S aMin haMin_m
      have hx2A : x0 + ⟨2, by omega⟩ ∈ SuppA := hx0_2 ▸ hIA_to_S aMax haMax_m
      have hy0B : y0 ∈ SuppB := hIB_to_S bMin hbMin_m
      have hy2B : y0 + ⟨2, by omega⟩ ∈ SuppB := hy0_2 ▸ hIB_to_S bMax hbMax_m
      have hx1A : x0 + ⟨1, by omega⟩ ∈ SuppA := by
        by_contra hn
        have hsub : SuppA ⊆ {x0, x0 + ⟨2, by omega⟩} := fun z hz => by
          obtain ⟨i, hiIA, hzeq⟩ := hmem_IA z hz
          have hlo := Finset.min'_le IA i hiIA; have hhi := Finset.le_max' IA i hiIA
          have h012 : i = aMin ∨ i = aMin + 1 ∨ i = aMax := by omega
          rw [hzeq]; rcases h012 with rfl | rfl | rfl
          · simp [x0]
          · exfalso; apply hn
            have heq : x0 + ⟨1, by omega⟩ = sA + ⟨aMin + 1, by omega⟩ := by
              dsimp only [x0]; rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; simp only; rw [Nat.mod_eq_of_lt (by omega)]
            rw [heq]; exact hIA_to_S (aMin + 1) hiIA
          · simp [hx0_2]
        have heA_le : eA ≤ A.card := by
          dsimp only [eA]; rw [hsum_dbl A]
          have hfilt : ∑ z : Fin L, degW A z = ∑ z ∈ SuppA, degW A z := by
            symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun z _ => ?_); split_ifs <;> omega
          rw [hfilt]
          have h1 := Finset.sum_le_sum_of_subset (f := degW A) hsub
          have hne : x0 ≠ x0 + ⟨2, by omega⟩ := fun h => by
            have h0 : (⟨2, by omega⟩ : Fin L) = 0 := (add_left_cancel (by simpa using h : x0 + 0 = x0 + ⟨2, by omega⟩)).symm
            have := congrArg Fin.val h0; simp at this
          rw [Finset.sum_pair hne] at h1; exact le_trans h1 (hdisj2 A Finset.subset_union_left x0)
        omega
      have hy1B : y0 + ⟨1, by omega⟩ ∈ SuppB := by
        by_contra hn
        have hsub : SuppB ⊆ {y0, y0 + ⟨2, by omega⟩} := fun z hz => by
          obtain ⟨i, hiIB, hzeq⟩ := hmem_IB z hz
          have hlo := Finset.min'_le IB i hiIB; have hhi := Finset.le_max' IB i hiIB
          have h012 : i = bMin ∨ i = bMin + 1 ∨ i = bMax := by omega
          rw [hzeq]; rcases h012 with rfl | rfl | rfl
          · simp [y0]
          · exfalso; apply hn
            have heq : y0 + ⟨1, by omega⟩ = sB + ⟨bMin + 1, by omega⟩ := by
              dsimp only [y0]; rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; simp only; rw [Nat.mod_eq_of_lt (by omega)]
            rw [heq]; exact hIB_to_S (bMin + 1) hiIB
          · simp [hy0_2]
        have heB_le : eB ≤ B.card := by
          dsimp only [eB]; rw [hsum_dbl B]
          have hfilt : ∑ z : Fin L, degW B z = ∑ z ∈ SuppB, degW B z := by
            symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun z _ => ?_); split_ifs <;> omega
          rw [hfilt]
          have h1 := Finset.sum_le_sum_of_subset (f := degW B) hsub
          have hne : y0 ≠ y0 + ⟨2, by omega⟩ := fun h => by
            have h0 : (⟨2, by omega⟩ : Fin L) = 0 := (add_left_cancel (by simpa using h : y0 + 0 = y0 + ⟨2, by omega⟩)).symm
            have := congrArg Fin.val h0; simp at this
          rw [Finset.sum_pair hne] at h1; exact le_trans h1 (hdisj2 B Finset.subset_union_right y0)
        omega
      -- Now (y0 - x0).val = k + 1 OR k + 2! In BOTH cases, {x0, x0+1, x0+2} is an independent set disjoint from SuppB!
      have hdiff_y0x0 : k + 1 ≤ (y0 - x0).val ∧ (y0 - x0).val ≤ k + 2 := by
        have hrel : (y0 - x0) = ((sB + ⟨bMin, by omega⟩) - (sA + ⟨aMax, by omega⟩)) + ⟨2, by omega⟩ := by
          dsimp only [x0, y0]; rw [hx0_2]; dsimp only [x0]; abel
        have hv := congrArg Fin.val hrel; rw [Fin.val_add] at hv; dsimp only at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      exact asym_dfly_dp2_case22_kill hk hno hfinj hcyc A B hdisj hdisjO hA_lo hAB hdegA hdegB hi hind hBind hBhi2 x0 y0
        (Finset.mem_filter.mp hx0A).2 (Finset.mem_filter.mp hx1A).2 (Finset.mem_filter.mp hx2A).2
        (Finset.mem_filter.mp hy0B).2 (Finset.mem_filter.mp hy1B).2 (Finset.mem_filter.mp hy2B).2
        hdiff_y0x0.1 hdiff_y0x0.2 (fun x y hx hy => hAB_diff x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩) y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩))

theorem asym_dfly_dp2_hi_a_sharp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 5 ≤ k)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 3) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 3), G.Adj (f i) (f (i + 1)))
    (A B : Finset V) (hdisj : Disjoint A B)
    (hdisjO : ∀ u ∈ A ∪ B, ∀ i : Fin (2 * k + 3), u ≠ f i)
    (hA_lo : k + 1 ≤ A.card) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card)
    (hApos : 0 < ∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * k + 3) => G.Adj u (f x))).card)
    (hBpos : 0 < ∑ v ∈ B, (Finset.univ.filter (fun x : Fin (2 * k + 3) => G.Adj v (f x))).card) :
    let eA := ∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * k + 3) => G.Adj u (f x))).card
    let eB := ∑ v ∈ B, (Finset.univ.filter (fun x : Fin (2 * k + 3) => G.Adj v (f x))).card
    let eAB := ∑ u ∈ A, (B.filter (G.Adj u)).card
    let Oset : Finset V := Finset.univ.image f
    let eO := (G.induce (Oset : Set V)).edgeFinset.card
    eA ≤ 2 * A.card ∧ eB ≤ 2 * B.card ∧
    (∀ hi : ℕ,
      (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ hi) →
      (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
      (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) →
      (B.card = hi → False) ∧
      (B.card + 1 = hi → eO < (2 * k - 1) * (2 * k - 2) / 2 → eB ≤ B.card + 4) ∧
      (B.card + 2 = hi → A.card = B.card →
        ((k = 5 ∧ eO ≤ 26) ∨ (k = 6 ∧ eO ≤ 39) ∨ (k = 7 ∧ eO ≤ 52)) →
        eAB + eA + eB ≤ A.card * B.card + 2 * A.card + B.card + 4)) := by
  intro eA eB eAB Oset eO
  let L := 2 * k + 3
  have hLdef : L = 2 * k + 3 := rfl
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  have hLodd : Odd L := ⟨k + 1, by omega⟩
  let S := A ∪ B
  have hpaths := asym_dfly_induce_paths A B hdisj (by omega) hAB hdegA hdegB
  let dbl : Fin L → Fin L := fun z => z + z
  have hdbl_bij : Function.Bijective dbl := doubling_bijective hLodd
  let degW : Finset V → Fin L → ℕ := fun W z => (W.filter (fun u => G.Adj u (f (dbl z)))).card
  have hsum_dbl : ∀ W : Finset V, ∑ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card = ∑ z : Fin L, degW W z := by
    intro W
    have h1 : ∀ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card =
        (Finset.univ.filter (fun z : Fin L => G.Adj u (f (dbl z)))).card := fun u _ => by
      symm; refine Finset.card_bij (fun z _ => dbl z)
        (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
        (fun _ _ _ _ h => hdbl_bij.1 h)
        (fun x hx => by obtain ⟨z, rfl⟩ := hdbl_bij.2 x; exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
    rw [Finset.sum_congr rfl h1]; simp only [degW, Finset.card_filter]; exact Finset.sum_comm
  obtain ⟨hdisj2, hopp_allow, hstA, hstB⟩ := asym_dfly_dp2_side_struct hk hno hfinj hcyc A B hdisj hdisjO hA_lo hAB hdegA hdegB hApos hBpos
  refine ⟨hstA.2.1, hstB.2.1, ?_⟩
  intro hi hind hAind hBind
  let SuppA := (Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW A z)
  let SuppB := (Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW B z)
  have hR_indep : ∀ (W : Finset V), W ⊆ S → (∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj x y) →
      let R : Finset (Fin L) := Finset.univ \ (Finset.univ.filter (fun z : Fin L => 1 ≤ degW W z))
      ∀ I : Finset (Fin L), I ⊆ R → (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj (f (dbl a)) (f (dbl b))) →
      W.card + I.card ≤ hi := by
    intro W hWS hWind R I hIR hIind
    let J := W ∪ I.image (fun z => f (dbl z))
    have hWJ : Disjoint W (I.image (fun z => f (dbl z))) := Finset.disjoint_left.mpr (fun x hxW hxI => by
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hxI; exact hdisjO x (hWS hxW) (dbl z) hz.symm)
    have hIinj : (I.image (fun z => f (dbl z))).card = I.card :=
      Finset.card_image_of_injective _ (fun a b h => hdbl_bij.1 (hfinj h))
    have hJind : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := fun x hx y hy hadj => by
      rcases Finset.mem_union.mp hx with hxW | hxI <;> rcases Finset.mem_union.mp hy with hyW | hyI
      · exact hWind x hxW y hyW hadj
      · obtain ⟨z, hzI, rfl⟩ := Finset.mem_image.mp hyI
        have hznot : ¬ (1 ≤ degW W z) := by have := (Finset.mem_sdiff.mp (hIR hzI)).2; simpa using this
        have hpos : 1 ≤ degW W z := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxW, hadj⟩⟩; omega
      · obtain ⟨z, hzI, rfl⟩ := Finset.mem_image.mp hxI
        have hznot : ¬ (1 ≤ degW W z) := by have := (Finset.mem_sdiff.mp (hIR hzI)).2; simpa using this
        have hpos : 1 ≤ degW W z := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyW, hadj.symm⟩⟩; omega
      · obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hxI; obtain ⟨z2, hz2, rfl⟩ := Finset.mem_image.mp hyI
        exact hIind z1 hz1 z2 hz2 hadj
    have hle := hind J hJind; rw [Finset.card_union_of_disjoint hWJ, hIinj] at hle; exact hle
  -- 5-line Turán impossibility when |Supp(W)| <= 2 ({s0, s0 + 1}) and W.card + 2 = hi and k ∈ {5, 6, 7}:
  have hturan2 : ∀ (W : Finset V) (s0 : Fin L), W ⊆ S → W.card + 2 = hi →
      (∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj x y) →
      (Finset.univ.filter (fun z : Fin L => 1 ≤ degW W z)) ⊆ {s0, s0 + ⟨1, by omega⟩} →
      ((k = 5 ∧ eO ≤ 26) ∨ (k = 6 ∧ eO ≤ 39) ∨ (k = 7 ∧ eO ≤ 52)) → False :=
    fun W s0 hWS hW2 hWind hWsub hk567 =>
      asym_dfly_dp2_turan2 hk hfinj hcyc S W s0 hi hWS hW2 hWind hWsub (hR_indep W hWS hWind) hk567
  refine ⟨fun hBhi => ?_, fun hBhi1 heO_lt => ?_, fun hBhi2 hAeqB hk567 => ?_⟩
  · -- Case 1: B.card = hi -> R = univ \ SuppB has |R| >= L - 7 >= 6 >= 1, contradicting alpha(G) <= hi!
    let R := (Finset.univ : Finset (Fin L)) \ SuppB
    have hRcard : 1 ≤ R.card := by
      have h7 : SuppB.card ≤ 7 := hstB.1
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ SuppB)
      rw [Finset.card_univ, Fintype.card_fin] at this
      change R.card + SuppB.card = L at this; omega
    obtain ⟨z, hzR⟩ := Finset.card_pos.mp hRcard
    have h1 := hR_indep B Finset.subset_union_right hBind {z} (Finset.singleton_subset_iff.mpr hzR)
      (fun a ha b hb hadj => by rw [Finset.mem_singleton] at ha hb; subst ha; subst hb; exact G.loopless.irrefl _ hadj)
    simp at h1; omega
  · -- Case 2: B.card + 1 = hi and eO < (L - 4) * (L - 5) / 2 -> eB <= B.card + 4!
    by_contra hgt; push Not at hgt
    obtain ⟨sB, hSBsub, _⟩ := hstB.2.2 hgt
    have hSB4 : SuppB.card ≤ 4 := by
      have h4 : ({sB, sB + ⟨1, by omega⟩, sB + ⟨2, by omega⟩, sB + ⟨3, by omega⟩} : Finset (Fin L)).card ≤ 4 := by
        have := Finset.card_insert_le sB {sB + ⟨1, by omega⟩, sB + ⟨2, by omega⟩, sB + ⟨3, by omega⟩}
        have := Finset.card_insert_le (sB + ⟨1, by omega⟩) {sB + ⟨2, by omega⟩, sB + ⟨3, by omega⟩}
        have := Finset.card_le_two (a := sB + ⟨2, by omega⟩) (b := sB + ⟨3, by omega⟩); omega
      exact le_trans (Finset.card_le_card hSBsub) h4
    let R := (Finset.univ : Finset (Fin L)) \ SuppB
    have hRcard : L - 4 ≤ R.card := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ SuppB)
      rw [Finset.card_univ, Fintype.card_fin] at this
      change R.card + SuppB.card = L at this; omega
    have hRclique : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → G.Adj (f (dbl a)) (f (dbl b)) := fun a ha b hb hab => by
      by_contra hnadj
      have h1 := hR_indep B Finset.subset_union_right hBind {a, b}
        (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
        (fun x hx y hy hadj => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact G.loopless.irrefl _ hadj
          · exact hnadj hadj
          · exact hnadj hadj.symm
          · exact G.loopless.irrefl _ hadj)
      rw [Finset.card_pair hab] at h1; omega
    have heO_ge : R.card * (R.card - 1) ≤ 2 * eO := by
      let H := G.induce (Oset : Set V)
      have hsum := H.sum_degrees_eq_twice_card_edges
      let Rimg : Finset ↑Oset := R.image (fun z => ⟨f (dbl z), Finset.mem_image.mpr ⟨dbl z, Finset.mem_univ _, rfl⟩⟩)
      have hRimg_c : Rimg.card = R.card := Finset.card_image_of_injective _ (fun a b h => hdbl_bij.1 (hfinj (congrArg Subtype.val h)))
      have hdeg_ge : ∀ x ∈ Rimg, R.card - 1 ≤ H.degree x := fun x hx => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        rw [← H.card_neighborFinset_eq_degree]
        calc R.card - 1 = (R.erase a).card := (Finset.card_erase_of_mem ha).symm
          _ ≤ (H.neighborFinset _).card := by
            refine Finset.card_le_card_of_injOn (fun b => ⟨f (dbl b), Finset.mem_image.mpr ⟨dbl b, Finset.mem_univ _, rfl⟩⟩) ?_ ?_
            · intro b hb; simp only [Finset.mem_coe, Finset.mem_erase] at hb
              simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset]; exact hRclique a ha b hb.2 hb.1.symm
            · intro b1 _ b2 _ h; exact hdbl_bij.1 (hfinj (congrArg Subtype.val h))
      have h1 : R.card * (R.card - 1) ≤ ∑ x ∈ Rimg, H.degree x := by
        calc R.card * (R.card - 1) = Rimg.card * (R.card - 1) := by rw [hRimg_c]
          _ = ∑ _x ∈ Rimg, (R.card - 1) := by simp
          _ ≤ ∑ x ∈ Rimg, H.degree x := Finset.sum_le_sum hdeg_ge
      have h2 : ∑ x ∈ Rimg, H.degree x ≤ ∑ x : ↑Oset, H.degree x := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have h3 : R.card * (R.card - 1) ≤ 2 * H.edgeFinset.card := le_trans h1 (le_trans h2 hsum.le)
      exact h3
    have hmul : (2 * k - 1) * (2 * k - 2) ≤ R.card * (R.card - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · exact asym_dfly_dp2_case3 hk hno hfinj hcyc A B hdisj hdisjO hA_lo hAB hdegA hdegB hApos hBpos hi hind hAind hBind hBhi2 hAeqB hk567

private def maxIndPath19D (ok : ℕ → Bool) (lo : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, dp0, dp1 => max dp0 dp1
  | n + 1, dp0, dp1 =>
    maxIndPath19D ok (lo + 1) n (max dp0 dp1) (if ok lo then dp0 + 1 else dp0)

private def maxIndCyc19D (ok : ℕ → Bool) : ℕ :=
  max (maxIndPath19D ok 1 18 0 0) (if ok 0 then maxIndPath19D ok 2 16 1 1 else 0)

private def check19FD (F4 : List ℕ) (chosen : List ℕ) : Bool :=
  maxIndCyc19D (fun j => chosen.all (fun a => F4.all (fun f => ((a + f) % 19) != j))) <= 4

private def bt19D_5 (F4 : List ℕ) : ℕ → Bool → List ℕ → Bool
  | 0, _, chosen => if chosen.length < 5 then true else check19FD F4 chosen
  | rem + 1, last, chosen =>
    let idx := 18 - (rem + 1)
    if chosen.length == 5 then check19FD F4 chosen
    else if chosen.length + (rem + 1 + (if last then 0 else 1)) / 2 < 5 then true
    else bt19D_5 F4 rem false chosen && (if last then true else bt19D_5 F4 rem true (idx :: chosen))

private lemma maxIndPath19D_sound (ok : ℕ → Bool) (lo : ℕ) :
    ∀ (n : ℕ) (S : Finset ℕ) (dp0 dp1 : ℕ),
      (∀ i ∈ S, lo ≤ i ∧ i < lo + n) → (∀ i ∈ S, ok i = true) → (∀ i ∈ S, i + 1 ∉ S) →
      S.card + (if lo ∈ S then dp0 else max dp0 dp1) ≤ maxIndPath19D ok lo n dp0 dp1 := by
  intro n; induction n generalizing lo with
  | zero =>
    intro S dp0 dp1 hrg _ _
    have hemp : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => by have := hrg i hi; omega)
    subst hemp; simp [maxIndPath19D]
  | succ n ih =>
    intro S dp0 dp1 hrg hok hnc
    dsimp only [maxIndPath19D]
    by_cases hlo : lo ∈ S
    · have hoklo := hok lo hlo; have hlo1 := hnc lo hlo
      let S' := S.erase lo
      have hS'c : S'.card + 1 = S.card := by rw [Finset.card_erase_of_mem hlo]; have := Finset.card_pos.mpr ⟨lo, hlo⟩; omega
      have hih := ih (lo + 1) S' (max dp0 dp1) (dp0 + 1)
        (fun i hi => by have := hrg i (Finset.mem_erase.mp hi).2; have hne := (Finset.mem_erase.mp hi).1; omega)
        (fun i hi => hok i (Finset.mem_erase.mp hi).2)
        (fun i hi h1 => hnc i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp h1).2)
      have hlo1' : lo + 1 ∉ S' := fun h => hlo1 (Finset.mem_erase.mp h).2
      simp only [hoklo, ↓reduceIte, hlo, hlo1'] at hih ⊢
      have := le_max_right (max dp0 dp1) (dp0 + 1); omega
    · have hih := ih (lo + 1) S (max dp0 dp1) (if ok lo then dp0 + 1 else dp0)
        (fun i hi => by have := hrg i hi; have : i ≠ lo := fun h => hlo (h ▸ hi); omega) hok hnc
      simp only [hlo, ↓reduceIte] at hih ⊢
      have := le_max_left (max dp0 dp1) (if ok lo then dp0 + 1 else dp0)
      split_ifs at hih ⊢ <;> omega

private lemma maxIndCyc19D_sound (ok : ℕ → Bool) (S : Finset ℕ)
    (hrg : ∀ i ∈ S, i < 19) (hok : ∀ i ∈ S, ok i = true) (hnc : ∀ i ∈ S, (i + 1) % 19 ∉ S) :
    S.card ≤ maxIndCyc19D ok := by
  dsimp only [maxIndCyc19D]
  by_cases h0 : 0 ∈ S
  · have hok0 := hok 0 h0; have hn1 := hnc 0 h0; have hn18 : 18 ∉ S := fun h18 => hnc 18 h18 (by simpa using h0)
    let S' := S.erase 0
    have hS'c : S'.card + 1 = S.card := by rw [Finset.card_erase_of_mem h0]; have := Finset.card_pos.mpr ⟨0, h0⟩; omega
    have h1 := maxIndPath19D_sound ok 2 16 S' 1 1
      (fun i hi => by have := hrg i (Finset.mem_erase.mp hi).2; have hne0 := (Finset.mem_erase.mp hi).1
                      have hne1 : i ≠ 1 := fun h => hn1 (by simpa [h] using (Finset.mem_erase.mp hi).2)
                      have hne18 : i ≠ 18 := fun h => hn18 (h ▸ (Finset.mem_erase.mp hi).2); omega)
      (fun i hi => hok i (Finset.mem_erase.mp hi).2)
      (fun i hi h1 => by have := hrg i (Finset.mem_erase.mp hi).2; have hne18 : i ≠ 18 := fun h => hn18 (h ▸ (Finset.mem_erase.mp hi).2)
                         exact hnc i (Finset.mem_erase.mp hi).2 (by rw [Nat.mod_eq_of_lt (by omega)]; exact (Finset.mem_erase.mp h1).2))
    simp only [hok0, ↓reduceIte] at h1 ⊢; split_ifs at h1 <;> omega
  · have h1 := maxIndPath19D_sound ok 1 18 S 0 0
      (fun i hi => by have := hrg i hi; have : i ≠ 0 := fun h => h0 (h ▸ hi); omega) hok
      (fun i hi h1 => by have := hrg i hi; by_cases h18 : i = 18; · subst h18; have := hrg 19 h1; omega
                         · exact hnc i hi (by rwa [Nat.mod_eq_of_lt (by omega)]))
    split_ifs at h1 <;> omega

private lemma bt19D_5_sound (F : List ℕ) (hbt : bt19D_5 (F.map (fun r => (5 * r) % 19)) 17 true [0] = true)
    (A B : Finset (ZMod 19)) (hno4A : ∀ x ∈ A, x + 4 ∉ A) (hno4B : ∀ y ∈ B, y + 4 ∉ B)
    (hforb : ∀ x ∈ A, ∀ y ∈ B, ∀ r ∈ F, y ≠ x + (r : ZMod 19)) (hA5 : 5 ≤ A.card) (hB5 : 5 ≤ B.card) : False := by
  let F4 := F.map (fun r => (5 * r) % 19)
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  let As := A.image (fun x => x - a0); let Bs := B.image (fun y => y - a0)
  have h0As : (0 : ZMod 19) ∈ As := Finset.mem_image.mpr ⟨a0, ha0, sub_self a0⟩
  have hAsc : As.card = A.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have hBsc : Bs.card = B.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have h45 : (5 : ZMod 19) * 4 = 1 := by decide
  have hmul4_inj : ∀ i j : ℕ, i < 19 → j < 19 → ((4 * i : ℕ) : ZMod 19) = ((4 * j : ℕ) : ZMod 19) → i = j := fun i j hi hj h => by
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
  have hSA_card : SA.card = As.card := Finset.card_bij (fun i _ => ((4 * i : ℕ) : ZMod 19)) (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun a ha b hb h => hmul4_inj a b (Finset.mem_range.mp (Finset.mem_filter.mp ha).1) (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) h)
    (fun z hz => ⟨(5 * z).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat, ← mul_assoc, show (4 : ZMod 19) * 5 = 1 by decide, one_mul]; exact hz⟩,
      by rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat, ← mul_assoc, show (4 : ZMod 19) * 5 = 1 by decide, one_mul]⟩)
  have hSB_card : SB.card = Bs.card := Finset.card_bij (fun i _ => ((4 * i : ℕ) : ZMod 19)) (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun a ha b hb h => hmul4_inj a b (Finset.mem_range.mp (Finset.mem_filter.mp ha).1) (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) h)
    (fun z hz => ⟨(5 * z).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat, ← mul_assoc, show (4 : ZMod 19) * 5 = 1 by decide, one_mul]; exact hz⟩,
      by rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat, ← mul_assoc, show (4 : ZMod 19) * 5 = 1 by decide, one_mul]⟩)
  have h0SA : 0 ∈ SA := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using h0As⟩
  have hSAnc : ∀ i ∈ SA, (i + 1) % 19 ∉ SA := fun i hi h1 => by
    obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).2
    have h4 : (((4 * ((i + 1) % 19) : ℕ) : ZMod 19)) = ((4 * i : ℕ) : ZMod 19) + 4 := by
      rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
    exact hno4A a ha (by convert hb using 1; linear_combination hae - hbe - h4)
  have hSBnc : ∀ j ∈ SB, (j + 1) % 19 ∉ SB := fun j hj h1 => by
    obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).2
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).2
    have h4 : (((4 * ((j + 1) % 19) : ℕ) : ZMod 19)) = ((4 * j : ℕ) : ZMod 19) + 4 := by
      rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
    exact hno4B a ha (by convert hb using 1; linear_combination hae - hbe - h4)
  have hn18 : 18 ∉ SA := fun h18 => hSAnc 18 h18 (by simpa using h0SA)
  have hcheck_false : ∀ chosen : List ℕ, (∀ i ∈ chosen, i ∈ SA) → check19FD F4 chosen = true → False := fun chosen hch hck => by
    dsimp only [check19FD] at hck
    have hle4 : maxIndCyc19D (fun j => chosen.all (fun a => F4.all (fun f => ((a + f) % 19) != j))) ≤ 4 := of_decide_eq_true hck
    have hok : ∀ j ∈ SB, chosen.all (fun a => F4.all (fun f => ((a + f) % 19) != j)) = true := fun j hj => by
      rw [List.all_eq_true]; intro a ha; rw [List.all_eq_true]; intro f hf; simp only [bne_iff_ne, ne_eq]; intro heq
      obtain ⟨r, hrF, rfl⟩ := List.mem_map.mp hf
      obtain ⟨x, hxA, hxe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hch a ha)).2
      obtain ⟨y, hyB, hye⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).2
      have h4j : ((4 * j : ℕ) : ZMod 19) = ((4 * a : ℕ) : ZMod 19) + (r : ZMod 19) := by
        rw [← heq, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul,
            Nat.cast_ofNat, Nat.cast_ofNat, mul_add, ← mul_assoc, show (4 : ZMod 19) * 5 = 1 by decide, one_mul]
      exact hforb x hxA y hyB r hrF (by linear_combination hye - hxe + h4j)
    have := maxIndCyc19D_sound _ SB (fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hok hSBnc; omega
  have hmain : ∀ (rem : ℕ) (last : Bool) (chosen : List ℕ), rem ≤ 17 → chosen.Nodup →
      (last = true → (18 - rem) ∉ SA) → (∀ i, i ∈ chosen ↔ i ∈ SA ∧ i < 18 - rem) →
      bt19D_5 F4 rem last chosen = true → False := by
    intro rem; induction rem with
    | zero =>
      intro last chosen _ hnd _ hmem hbt'
      have hlen : chosen.length = SA.card := by
        have hset : chosen.toFinset = SA := by
          ext i; rw [List.mem_toFinset, hmem]
          exact ⟨fun h => h.1, fun h => ⟨h, by have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; have : i ≠ 18 := fun he => hn18 (he ▸ h); omega⟩⟩
        rw [← hset, List.toFinset_card_of_nodup hnd]
      simp only [bt19D_5, show ¬ (chosen.length < 5) by omega, ↓reduceIte] at hbt'
      exact hcheck_false chosen (fun i hi => (hmem i).mp hi |>.1) hbt'
    | succ rem ih =>
      intro last chosen hrem hnd hlast hmem hbt'
      let idx := 18 - (rem + 1)
      by_cases hlen5 : chosen.length = 5
      · simp only [bt19D_5, show (chosen.length == 5) = true from beq_iff_eq.mpr hlen5, ↓reduceIte] at hbt'
        exact hcheck_false chosen (fun i hi => (hmem i).mp hi |>.1) hbt'
      · have hlen_lt : chosen.length = (SA.filter (fun i => i < idx)).card := by
          have hset : chosen.toFinset = SA.filter (fun i => i < idx) := by ext i; rw [List.mem_toFinset, Finset.mem_filter, hmem]
          rw [← hset, List.toFinset_card_of_nodup hnd]
        have hrem_card : (SA.filter (fun i => ¬ i < idx)).card ≤ (rem + 1 + (if last then 0 else 1)) / 2 := by
          let R := SA.filter (fun i => ¬ i < idx)
          have hRnc : ∀ i ∈ R, i + 1 ∉ R := fun i hi h1 => by
            have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
            have : i ≠ 18 := fun h => hn18 (h ▸ (Finset.mem_filter.mp hi).1)
            exact hSAnc i (Finset.mem_filter.mp hi).1 (by rw [Nat.mod_eq_of_lt (by omega)]; exact (Finset.mem_filter.mp h1).1)
          have hdisjR : Disjoint R (R.image (· + 1)) := Finset.disjoint_left.mpr (fun z hz1 hz2 => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz2; exact hRnc i hi hz1)
          have hloR : ∀ i ∈ R, (if last then idx + 1 else idx) ≤ i ∧ i < 18 := fun i hi => by
            have hiSA := (Finset.mem_filter.mp hi).1; have hge := (Finset.mem_filter.mp hi).2
            have := Finset.mem_range.mp (Finset.mem_filter.mp hiSA).1; have : i ≠ 18 := fun h => hn18 (h ▸ hiSA)
            split_ifs with hl
            · have : i ≠ idx := fun h => hlast hl (by convert hiSA using 1; omega); omega
            · omega
          have hsub : R ∪ R.image (· + 1) ⊆ Finset.Ico (if last then idx + 1 else idx) 19 := fun z hz => by
            rcases Finset.mem_union.mp hz with h | h
            · have := hloR z h; exact Finset.mem_Ico.mpr ⟨this.1, by omega⟩
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h; have := hloR i hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisjR, Finset.card_image_of_injective _ (add_left_injective 1), Nat.card_Ico] at hc
          change R.card ≤ (rem + 1 + if last = true then 0 else 1) / 2; split_ifs at hc ⊢ <;> omega
        have hsplit := Finset.card_filter_add_card_filter_not (s := SA) (p := fun i => i < idx)
        have hnot_pr : ¬ (chosen.length + (rem + 1 + (if last then 0 else 1)) / 2 < 5) := by omega
        have hneq5 : (chosen.length == 5) = false := beq_eq_false_iff_ne.mpr hlen5
        simp only [bt19D_5, hneq5, hnot_pr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hbt'
        by_cases hidx : idx ∈ SA
        · have hlastf : last = false := by cases last; rfl; exact absurd hidx (hlast rfl)
          have hbt2 := hbt'.2; change (if last then true else bt19D_5 F4 rem true (idx :: chosen)) = true at hbt2
          simp only [hlastf, Bool.false_eq_true, ↓reduceIte] at hbt2
          have hnot_in : idx ∉ chosen := fun h => by have := ((hmem idx).mp h).2; omega
          exact ih true (idx :: chosen) (by omega) (List.nodup_cons.mpr ⟨hnot_in, hnd⟩)
            (fun _ => by have h := hSAnc idx hidx; rwa [Nat.mod_eq_of_lt (by omega), show idx + 1 = 18 - rem by omega] at h)
            (fun i => by simp only [List.mem_cons, hmem]; constructor
                         · rintro (rfl | ⟨h1, h2⟩); exact ⟨hidx, by omega⟩; exact ⟨h1, by omega⟩
                         · rintro ⟨h1, h2⟩; by_cases hie : i = idx; exact Or.inl hie; exact Or.inr ⟨h1, by omega⟩) hbt2
        · exact ih false chosen (by omega) hnd (fun h => Bool.noConfusion h)
            (fun i => by rw [hmem]; constructor
                         · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
                         · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; by_contra hge; have : idx = i := (by omega); exact hidx (this ▸ h1)) hbt'.1
  exact hmain 17 true [0] (le_refl 17) (by simp) (fun _ => by have := hSAnc 0 h0SA; simpa using this)
    (fun i => by simp only [List.mem_singleton]; exact ⟨fun h => h ▸ ⟨h0SA, by omega⟩, fun ⟨_, h2⟩ => by omega⟩) hbt

private lemma bt19D_same : bt19D_5 ([6, 8, 9, 10, 11, 13].map (fun r => (5 * r) % 19)) 17 true [0] = true := by decide
private lemma bt19D_opp : bt19D_5 ([7, 8, 9, 10, 11, 12].map (fun r => (5 * r) % 19)) 17 true [0] = true := by decide

/-- **Sharp `L = 19, d = 2` (`C_17`-free) `a = 4, b = 4` AsymDFLY Bound:** `e(A, O) + e(B, O) <= 40`. -/
theorem dfly_L19_44 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph 17 ⊑ G))
    {f : Fin 19 → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin 19, G.Adj (f i) (f (i + 1)))
    (A B : Finset V) (hdisj : Disjoint A B)
    (hdisjO : ∀ u ∈ A ∪ B, ∀ i : Fin 19, u ≠ f i)
    (hA4 : A.card = 4) (hB4 : B.card = 4)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) :
    ∑ u ∈ A, (Finset.univ.filter (fun x : Fin 19 => G.Adj u (f x))).card +
    ∑ v ∈ B, (Finset.univ.filter (fun x : Fin 19 => G.Adj v (f x))).card ≤ 40 := by
  let S := A ∪ B
  have hScard : S.card = 8 := by rw [Finset.card_union_of_disjoint hdisj]; omega
  let degO : V → ℕ := fun u => (Finset.univ.filter (fun x : Fin 19 => G.Adj u (f x))).card
  have hpaths := asym_dfly_induce_paths A B hdisj (by omega) (by omega) hdegA hdegB
  obtain ⟨u0, hu0S, hu0_max⟩ := Finset.exists_max_image S degO (Finset.card_pos.mp (by omega))
  let S1 := S.erase u0
  have hS1c : S1.card = 7 := by rw [Finset.card_erase_of_mem hu0S]; omega
  obtain ⟨v0, hv0S1, hv0_max⟩ := Finset.exists_max_image S1 degO (Finset.card_pos.mp (by omega))
  have hv0S := (Finset.mem_erase.mp hv0S1).2; have hv0_ne := (Finset.mem_erase.mp hv0S1).1
  let toFin : ZMod 19 → Fin 19 := fun z => ⟨z.val, ZMod.val_lt z⟩
  have htoFin_add : ∀ (z : ZMod 19) (r : ℕ) (hr : r < 19), toFin (z + (r : ZMod 19)) = toFin z + ⟨r, hr⟩ := fun z r hr => by
    apply Fin.ext; dsimp only [toFin]; rw [ZMod.val_add, Fin.val_add, ZMod.val_natCast_of_lt hr]
  let Az : Finset (ZMod 19) := Finset.univ.filter (fun z => G.Adj u0 (f (toFin z)))
  let Bz : Finset (ZMod 19) := Finset.univ.filter (fun z => G.Adj v0 (f (toFin z)))
  have hcardZ : ∀ w : V, (Finset.univ.filter (fun z : ZMod 19 => G.Adj w (f (toFin z)))).card = degO w := fun w =>
    Finset.card_bij (fun z _ => toFin z) (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
      (fun _ _ _ _ h => ZMod.val_injective 19 (congrArg Fin.val h))
      (fun x hx => ⟨(x.val : ZMod 19), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        convert (Finset.mem_filter.mp hx).2 using 2; apply Fin.ext; exact ZMod.val_natCast_of_lt x.isLt⟩,
        by apply Fin.ext; exact ZMod.val_natCast_of_lt x.isLt⟩)
  have hno4 : ∀ w ∈ S, ∀ x ∈ (Finset.univ.filter (fun z : ZMod 19 => G.Adj w (f (toFin z)))),
      x + 4 ∉ (Finset.univ.filter (fun z : ZMod 19 => G.Adj w (f (toFin z)))) := fun w hw x hx hx4 => by
    have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp hx4).2
    have h4eq : toFin (x + 4) = toFin x + ⟨4, by omega⟩ := by simpa using htoFin_add x 4 (by omega)
    rw [h4eq] at h2
    exact single_no_gap_d2 (k := 8) (d := 2) (by omega) (by omega) hno hfinj hcyc (hdisjO w hw) h1 h2
  have hu0_le9 : degO u0 ≤ 9 := by
    have hdisj4 : Disjoint Az (Az.image (· + 4)) := Finset.disjoint_left.mpr (fun z hz1 hz2 => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz2; exact hno4 u0 hu0S x hx hz1)
    have hle := Finset.card_le_univ (Az ∪ Az.image (· + 4))
    rw [Finset.card_union_of_disjoint hdisj4, Finset.card_image_of_injective _ (add_left_injective (4 : ZMod 19)),
        ZMod.card, hcardZ u0] at hle; omega
  have hforb_path : ∀ l : ℕ, 1 ≤ l → l ≤ 12 →
      (GraphLib.HasPath (G.induce (S : Set V)) ⟨u0, hu0S⟩ ⟨v0, hv0S⟩ l ∧
       GraphLib.HasPath (G.induce (S : Set V)) ⟨v0, hv0S⟩ ⟨u0, hu0S⟩ l) →
      ∀ x ∈ Az, ∀ y ∈ Bz, y ≠ x + ((l + 4 : ℕ) : ZMod 19) ∧ y ≠ x + ((15 - l : ℕ) : ZMod 19) := by
    intro l hl1 hl12 ⟨hp1, hp2⟩ x hx y hy
    have hux := (Finset.mem_filter.mp hx).2; have hvy := (Finset.mem_filter.mp hy).2
    refine ⟨fun heq => ?_, fun heq => ?_⟩
    · have hyf : toFin y = toFin x + ⟨l + 4, by omega⟩ := by rw [heq]; exact htoFin_add x (l + 4) (by omega)
      exact hno (cycle_of_path_and_arc (L := 19) (n := 17) (l := l) (r := l + 4)
        (by omega) (by omega) (by omega) (by omega) (by omega) hfinj hcyc hdisjO hp1 hyf hux hvy)
    · have hxf : toFin x = toFin y + ⟨l + 4, by omega⟩ := by
        have hx' : x = y + ((l + 4 : ℕ) : ZMod 19) := by
          have h19 : ((15 - l : ℕ) : ZMod 19) + ((l + 4 : ℕ) : ZMod 19) = 0 := by
            rw [← Nat.cast_add, show 15 - l + (l + 4) = 19 by omega, ZMod.natCast_self]
          linear_combination -heq - h19
        rw [hx']; exact htoFin_add y (l + 4) (by omega)
      exact hno (cycle_of_path_and_arc (L := 19) (n := 17) (l := l) (r := l + 4)
        (by omega) (by omega) (by omega) (by omega) (by omega) hfinj hcyc hdisjO hp2 hxf hvy hux)
  have hv0_le4 : degO v0 ≤ 4 := by
    by_contra hgt; push Not at hgt
    have hv0_le_u0 : degO v0 ≤ degO u0 := hu0_max v0 hv0S
    have hA5 : 5 ≤ Az.card := by rw [hcardZ u0]; omega
    have hB5 : 5 ≤ Bz.card := by rw [hcardZ v0]; omega
    have hne_sub : (⟨u0, hu0S⟩ : ↑S) ≠ ⟨v0, hv0S⟩ := fun h => hv0_ne (congrArg Subtype.val h).symm
    rcases Finset.mem_union.mp hu0S with huA | huB <;> rcases Finset.mem_union.mp hv0S with hvA | hvB
    · refine bt19D_5_sound [6, 8, 9, 10, 11, 13] bt19D_same Az Bz (hno4 u0 hu0S) (hno4 v0 hv0S) (fun x hx y hy r hr => ?_) hA5 hB5
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hforb_path 2 (by omega) (by omega) ⟨hpaths.1 _ _ huA hvA hne_sub 2 (by omega) (by omega) (by omega), hpaths.1 _ _ hvA huA hne_sub.symm 2 (by omega) (by omega) (by omega)⟩ x hx y hy).1
      · exact (hforb_path 4 (by omega) (by omega) ⟨hpaths.1 _ _ huA hvA hne_sub 4 (by omega) (by omega) (by omega), hpaths.1 _ _ hvA huA hne_sub.symm 4 (by omega) (by omega) (by omega)⟩ x hx y hy).1
      · exact (hforb_path 6 (by omega) (by omega) ⟨hpaths.1 _ _ huA hvA hne_sub 6 (by omega) (by omega) (by omega), hpaths.1 _ _ hvA huA hne_sub.symm 6 (by omega) (by omega) (by omega)⟩ x hx y hy).2
      · exact (hforb_path 6 (by omega) (by omega) ⟨hpaths.1 _ _ huA hvA hne_sub 6 (by omega) (by omega) (by omega), hpaths.1 _ _ hvA huA hne_sub.symm 6 (by omega) (by omega) (by omega)⟩ x hx y hy).1
      · exact (hforb_path 4 (by omega) (by omega) ⟨hpaths.1 _ _ huA hvA hne_sub 4 (by omega) (by omega) (by omega), hpaths.1 _ _ hvA huA hne_sub.symm 4 (by omega) (by omega) (by omega)⟩ x hx y hy).2
      · exact (hforb_path 2 (by omega) (by omega) ⟨hpaths.1 _ _ huA hvA hne_sub 2 (by omega) (by omega) (by omega), hpaths.1 _ _ hvA huA hne_sub.symm 2 (by omega) (by omega) (by omega)⟩ x hx y hy).2
    · refine bt19D_5_sound [7, 8, 9, 10, 11, 12] bt19D_opp Az Bz (hno4 u0 hu0S) (hno4 v0 hv0S) (fun x hx y hy r hr => ?_) hA5 hB5
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hforb_path 3 (by omega) (by omega) ⟨hpaths.2.2.1 _ _ huA hvB 3 (by omega) (by omega) (by omega), hpaths.2.2.2 _ _ hvB huA 3 (by omega) (by omega) (by omega)⟩ x hx y hy).1
      · exact (hforb_path 7 (by omega) (by omega) ⟨hpaths.2.2.1 _ _ huA hvB 7 (by omega) (by omega) (by omega), hpaths.2.2.2 _ _ hvB huA 7 (by omega) (by omega) (by omega)⟩ x hx y hy).2
      · exact (hforb_path 5 (by omega) (by omega) ⟨hpaths.2.2.1 _ _ huA hvB 5 (by omega) (by omega) (by omega), hpaths.2.2.2 _ _ hvB huA 5 (by omega) (by omega) (by omega)⟩ x hx y hy).1
      · exact (hforb_path 5 (by omega) (by omega) ⟨hpaths.2.2.1 _ _ huA hvB 5 (by omega) (by omega) (by omega), hpaths.2.2.2 _ _ hvB huA 5 (by omega) (by omega) (by omega)⟩ x hx y hy).2
      · exact (hforb_path 7 (by omega) (by omega) ⟨hpaths.2.2.1 _ _ huA hvB 7 (by omega) (by omega) (by omega), hpaths.2.2.2 _ _ hvB huA 7 (by omega) (by omega) (by omega)⟩ x hx y hy).1
      · exact (hforb_path 3 (by omega) (by omega) ⟨hpaths.2.2.1 _ _ huA hvB 3 (by omega) (by omega) (by omega), hpaths.2.2.2 _ _ hvB huA 3 (by omega) (by omega) (by omega)⟩ x hx y hy).2
    · refine bt19D_5_sound [7, 8, 9, 10, 11, 12] bt19D_opp Az Bz (hno4 u0 hu0S) (hno4 v0 hv0S) (fun x hx y hy r hr => ?_) hA5 hB5
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hforb_path 3 (by omega) (by omega) ⟨hpaths.2.2.2 _ _ huB hvA 3 (by omega) (by omega) (by omega), hpaths.2.2.1 _ _ hvA huB 3 (by omega) (by omega) (by omega)⟩ x hx y hy).1
      · exact (hforb_path 7 (by omega) (by omega) ⟨hpaths.2.2.2 _ _ huB hvA 7 (by omega) (by omega) (by omega), hpaths.2.2.1 _ _ hvA huB 7 (by omega) (by omega) (by omega)⟩ x hx y hy).2
      · exact (hforb_path 5 (by omega) (by omega) ⟨hpaths.2.2.2 _ _ huB hvA 5 (by omega) (by omega) (by omega), hpaths.2.2.1 _ _ hvA huB 5 (by omega) (by omega) (by omega)⟩ x hx y hy).1
      · exact (hforb_path 5 (by omega) (by omega) ⟨hpaths.2.2.2 _ _ huB hvA 5 (by omega) (by omega) (by omega), hpaths.2.2.1 _ _ hvA huB 5 (by omega) (by omega) (by omega)⟩ x hx y hy).2
      · exact (hforb_path 7 (by omega) (by omega) ⟨hpaths.2.2.2 _ _ huB hvA 7 (by omega) (by omega) (by omega), hpaths.2.2.1 _ _ hvA huB 7 (by omega) (by omega) (by omega)⟩ x hx y hy).1
      · exact (hforb_path 3 (by omega) (by omega) ⟨hpaths.2.2.2 _ _ huB hvA 3 (by omega) (by omega) (by omega), hpaths.2.2.1 _ _ hvA huB 3 (by omega) (by omega) (by omega)⟩ x hx y hy).2
    · refine bt19D_5_sound [6, 8, 9, 10, 11, 13] bt19D_same Az Bz (hno4 u0 hu0S) (hno4 v0 hv0S) (fun x hx y hy r hr => ?_) hA5 hB5
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hforb_path 2 (by omega) (by omega) ⟨hpaths.2.1 _ _ huB hvB hne_sub 2 (by omega) (by omega) (by omega), hpaths.2.1 _ _ hvB huB hne_sub.symm 2 (by omega) (by omega) (by omega)⟩ x hx y hy).1
      · exact (hforb_path 4 (by omega) (by omega) ⟨hpaths.2.1 _ _ huB hvB hne_sub 4 (by omega) (by omega) (by omega), hpaths.2.1 _ _ hvB huB hne_sub.symm 4 (by omega) (by omega) (by omega)⟩ x hx y hy).1
      · exact (hforb_path 6 (by omega) (by omega) ⟨hpaths.2.1 _ _ huB hvB hne_sub 6 (by omega) (by omega) (by omega), hpaths.2.1 _ _ hvB huB hne_sub.symm 6 (by omega) (by omega) (by omega)⟩ x hx y hy).2
      · exact (hforb_path 6 (by omega) (by omega) ⟨hpaths.2.1 _ _ huB hvB hne_sub 6 (by omega) (by omega) (by omega), hpaths.2.1 _ _ hvB huB hne_sub.symm 6 (by omega) (by omega) (by omega)⟩ x hx y hy).1
      · exact (hforb_path 4 (by omega) (by omega) ⟨hpaths.2.1 _ _ huB hvB hne_sub 4 (by omega) (by omega) (by omega), hpaths.2.1 _ _ hvB huB hne_sub.symm 4 (by omega) (by omega) (by omega)⟩ x hx y hy).2
      · exact (hforb_path 2 (by omega) (by omega) ⟨hpaths.2.1 _ _ huB hvB hne_sub 2 (by omega) (by omega) (by omega), hpaths.2.1 _ _ hvB huB hne_sub.symm 2 (by omega) (by omega) (by omega)⟩ x hx y hy).2
  have hsum_eq : ∑ u ∈ A, degO u + ∑ v ∈ B, degO v = degO u0 + ∑ u ∈ S1, degO u := by
    rw [← Finset.sum_union hdisj, ← Finset.add_sum_erase S degO hu0S]
  have hrest : ∑ u ∈ S1, degO u ≤ S1.card * 4 := by
    calc ∑ u ∈ S1, degO u ≤ ∑ _u ∈ S1, 4 := Finset.sum_le_sum (fun u hu => le_trans (hv0_max u hu) hv0_le4)
      _ = S1.card * 4 := by simp
  change ∑ u ∈ A, degO u + ∑ v ∈ B, degO v ≤ 40
  omega

end OddShiftDFLY

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro m k d hk hd hdev G _ hno f hfinj hcyc A B hdisj hdisjO hA3 hAB hdegA hdegB
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hA_lo
    exact OddShiftDFLY.asym_dfly_cross_hi_a_any hk hd hdev hno hfinj hcyc A B hdisj hdisjO hA_lo hAB hdegA hdegB
  · intro cap hcap
    exact OddShiftDFLY.asym_dfly_R_cluster_cap hk hd hdev hno hfinj hcyc A B hdisj hdisjO hA3 hAB hdegA hdegB cap hcap
  · intro hd2 hA_lo hApos hBpos
    subst hd2
    have hext : ∀ w : Fin m, w ∉ A ∪ B → (∀ i : Fin (2 * k + 3), w ≠ f i) →
        (∃ u ∈ A ∪ B, G.Adj w u) →
        (Finset.univ.filter (fun x : Fin (2 * k + 3) => G.Adj w (f x))).card ≤ 4 :=
      fun w hw1 hw2 hw3 =>
        OddShiftDFLY.asym_dfly_dp2_hi_a_ext_deg4 hk hno hfinj hcyc A B hdisj hdisjO hA_lo hAB hdegA hdegB hApos hBpos w hw1 hw2 hw3
    have hsh := OddShiftDFLY.asym_dfly_dp2_hi_a_sharp hk hno hfinj hcyc A B hdisj hdisjO hA_lo hAB hdegA hdegB hApos hBpos
    exact ⟨hext, hsh⟩
  · intro hk8 hd2 hA4 hB4
    subst hk8; subst hd2
    exact OddShiftDFLY.dfly_L19_44 hno hfinj hcyc A B hdisj hdisjO hA4 hB4 hdegA hdegB
