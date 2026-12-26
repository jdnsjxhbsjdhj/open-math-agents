import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
# Proof `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2`

Proves Voss-Zuluaga (1977) peeling on `Fin m` (`n >= 81` odd, `m >= n`) given the three classical
cycle theorems from `H1`.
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

end GraphLib


namespace GraphLib

open SimpleGraph Finset

def IsTwoConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ ∀ v : V, (G.induce {u : V | u ≠ v}).Connected

/-- Monotonicity of 2-connectivity under adding edges. -/
theorem isTwoConnected_mono {V : Type*} [Fintype V] {G G' : SimpleGraph V}
    (hle : G ≤ G') (h2c : IsTwoConnected G) : IsTwoConnected G' := by
  refine ⟨h2c.1, fun v => ?_⟩
  have hconn := h2c.2 v
  have : Nonempty ↑{u : V | u ≠ v} := hconn.nonempty
  refine SimpleGraph.Connected.mk (fun x y => ?_)
  obtain ⟨w⟩ := hconn.preconnected x y
  exact ⟨w.map (⟨id, fun h => hle h⟩ : G.induce {u | u ≠ v} →g G'.induce {u | u ≠ v})⟩

end GraphLib



/-
Shared Classical Extremal Cycle Backbone — Part 6: Voss-Zuluaga (1977) Longest Odd Cycle

Complete, self-contained, lint.py-compliant Lean 4.33.1 formalization of:
1. `exists_odd_cycle_of_not_isBipartite`: every finite non-bipartite graph contains an odd cycle.
2. `exists_two_disjoint_paths`: 2-path Menger for disjoint sets of size >= 2 in a 2-connected graph.
3. `exists_both_parity_paths`: every 2-connected non-bipartite graph has both an even and an odd
   path between any two distinct vertices.
4. `bip_xy_path_asym`: asymmetric bipartite (x, y)-path length lower bound.
5. `voss_sum`: parity-sum (x, y)-path theorem (`l0 + l1 >= 2d - 1` or bipartite or odd cycle >= 2d - 1).
6. `voss_zuluaga_odd_cycle`: every 2-connected non-bipartite graph on m >= 2k + 1 vertices (k >= 2)
   with minimum degree >= k + 1 contains an odd cycle of length >= 2k + 1.
-/

namespace GraphLib

open SimpleGraph Finset

/- ### Section 1: Odd Cycles, Minimal Paths, and 2-Path Menger -/

/-- A closed walk of minimum odd length yields an odd `cycleGraph L ⊑ G` with `3 <= L`. -/
theorem exists_odd_cycle_of_odd_closed_walk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hodd : ∃ L : ℕ, L % 2 = 1 ∧ ∃ u : V, ∃ w : G.Walk u u, w.length = L) :
    ∃ L : ℕ, 3 ≤ L ∧ L % 2 = 1 ∧ cycleGraph L ⊑ G := by
  classical
  let P : ℕ → Prop := fun L => L % 2 = 1 ∧ ∃ u : V, ∃ w : G.Walk u u, w.length = L
  have hex : ∃ L, P L := hodd
  let L := Nat.find hex
  have hPL : P L := Nat.find_spec hex
  have hmin : ∀ L' < L, ¬ P L' := fun L' hlt => Nat.find_min hex hlt
  obtain ⟨hLodd, u, w, hwlen⟩ := hPL
  have : NeZero L := ⟨by omega⟩
  have hL3 : 3 ≤ L := by
    by_contra hlt
    have hL1 : L = 1 := by omega
    cases w with
    | nil => simp at hwlen; omega
    | cons hadj w' =>
      cases w' with
      | nil => exact G.loopless.irrefl _ hadj
      | cons _ _ => simp at hwlen; omega
  let f : Fin L → V := fun i => w.getVert i.val
  have hfinj_lt : ∀ a b : Fin L, f a = f b → a.val < b.val → False := by
    intro a b hab hlt
    have hsub1_len : b.val - a.val < L := by omega
    have hsub1 : ∃ w1 : G.Walk (f a) (f a), w1.length = b.val - a.val := by
      let w_drop := w.drop a.val
      have hd_len : w_drop.length = L - a.val := by rw [Walk.drop_length, hwlen]
      let w_mid := w_drop.take (b.val - a.val)
      have hend : w_drop.getVert (b.val - a.val) = f b := by
        simp only [w_drop, f, Walk.drop_getVert]
        congr 1; omega
      have hwm_len : w_mid.length = b.val - a.val := by
        rw [Walk.take_length, hd_len]; omega
      refine ⟨w_mid.copy rfl (hend.trans hab.symm), by simp [hwm_len]⟩
    have hsub2_len : a.val + (L - b.val) < L := by omega
    have hsub2 : ∃ w2 : G.Walk u u, w2.length = a.val + (L - b.val) := by
      let w_pre := w.take a.val
      let w_suf := w.drop b.val
      have hpre_len : w_pre.length = a.val := by rw [Walk.take_length, hwlen]; omega
      have hsuf_len : w_suf.length = L - b.val := by rw [Walk.drop_length, hwlen]
      let w_suf' : G.Walk (w.getVert a.val) u := w_suf.copy hab.symm rfl
      refine ⟨w_pre.append w_suf', by simp [Walk.length_append, hpre_len, hsuf_len, w_suf']⟩
    by_cases hpar : (b.val - a.val) % 2 = 1
    · obtain ⟨w1, hw1⟩ := hsub1
      exact hmin (b.val - a.val) hsub1_len ⟨hpar, f a, w1, hw1⟩
    · have hpar2 : (a.val + (L - b.val)) % 2 = 1 := by omega
      obtain ⟨w2, hw2⟩ := hsub2
      exact hmin (a.val + (L - b.val)) hsub2_len ⟨hpar2, u, w2, hw2⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hval_ne : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hlt
    · exact hfinj_lt a b hab hlt
    · exact hfinj_lt b a hab.symm hlt
  have hfadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1)) := by
    intro i
    have h1v : (1 : Fin L).val = 1 := by
      show 1 % L = 1; exact Nat.mod_eq_of_lt (by omega)
    by_cases hlast : i.val + 1 < L
    · have hval : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, h1v, Nat.mod_eq_of_lt hlast]
      simp only [f, hval]
      exact w.adj_getVert_succ (by omega)
    · have hiL : i.val = L - 1 := by omega
      have hval : (i + 1).val = 0 := by
        rw [Fin.val_add, h1v, hiL]
        have : L - 1 + 1 = L := by omega
        rw [this, Nat.mod_self]
      have h0 : w.getVert 0 = u := Walk.getVert_zero w
      have hlastv : w.getVert L = u := by rw [← hwlen]; exact Walk.getVert_length w
      have hadj : G.Adj (w.getVert (L - 1)) (w.getVert (L - 1 + 1)) := w.adj_getVert_succ (by omega)
      have hidx : L - 1 + 1 = L := by omega
      have heq0 : w.getVert (L - 1 + 1) = w.getVert 0 := by rw [hidx, hlastv, h0]
      rw [heq0] at hadj
      change G.Adj (w.getVert i.val) (w.getVert (i + 1).val)
      rw [hiL, hval]
      exact hadj
  exact ⟨L, hL3, hLodd, cycleGraph_of_fin_adj hL3 f hfinj hfadj⟩

/-- Every finite non-bipartite simple graph contains an odd cycle `cycleGraph L ⊑ G` (`3 <= L`). -/
theorem exists_odd_cycle_of_not_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hnb : ¬ G.IsBipartite) :
    ∃ L : ℕ, 3 ≤ L ∧ L % 2 = 1 ∧ cycleGraph L ⊑ G := by
  classical
  let rep : V → V := fun v => (G.connectedComponentMk v).out
  have hreach : ∀ v : V, G.Reachable (rep v) v := by
    intro v
    have hmk : G.connectedComponentMk (rep v) = G.connectedComponentMk v :=
      Quot.out_eq (G.connectedComponentMk v)
    exact (SimpleGraph.ConnectedComponent.eq).mp hmk
  have hrep_eq : ∀ {u v : V}, G.Adj u v → rep u = rep v := by
    intro u v huv
    dsimp [rep]
    congr 1
    exact ConnectedComponent.sound (Adj.reachable huv)
  have hex : ∀ v : V, ∃ k, ∃ w : G.Walk (rep v) v, w.length = k := fun v => by
    obtain ⟨w⟩ := hreach v; exact ⟨w.length, w, rfl⟩
  let d : V → ℕ := fun v => Nat.find (hex v)
  have hd_spec : ∀ v : V, ∃ w : G.Walk (rep v) v, w.length = d v := fun v => Nat.find_spec (hex v)
  have hbad : ∃ u v : V, G.Adj u v ∧ d u % 2 = d v % 2 := by
    by_contra hno
    push Not at hno
    apply hnb
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨d v % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
    intro u v huv heq
    exact hno u v huv (congrArg Fin.val heq)
  obtain ⟨u, v, huv, hmod⟩ := hbad
  obtain ⟨wu, hwu⟩ := hd_spec u
  obtain ⟨wv, hwv⟩ := hd_spec v
  have hreq : rep u = rep v := hrep_eq huv
  let wv' : G.Walk (rep u) v := wv.copy hreq.symm rfl
  let wclosed : G.Walk (rep u) (rep u) := wu.append (Walk.cons huv wv'.reverse)
  have hclen : wclosed.length = d u + 1 + d v := by
    simp only [wclosed, Walk.length_append, Walk.length_cons, Walk.length_reverse, Walk.length_copy, hwu, hwv, wv']
    omega
  apply exists_odd_cycle_of_odd_closed_walk G
  exact ⟨d u + 1 + d v, by omega, rep u, wclosed, hclen⟩

/-- Along any walk in a 2-colored graph, the endpoints have equal color iff walk length is even. -/
theorem walk_color_parity {V : Type*} {G : SimpleGraph V}
    (col : V → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    {u v : V} (w : G.Walk u v) :
    (col u = col v ↔ w.length % 2 = 0) := by
  induction w with
  | nil => simp
  | @cons a b c hab w' ih =>
    have hne : col a ≠ col b := hcol a b hab
    simp only [Walk.length_cons]
    cases ha : col a <;> cases hb : col b <;> cases hc : col c <;> simp_all <;> omega

/-- Length of `p.toPath` is at most `p.length`. -/
theorem length_toPath_le_self {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) : p.toPath.1.length ≤ p.length := by
  have hnod : p.toPath.1.support.Nodup := p.toPath.2.support_nodup
  have hsub : p.toPath.1.support ⊆ p.support := Walk.support_toPath_subset_support p
  have hcard : p.toPath.1.support.length ≤ p.support.length := by
    calc p.toPath.1.support.length
        = p.toPath.1.support.toFinset.card := (List.toFinset_card_of_nodup hnod).symm
      _ ≤ p.support.toFinset.card := Finset.card_le_card (fun x hx =>
            List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))
      _ ≤ p.support.length := List.toFinset_card_le p.support
  simp only [Walk.length_support] at hcard
  omega

/-- Every reachable pair between `A` and `B` has a shortest path internally disjoint from `A` and `B`. -/
theorem exists_minimal_between {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V)
    (hreach : ∃ a ∈ A, ∃ b ∈ B, G.Reachable a b) :
    ∃ (a b : V) (p : G.Walk a b), a ∈ A ∧ b ∈ B ∧ p.IsPath ∧
      (∀ v ∈ p.support, v ∈ A → v = a) ∧
      (∀ v ∈ p.support, v ∈ B → v = b) := by
  classical
  let Q : ℕ → Prop := fun L => ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, p.length = L
  have hex : ∃ L, Q L := by
    obtain ⟨a, ha, b, hb, ⟨w⟩⟩ := hreach
    exact ⟨w.length, a, ha, b, hb, w, rfl⟩
  let L := Nat.find hex
  obtain ⟨a, ha, b, hb, p, hplen⟩ := Nat.find_spec hex
  have hmin : ∀ L' < L, ¬ Q L' := fun L' hlt => Nat.find_min hex hlt
  have hpath : p.IsPath := by
    by_contra hnp
    have hle := length_toPath_le_self p
    have hne : p.toPath.1.length ≠ p.length := by
      intro heq
      have hsub := Walk.support_toPath_subset_support p
      have hlen_eq : p.toPath.1.support.length = p.support.length := by
        simp [Walk.length_support, heq]
      have hcard_eq : p.support.toFinset.card = p.support.length := by
        have h1 : p.toPath.1.support.length = p.toPath.1.support.toFinset.card :=
          (List.toFinset_card_of_nodup p.toPath.2.support_nodup).symm
        have h2 : p.toPath.1.support.toFinset.card ≤ p.support.toFinset.card :=
          Finset.card_le_card (fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))
        have h3 : p.support.toFinset.card ≤ p.support.length := List.toFinset_card_le p.support
        omega
      have hnod : p.support.Nodup := by
        rw [← List.dedup_eq_self]
        exact (List.dedup_sublist p.support).eq_of_length (by rw [← List.card_toFinset]; exact hcard_eq)
      exact hnp ((Walk.isPath_def _).mpr hnod)
    exact hmin p.toPath.1.length (by omega) ⟨a, ha, b, hb, p.toPath.1, rfl⟩
  refine ⟨a, b, p, ha, hb, hpath, ?_, ?_⟩
  · intro v hv hvA
    by_contra hne
    obtain ⟨i, hget, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have hipos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      rw [hi0, Walk.getVert_zero] at hget
      exact hne hget.symm
    let p' := (p.drop i).copy hget rfl
    have hp'len : p'.length < L := by simp [p', Walk.drop_length, hplen]; omega
    exact hmin p'.length hp'len ⟨v, hvA, b, hb, p', rfl⟩
  · intro v hv hvB
    by_contra hne
    obtain ⟨i, hget, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have hilt : i < p.length := by
      by_contra hge
      have hiL : i = p.length := by omega
      rw [hiL, Walk.getVert_length] at hget
      exact hne hget.symm
    let p' := (p.take i).copy rfl hget
    have hp'len : p'.length < L := by simp [p', Walk.take_length, hplen]; omega
    exact hmin p'.length hp'len ⟨a, ha, v, hvB, p', rfl⟩

/-- Walk lifting from an induced subgraph `G.induce S` back to `G`. -/
def liftWalk {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : S} (w : (G.induce S).Walk u v) : G.Walk u.1 v.1 :=
  w.map (Embedding.induce S).toHom

theorem liftWalk_length {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : S} (w : (G.induce S).Walk u v) : (liftWalk w).length = w.length :=
  Walk.length_map _ w

theorem liftWalk_mem_support {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : S} (w : (G.induce S).Walk u v) {x : V} (hx : x ∈ (liftWalk w).support) : x ∈ S := by
  have h1 : x ∈ List.map (⇑(Embedding.induce (G := G) S).toHom) w.support := by
    rwa [← Walk.support_map (Embedding.induce (G := G) S).toHom w]
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp h1
  exact y.2

theorem liftWalk_isPath {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : S} {w : (G.induce S).Walk u v} (hw : w.IsPath) : (liftWalk w).IsPath := by
  have h1 : (w.map (Embedding.induce (G := G) S).toHom).IsPath := by
    rw [Walk.isPath_def, Walk.support_map]
    exact hw.support_nodup.map Subtype.val_injective
  exact h1

/-- Path in `G` avoiding a single vertex `z` between nonempty sets `A, B` (disjoint from `{z}`)
    in a 2-connected graph `G`, internally disjoint from `A` and `B`. -/
theorem exists_minimal_between_avoid {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : IsTwoConnected G) (z : V) (A B : Finset V)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hzA : z ∉ A) (hzB : z ∉ B) :
    ∃ (a b : V) (p : G.Walk a b), a ∈ A ∧ b ∈ B ∧ p.IsPath ∧
      z ∉ p.support ∧
      (∀ v ∈ p.support, v ∈ A → v = a) ∧
      (∀ v ∈ p.support, v ∈ B → v = b) := by
  classical
  let S : Set V := {u : V | u ≠ z}
  let H := G.induce S
  have hconn : H.Connected := h2c.2 z
  let A' : Finset S := Finset.univ.filter (fun u : S => u.1 ∈ A)
  let B' : Finset S := Finset.univ.filter (fun u : S => u.1 ∈ B)
  obtain ⟨a0, ha0⟩ := hAne
  obtain ⟨b0, hb0⟩ := hBne
  have ha0z : a0 ≠ z := fun h => hzA (h ▸ ha0)
  have hb0z : b0 ≠ z := fun h => hzB (h ▸ hb0)
  have hreach : ∃ a ∈ A', ∃ b ∈ B', H.Reachable a b :=
    ⟨⟨a0, ha0z⟩, by simp [A', ha0], ⟨b0, hb0z⟩, by simp [B', hb0], hconn _ _⟩
  obtain ⟨a, b, p, haA', hbB', hpath, hminA, hminB⟩ := exists_minimal_between H A' B' hreach
  refine ⟨a.1, b.1, liftWalk p, (Finset.mem_filter.mp haA').2, (Finset.mem_filter.mp hbB').2,
    liftWalk_isPath hpath, ?_, ?_, ?_⟩
  · intro hz
    have hmem : z ∈ S := liftWalk_mem_support p hz
    exact hmem rfl
  · intro v hv hvA
    have h1 : v ∈ List.map (⇑(Embedding.induce (G := G) S).toHom) p.support := by
      rwa [← Walk.support_map (Embedding.induce (G := G) S).toHom p]
    obtain ⟨w, hw, hweq⟩ := List.mem_map.mp h1
    change w.1 = v at hweq
    have hwA : w ∈ A' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hweq ▸ hvA⟩
    exact hweq.symm.trans (congrArg Subtype.val (hminA w hw hwA))
  · intro v hv hvB
    have h1 : v ∈ List.map (⇑(Embedding.induce (G := G) S).toHom) p.support := by
      rwa [← Walk.support_map (Embedding.induce (G := G) S).toHom p]
    obtain ⟨w, hw, hweq⟩ := List.mem_map.mp h1
    change w.1 = v at hweq
    have hwB : w ∈ B' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hweq ▸ hvB⟩
    exact hweq.symm.trans (congrArg Subtype.val (hminB w hw hwB))

/-- Concatenate two paths `p : a -> c` and `q : c -> b` meeting ONLY at `c` into a simple path. -/
theorem concat_paths_meeting_at_end {V : Type*} {G : SimpleGraph V}
    {a c b : V} (p : G.Walk a c) (q : G.Walk c b)
    (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ v, v ∈ p.support → v ∈ q.support → v = c) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  have hnod_p : p.support.Nodup := hp.support_nodup
  have hnod_q : q.support.Nodup := hq.support_nodup
  have htail_nod : q.support.tail.Nodup := hnod_q.tail
  have hc_not_tail : c ∉ q.support.tail := by
    have hq_eq : c :: q.support.tail = q.support := Walk.cons_tail_support q
    rw [← hq_eq, List.nodup_cons] at hnod_q
    exact hnod_q.1
  refine List.nodup_append.mpr ⟨hnod_p, htail_nod, ?_⟩
  intro x hxp y hyq hxy
  subst hxy
  have hx_q : x ∈ q.support := List.tail_subset _ hyq
  have hxc : x = c := hinter x hxp hx_q
  subst hxc
  exact hc_not_tail hyq

/-- Cut a path `p : a -> b` at a vertex `z ∈ p.support` into a prefix `a -> z` and suffix `z -> b`. -/
theorem split_path_at {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) {z : V} (hz : z ∈ p.support) :
    ∃ (p1 : G.Walk a z) (p2 : G.Walk z b),
      p1.IsPath ∧ p2.IsPath ∧
      (∀ v ∈ p1.support, v ∈ p.support) ∧
      (∀ v ∈ p2.support, v ∈ p.support) ∧
      (∀ v, v ∈ p1.support → v ∈ p2.support → v = z) ∧
      p1.length + p2.length = p.length := by
  let p1 := p.takeUntil z hz
  let p2 := p.dropUntil z hz
  have hcat : p1.append p2 = p := Walk.take_spec p hz
  have hlen : p1.length + p2.length = p.length := by
    rw [← Walk.length_append, hcat]
  have hnod : (p1.support ++ p2.support.tail).Nodup := by
    rw [← Walk.support_append, hcat]
    exact hp.support_nodup
  have hp1 : p1.IsPath := by
    rw [Walk.isPath_def]; exact (List.nodup_append.mp hnod).1
  have hp2 : p2.IsPath := by
    rw [Walk.isPath_def]
    have h2 : z :: p2.support.tail = p2.support := Walk.cons_tail_support p2
    rw [← h2, List.nodup_cons]
    refine ⟨?_, (List.nodup_append.mp hnod).2.1⟩
    intro hz_tail
    exact (List.nodup_append.mp hnod).2.2 z (Walk.end_mem_support p1) z hz_tail rfl
  have hsupp1 : ∀ v ∈ p1.support, v ∈ p.support := by
    intro v hv; rw [← hcat, Walk.support_append]; exact List.mem_append_left _ hv
  have hsupp2 : ∀ v ∈ p2.support, v ∈ p.support := by
    intro v hv
    rw [← hcat, Walk.support_append]
    have h2 : z :: p2.support.tail = p2.support := Walk.cons_tail_support p2
    rw [← h2] at hv
    rcases List.mem_cons.mp hv with rfl | htail
    · exact List.mem_append_left _ (Walk.end_mem_support p1)
    · exact List.mem_append_right _ htail
  have hinter : ∀ v, v ∈ p1.support → v ∈ p2.support → v = z := by
    intro v hv1 hv2
    have h2 : z :: p2.support.tail = p2.support := Walk.cons_tail_support p2
    rw [← h2] at hv2
    rcases List.mem_cons.mp hv2 with rfl | htail
    · rfl
    · exact False.elim ((List.nodup_append.mp hnod).2.2 v hv1 v htail rfl)
  exact ⟨p1, p2, hp1, hp2, hsupp1, hsupp2, hinter, hlen⟩

/-- Trim a path `p : a -> b` (with `a ∈ A, b ∈ B`) to a subpath internally disjoint from `A` and `B`. -/
theorem trim_path_between {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (p : G.Walk a b) (hp : p.IsPath) :
    ∃ (a' b' : V) (q : G.Walk a' b'), a' ∈ A ∧ b' ∈ B ∧ q.IsPath ∧
      (∀ v ∈ q.support, v ∈ p.support) ∧
      (∀ v ∈ q.support, v ∈ A → v = a') ∧
      (∀ v ∈ q.support, v ∈ B → v = b') := by
  classical
  -- Step 1: take last index i <= p.length with p.getVert i ∈ A
  let S_A := (Finset.range (p.length + 1)).filter (fun i => p.getVert i ∈ A)
  have h0A : 0 ∈ S_A := by simp [S_A, ha]
  let iA := S_A.max' ⟨0, h0A⟩
  have hiA_mem : iA ∈ S_A := Finset.max'_mem S_A ⟨0, h0A⟩
  have hiA_le : iA ≤ p.length := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hiA_mem).1; omega
  have ha'_mem : p.getVert iA ∈ A := (Finset.mem_filter.mp hiA_mem).2
  have ha'_supp : p.getVert iA ∈ p.support := Walk.getVert_mem_support p iA

  let q1 := p.dropUntil (p.getVert iA) ha'_supp
  have hcat1 : (p.takeUntil (p.getVert iA) ha'_supp).append q1 = p := Walk.take_spec p ha'_supp
  have hnod1 : ((p.takeUntil (p.getVert iA) ha'_supp).support ++ q1.support.tail).Nodup := by
    rw [← Walk.support_append, hcat1]; exact hp.support_nodup
  have hq1_path : q1.IsPath := by
    rw [Walk.isPath_def, ← Walk.cons_tail_support q1, List.nodup_cons]
    refine ⟨fun h => (List.nodup_append.mp hnod1).2.2 _ (Walk.end_mem_support _) _ h rfl,
      (List.nodup_append.mp hnod1).2.1⟩
  have hq1_sub : ∀ v ∈ q1.support, v ∈ p.support := by
    intro v hv
    rw [← Walk.cons_tail_support q1] at hv
    rw [← hcat1, Walk.support_append]
    rcases List.mem_cons.mp hv with rfl | htail
    · exact List.mem_append_left _ (Walk.end_mem_support _)
    · exact List.mem_append_right _ htail
  have hlen_tu : (p.takeUntil (p.getVert iA) ha'_supp).length = iA := by
    have h1 := p.getVert_length_takeUntil ha'_supp
    have h2 := p.length_takeUntil_le_length ha'_supp
    have hnod := hp.support_nodup
    have hidx_eq : ∀ {m n : ℕ}, m ≤ p.length → n ≤ p.length → p.getVert m = p.getVert n → m = n := by
      intro m n hm hn hmn
      have hm' : m < p.support.length := by rw [Walk.length_support]; omega
      have hn' : n < p.support.length := by rw [Walk.length_support]; omega
      rw [← Walk.support_getElem_eq_getVert p hm', ← Walk.support_getElem_eq_getVert p hn'] at hmn
      exact (List.Nodup.getElem_inj_iff hnod).mp hmn
    exact hidx_eq h2 hiA_le h1
  have hq1_minA : ∀ v ∈ q1.support, v ∈ A → v = p.getVert iA := by
    intro v hv hvA
    by_contra hne
    have hv_p : v ∈ p.support := hq1_sub v hv
    obtain ⟨j, hget, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hv_p
    have hj_le_iA : j ≤ iA := Finset.le_max' S_A j (by simp [S_A, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hget ▸ hvA⟩)
    have hv_tu : v ∈ (p.takeUntil (p.getVert iA) ha'_supp).support := by
      have h1 : (p.takeUntil (p.getVert iA) ha'_supp).getVert j = v := by
        rw [Walk.getVert_takeUntil ha'_supp (by omega)]; exact hget
      rw [← h1]; exact Walk.getVert_mem_support _ j
    rw [← Walk.cons_tail_support q1] at hv
    rcases List.mem_cons.mp hv with rfl | htail
    · exact hne rfl
    · exact (List.nodup_append.mp hnod1).2.2 v hv_tu v htail rfl
  -- Step 2: take first index jB <= q1.length with q1.getVert jB ∈ B
  let S_B := (Finset.range (q1.length + 1)).filter (fun j => q1.getVert j ∈ B)
  have hlastB : q1.length ∈ S_B := by simp [S_B, Walk.getVert_length, hb]
  let jB := S_B.min' ⟨q1.length, hlastB⟩
  have hjB_mem : jB ∈ S_B := Finset.min'_mem S_B ⟨q1.length, hlastB⟩
  have hjB_le : jB ≤ q1.length := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hjB_mem).1; omega
  have hb'_mem : q1.getVert jB ∈ B := (Finset.mem_filter.mp hjB_mem).2
  have hb'_supp : q1.getVert jB ∈ q1.support := Walk.getVert_mem_support q1 jB
  let q := q1.takeUntil (q1.getVert jB) hb'_supp
  have hcat2 : q.append (q1.dropUntil (q1.getVert jB) hb'_supp) = q1 := Walk.take_spec q1 hb'_supp
  have hnod2 : (q.support ++ (q1.dropUntil (q1.getVert jB) hb'_supp).support.tail).Nodup := by
    rw [← Walk.support_append, hcat2]; exact hq1_path.support_nodup
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]; exact (List.nodup_append.mp hnod2).1
  have hq_sub1 : ∀ v ∈ q.support, v ∈ q1.support := by
    intro v hv; rw [← hcat2, Walk.support_append]; exact List.mem_append_left _ hv
  have hlen_q : q.length = jB := by
    have h1 := q1.getVert_length_takeUntil hb'_supp
    have h2 := q1.length_takeUntil_le_length hb'_supp
    have hnod := hq1_path.support_nodup
    have hidx_eq : ∀ {m n : ℕ}, m ≤ q1.length → n ≤ q1.length → q1.getVert m = q1.getVert n → m = n := by
      intro m n hm hn hmn
      have hm' : m < q1.support.length := by rw [Walk.length_support]; omega
      have hn' : n < q1.support.length := by rw [Walk.length_support]; omega
      rw [← Walk.support_getElem_eq_getVert q1 hm', ← Walk.support_getElem_eq_getVert q1 hn'] at hmn
      exact (List.Nodup.getElem_inj_iff hnod).mp hmn
    exact hidx_eq h2 hjB_le h1
  have hq_minB : ∀ v ∈ q.support, v ∈ B → v = q1.getVert jB := by
    intro v hv hvB
    obtain ⟨k, hget, hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have hget1 : q1.getVert k = v := by
      rw [← hget]; exact (Walk.getVert_takeUntil hb'_supp hkle).symm
    have hk_ge : jB ≤ k := Finset.min'_le S_B k (by
      simp only [S_B, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hget1 ▸ hvB⟩)
    have hkeq : k = jB := by omega
    rw [← hget1, hkeq]
  exact ⟨p.getVert iA, q1.getVert jB, q, ha'_mem, hb'_mem, hq_path,
    fun v hv => hq1_sub v (hq_sub1 v hv),
    fun v hv hvA => hq1_minA v (hq_sub1 v hv) hvA,
    hq_minB⟩

/-- 2-Path Menger: in a 2-connected graph `G`, for any disjoint `A, B : Finset V` with
    `|A| >= 2` and `|B| >= 2`, there exist two vertex-disjoint paths from `A` to `B`
    that are internally disjoint from `A ∪ B`. -/
theorem exists_two_disjoint_paths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : IsTwoConnected G) :
    ∀ (l : ℕ) (A B : Finset V),
      Disjoint A B → 2 ≤ A.card → 2 ≤ B.card →
      (∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, p.length = l) →
      ∃ (a1 a2 b1 b2 : V) (p1 : G.Walk a1 b1) (p2 : G.Walk a2 b2),
        a1 ∈ A ∧ a2 ∈ A ∧ b1 ∈ B ∧ b2 ∈ B ∧ a1 ≠ a2 ∧ b1 ≠ b2 ∧
        p1.IsPath ∧ p2.IsPath ∧
        (∀ v ∈ p1.support, v ∉ p2.support) ∧
        (∀ v ∈ p1.support, v ∈ A → v = a1) ∧ (∀ v ∈ p1.support, v ∈ B → v = b1) ∧
        (∀ v ∈ p2.support, v ∈ A → v = a2) ∧ (∀ v ∈ p2.support, v ∈ B → v = b2) := by
  classical
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro A B hdisj hA2 hB2 hex
    obtain ⟨a0, ha0, b0, hb0, p0, hp0len⟩ := hex
    have hlpos : 1 ≤ l := by
      by_contra h0
      have hl0 : l = 0 := by omega
      cases p0 with
      | nil => exact Finset.disjoint_left.mp hdisj ha0 hb0
      | cons _ _ => simp at hp0len; omega
    -- Check if there is an edge directly between A and B
    by_cases hedge : ∃ a ∈ A, ∃ b ∈ B, G.Adj a b
    · obtain ⟨a1, ha1, b1, hb1, hadj1⟩ := hedge
      let p1 : G.Walk a1 b1 := Walk.cons hadj1 Walk.nil
      have hp1_path : p1.IsPath := by
        rw [Walk.isPath_def]; simp [p1, G.ne_of_adj hadj1]
      have hB1_ne : (B.erase b1).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hb1]; omega
      have hAne : A.Nonempty := ⟨a1, ha1⟩
      have hb1_notA : b1 ∉ A := Finset.disjoint_right.mp hdisj hb1
      obtain ⟨a2, b2, p2, ha2, hb2_er, hp2_path, hb1_notp2, hp2_minA, hp2_minB⟩ :=
        exists_minimal_between_avoid G h2c b1 A (B.erase b1) hAne hB1_ne hb1_notA (Finset.notMem_erase b1 B)
      have hb2 : b2 ∈ B := Finset.mem_of_mem_erase hb2_er
      have hb2_ne : b2 ≠ b1 := (Finset.mem_erase.mp hb2_er).1
      have hp2_minB' : ∀ v ∈ p2.support, v ∈ B → v = b2 := by
        intro v hv hvB
        have hne : v ≠ b1 := fun heq => hb1_notp2 (heq ▸ hv)
        exact hp2_minB v hv (Finset.mem_erase.mpr ⟨hne, hvB⟩)
      by_cases ha2_ne : a2 ≠ a1
      · -- Case 1: p1 = edge (a1, b1) and p2 are already disjoint!
        refine ⟨a1, a2, b1, b2, p1, p2, ha1, ha2, hb1, hb2, ha2_ne.symm, hb2_ne.symm,
          hp1_path, hp2_path, ?_, ?_, ?_, hp2_minA, hp2_minB'⟩
        · intro v hv1 hv2
          simp only [p1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv1
          rcases hv1 with hv_eq | hv_eq
          · rw [hv_eq] at hv2; exact ha2_ne (hp2_minA a1 hv2 ha1).symm
          · rw [hv_eq] at hv2; exact hb1_notp2 hv2
        · intro v hv hvA
          simp only [p1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · rfl
          · exact False.elim (hb1_notA hvA)
        · intro v hv hvB
          simp only [p1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact False.elim (Finset.disjoint_left.mp hdisj ha1 hvB)
          · rfl
      · -- Case 2: a2 = a1; find a minimal path p3 in G - a1 from A \ {a1} to (p2 \ {a1}) ∪ B
        push Not at ha2_ne
        let A' := A.erase a1
        let T := (p2.support.toFinset.erase a1) ∪ B
        have hA'ne : A'.Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem ha1]; omega
        have hTne : T.Nonempty := ⟨b1, Finset.mem_union_right _ hb1⟩
        have ha1_notT : a1 ∉ T := by
          simp only [T, Finset.mem_union, Finset.mem_erase, not_or]
          exact ⟨by simp, Finset.disjoint_left.mp hdisj ha1⟩
        obtain ⟨a3, z, p3, ha3_er, hzT, hp3_path, ha1_notp3, hp3_minA', hp3_minT⟩ :=
          exists_minimal_between_avoid G h2c a1 A' T hA'ne hTne (Finset.notMem_erase a1 A) ha1_notT
        have ha3 : a3 ∈ A := Finset.mem_of_mem_erase ha3_er
        have ha3_ne : a3 ≠ a1 := (Finset.mem_erase.mp ha3_er).1
        have hp3_minA : ∀ v ∈ p3.support, v ∈ A → v = a3 := by
          intro v hv hvA
          have hne : v ≠ a1 := fun heq => ha1_notp3 (heq ▸ hv)
          exact hp3_minA' v hv (Finset.mem_erase.mpr ⟨hne, hvA⟩)
        by_cases hzb : z ∈ B
        · by_cases hzb1 : z = b1
          · -- Subcase 2a: z = b1; pair (p3 : a3 -> b1) with (p2 : a1 -> b2)!
            subst z
            have hp3_minB : ∀ v ∈ p3.support, v ∈ B → v = b1 := fun v hv hvB =>
              hp3_minT v hv (Finset.mem_union_right _ hvB)
            refine ⟨a3, a2, b1, b2, p3, p2, ha3, ha2, hb1, hb2, by rw [ha2_ne]; exact ha3_ne, hb2_ne.symm,
              hp3_path, hp2_path, ?_, hp3_minA, hp3_minB, hp2_minA, hp2_minB'⟩
            intro v hv3 hv2
            have hv_ne_a1 : v ≠ a1 := fun heq => ha1_notp3 (heq ▸ hv3)
            have hvT : v ∈ T := Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hv_ne_a1, List.mem_toFinset.mpr hv2⟩)
            have hvb1 : v = b1 := hp3_minT v hv3 hvT
            exact hb1_notp2 (hvb1 ▸ hv2)
          · -- Subcase 2b: z ∈ B \ {b1}; pair (p1 : a1 -> b1) with (p3 : a3 -> z)!
            have hp3_minB : ∀ v ∈ p3.support, v ∈ B → v = z := fun v hv hvB =>
              hp3_minT v hv (Finset.mem_union_right _ hvB)
            refine ⟨a1, a3, b1, z, p1, p3, ha1, ha3, hb1, hzb, ha3_ne.symm, Ne.symm hzb1,
              hp1_path, hp3_path, ?_, ?_, ?_, hp3_minA, hp3_minB⟩
            · intro v hv1 hv3
              simp only [p1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv1
              rcases hv1 with h | h
              · exact ha1_notp3 (h ▸ hv3)
              · exact hzb1 (hp3_minB b1 (h ▸ hv3) hb1).symm
            · intro v hv hvA
              simp only [p1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · rfl
              · exact False.elim (hb1_notA hvA)
            · intro v hv hvB
              simp only [p1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · exact False.elim (Finset.disjoint_left.mp hdisj ha1 hvB)
              · rfl
        · -- Subcase 2c: z ∈ p2.support \ {a1}; concatenate p3 (a3 -> z) with suffix of p2 (z -> b2)
          have hz_p2 : z ∈ p2.support := by
            rcases Finset.mem_union.mp hzT with h1 | h2
            · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase h1)
            · exact False.elim (hzb h2)

          obtain ⟨p2p, p2s, _, hp2s_path, _, hp2s_sub, hinter2, _⟩ := split_path_at p2 hp2_path hz_p2
          have hza1 : z ≠ a1 := fun heq => ha1_notp3 (heq ▸ Walk.end_mem_support p3)
          have ha1_not_p2s : a1 ∉ p2s.support := by
            intro ha1s
            have ha1p : a1 ∈ p2p.support := ha2_ne ▸ Walk.start_mem_support p2p
            exact hza1 (hinter2 a1 ha1p ha1s).symm
          have hcat_path : (p3.append p2s).IsPath := by
            apply concat_paths_meeting_at_end p3 p2s hp3_path hp2s_path
            intro v hv3 hv2s
            have hv_ne_a1 : v ≠ a1 := fun heq => ha1_notp3 (heq ▸ hv3)
            have hvT : v ∈ T := Finset.mem_union_left _
              (Finset.mem_erase.mpr ⟨hv_ne_a1, List.mem_toFinset.mpr (hp2s_sub v hv2s)⟩)
            exact hp3_minT v hv3 hvT
          refine ⟨a1, a3, b1, b2, p1, p3.append p2s, ha1, ha3, hb1, hb2, ha3_ne.symm, hb2_ne.symm,
            hp1_path, hcat_path, ?_, ?_, ?_, ?_, ?_⟩
          · intro v hv1 hvcat
            simp only [p1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv1
            rw [Walk.support_append, List.mem_append] at hvcat
            rcases hv1 with h | h
            · rw [h] at hvcat
              rcases hvcat with hv3 | hv2s
              · exact ha1_notp3 hv3
              · exact ha1_not_p2s (List.tail_subset _ hv2s)
            · rw [h] at hvcat
              rcases hvcat with hv3 | hv2s
              · exact hzb (hp3_minT b1 hv3 (Finset.mem_union_right _ hb1) ▸ hb1)
              · exact hb1_notp2 (hp2s_sub b1 (List.tail_subset _ hv2s))
          · intro v hv hvA
            simp only [p1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · rfl
            · exact False.elim (hb1_notA hvA)
          · intro v hv hvB
            simp only [p1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact False.elim (Finset.disjoint_left.mp hdisj ha1 hvB)
            · rfl
          · intro v hvcat hvA
            rw [Walk.support_append, List.mem_append] at hvcat
            rcases hvcat with hv3 | hv2s
            · exact hp3_minA v hv3 hvA
            · have hv2 : v ∈ p2.support := hp2s_sub v (List.tail_subset _ hv2s)
              have hva1 : v = a1 := ha2_ne ▸ hp2_minA v hv2 hvA
              exact False.elim (ha1_not_p2s (hva1 ▸ List.tail_subset _ hv2s))
          · intro v hvcat hvB
            rw [Walk.support_append, List.mem_append] at hvcat
            rcases hvcat with hv3 | hv2s
            · have hvz : v = z := hp3_minT v hv3 (Finset.mem_union_right _ hvB)
              exact False.elim (hzb (hvz ▸ hvB))
            · exact hp2_minB' v (hp2s_sub v (List.tail_subset _ hv2s)) hvB
    · -- No edge between A and B: so l >= 2
      have hl2 : 2 ≤ l := by
        by_contra hlt
        have hl1 : l = 1 := by omega
        cases p0 with
        | nil => simp at hp0len; omega
        | cons hadj p0' =>
          cases p0' with
          | nil => exact hedge ⟨a0, ha0, b0, hb0, hadj⟩
          | cons _ _ => simp at hp0len; omega
      -- Let w be the penultimate vertex of p0 (at index l - 1), adjacent to b0
      let w := p0.getVert (l - 1)
      have hwb0 : G.Adj w b0 := by
        have h := p0.adj_getVert_succ (i := l - 1) (by omega)
        have hidx : l - 1 + 1 = p0.length := by omega
        rw [hidx, Walk.getVert_length] at h
        exact h
      have hw_notA : w ∉ A := fun hwA => hedge ⟨w, hwA, b0, hb0, hwb0⟩
      let B' := insert w B
      have hdisj' : Disjoint A B' := Finset.disjoint_insert_right.mpr ⟨hw_notA, hdisj⟩
      have hB'2 : 2 ≤ B'.card := le_trans hB2 (Finset.card_le_card (Finset.subset_insert w B))
      have hex' : ∃ a ∈ A, ∃ b ∈ B', ∃ p : G.Walk a b, p.length = l - 1 := by
        refine ⟨a0, ha0, w, Finset.mem_insert_self w B, p0.take (l - 1), ?_⟩
        rw [Walk.take_length, hp0len]; omega
      obtain ⟨a1, a2, c1, c2, q1, q2, ha1, ha2, hc1, hc2, ha12, hc12,
        hq1_path, hq2_path, hq_disj, hq1_minA, hq1_minB', hq2_minA, hq2_minB'⟩ :=
        ih (l - 1) (by omega) A B' hdisj' hA2 hB'2 hex'
      -- If neither c1 nor c2 is w, both end in B: done!
      by_cases hc1B : c1 ∈ B
      · by_cases hc2B : c2 ∈ B
        · exact ⟨a1, a2, c1, c2, q1, q2, ha1, ha2, hc1B, hc2B, ha12, hc12,
            hq1_path, hq2_path, hq_disj, hq1_minA,
            fun v hv hvB => hq1_minB' v hv (Finset.mem_insert_of_mem hvB),
            hq2_minA,
            fun v hv hvB => hq2_minB' v hv (Finset.mem_insert_of_mem hvB)⟩
        · -- c2 = w, c1 ∈ B: symmetric to c1 = w, c2 ∈ B; swap roles!
          have hc2w : c2 = w := by
            rcases Finset.mem_insert.mp hc2 with rfl | hmem
            · rfl
            · exact False.elim (hc2B hmem)
          subst hc2w
          -- Now q2 ends at w, q1 ends at c1 ∈ B
          by_cases hc1b0 : c1 ≠ b0
          · -- Extend q2 by edge (w, b0)!
            have hb0_notq2 : b0 ∉ q2.support := fun hb0q2 =>
              hc12 (by
                have := hq2_minB' b0 hb0q2 (Finset.mem_insert_of_mem hb0)
                exact False.elim (hc2B (this ▸ hb0)))
            have hb0_notq1 : b0 ∉ q1.support := fun hb0q1 =>
              hc1b0 (hq1_minB' b0 hb0q1 (Finset.mem_insert_of_mem hb0)).symm
            let q2' : G.Walk a2 b0 := q2.append (Walk.cons hwb0 Walk.nil)
            have hq2'_path : q2'.IsPath := by
              apply concat_paths_meeting_at_end q2 (Walk.cons hwb0 Walk.nil) hq2_path
                (by rw [Walk.isPath_def]; simp [G.ne_of_adj hwb0])
              intro v hv2 hve
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hve
              rcases hve with rfl | rfl
              · rfl
              · exact False.elim (hb0_notq2 hv2)
            refine ⟨a1, a2, c1, b0, q1, q2', ha1, ha2, hc1B, hb0, ha12, hc1b0,
              hq1_path, hq2'_path, ?_, hq1_minA,
              fun v hv hvB => hq1_minB' v hv (Finset.mem_insert_of_mem hvB), ?_, ?_⟩
            · intro v hv1 hv2'
              rw [Walk.support_append, List.mem_append] at hv2'
              rcases hv2' with hv2 | hve
              · exact hq_disj v hv1 hv2
              · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hve
                exact hb0_notq1 (hve ▸ hv1)
            · intro v hv2' hvA
              rw [Walk.support_append, List.mem_append] at hv2'
              rcases hv2' with hv2 | hve
              · exact hq2_minA v hv2 hvA
              · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hve
                exact False.elim (Finset.disjoint_left.mp hdisj hvA (hve ▸ hb0))
            · intro v hv2' hvB
              rw [Walk.support_append, List.mem_append] at hv2'
              rcases hv2' with hv2 | hve
              · exact False.elim (hc2B (hq2_minB' v hv2 (Finset.mem_insert_of_mem hvB) ▸ hvB))
              · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hve
                exact hve
          · -- c1 = b0: find path R in G - b0 from (A ∪ q2 ∪ (q1 \ {b0})) to B \ {b0}
            push Not at hc1b0
            subst c1
            let S_src := A ∪ q2.support.toFinset ∪ (q1.support.toFinset.erase b0)
            let B_tgt := B.erase b0
            have hS_ne : S_src.Nonempty := ⟨a1, Finset.mem_union_left _ (Finset.mem_union_left _ ha1)⟩
            have hB_ne : B_tgt.Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hb0]; omega
            have hb0_notq2 : b0 ∉ q2.support := fun hb0q2 =>
              hc2B (hq2_minB' b0 hb0q2 (Finset.mem_insert_of_mem hb0) ▸ hb0)
            have hb0_notS : b0 ∉ S_src := by
              simp only [S_src, Finset.mem_union, Finset.mem_erase, List.mem_toFinset, not_or]
              exact ⟨⟨Finset.disjoint_right.mp hdisj hb0, hb0_notq2⟩, by simp⟩
            obtain ⟨z, b3, R, hzS, hb3_er, hR_path, hb0_notR, hR_minS, hR_minB_er⟩ :=
              exists_minimal_between_avoid G h2c b0 S_src B_tgt hS_ne hB_ne hb0_notS (Finset.notMem_erase b0 B)
            have hb3 : b3 ∈ B := Finset.mem_of_mem_erase hb3_er
            have hb3_ne : b3 ≠ b0 := (Finset.mem_erase.mp hb3_er).1
            have hR_minB : ∀ v ∈ R.support, v ∈ B → v = b3 := fun v hv hvB =>
              hR_minB_er v hv (Finset.mem_erase.mpr ⟨fun heq => hb0_notR (heq ▸ hv), hvB⟩)
            -- Case split on where z lies in S_src
            by_cases hz2 : z ∈ q2.support
            · -- z ∈ q2: pair (q1 : a1 -> b0) with (q2[..z] + R : a2 -> b3)
              obtain ⟨q2p, _, hq2p_path, _, hq2p_sub, _, _, _⟩ := split_path_at q2 hq2_path hz2
              have hcat_path : (q2p.append R).IsPath := by
                apply concat_paths_meeting_at_end q2p R hq2p_path hR_path
                intro v hv2 hvR
                exact hR_minS v hvR (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (hq2p_sub v hv2))))
              refine ⟨a1, a2, b0, b3, q1, q2p.append R, ha1, ha2, hb0, hb3, ha12, hb3_ne.symm,
                hq1_path, hcat_path, ?_, hq1_minA,
                fun v hv hvB => hq1_minB' v hv (Finset.mem_insert_of_mem hvB), ?_, ?_⟩
              · intro v hv1 hvcat
                rw [Walk.support_append, List.mem_append] at hvcat
                rcases hvcat with hv2p | hvR
                · exact hq_disj v hv1 (hq2p_sub v hv2p)
                · have hvR' := List.tail_subset _ hvR
                  have hvb0 : v ≠ b0 := fun heq => hb0_notR (heq ▸ hvR')
                  have hvz : v = z := hR_minS v hvR'
                    (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hvb0, List.mem_toFinset.mpr hv1⟩))
                  exact hq_disj v hv1 (hvz ▸ hz2)
              · intro v hvcat hvA
                rw [Walk.support_append, List.mem_append] at hvcat
                rcases hvcat with hv2p | hvR
                · exact hq2_minA v (hq2p_sub v hv2p) hvA
                · have hvR' := List.tail_subset _ hvR
                  have hvz : v = z := hR_minS v hvR' (Finset.mem_union_left _ (Finset.mem_union_left _ hvA))
                  exact hq2_minA v (hvz ▸ hz2) hvA
              · intro v hvcat hvB
                rw [Walk.support_append, List.mem_append] at hvcat
                rcases hvcat with hv2p | hvR
                · exact False.elim (hc2B (hq2_minB' v (hq2p_sub v hv2p) (Finset.mem_insert_of_mem hvB) ▸ hvB))
                · exact hR_minB v (List.tail_subset _ hvR) hvB
            · by_cases hz1 : z ∈ q1.support
              · -- z ∈ q1 \ {b0}: pair (q2 + (w, b0) : a2 -> b0) with (q1[..z] + R : a1 -> b3)
                obtain ⟨q1p, q1s, hq1p_path, _, hq1p_sub, _, hinter1, _⟩ := split_path_at q1 hq1_path hz1
                have hzb0 : z ≠ b0 := fun heq => hb0_notR (heq ▸ Walk.start_mem_support R)
                have hb0_notq1p : b0 ∉ q1p.support := fun hb0p =>
                  hzb0 (hinter1 b0 hb0p (Walk.end_mem_support q1s)).symm
                let q2' : G.Walk a2 b0 := q2.append (Walk.cons hwb0 Walk.nil)
                have hq2'_path : q2'.IsPath := by
                  apply concat_paths_meeting_at_end q2 (Walk.cons hwb0 Walk.nil) hq2_path
                    (by rw [Walk.isPath_def]; simp [G.ne_of_adj hwb0])
                  intro v hv2 hve
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hve
                  rcases hve with rfl | rfl
                  · rfl
                  · exact False.elim (hb0_notq2 hv2)
                have hcat_path : (q1p.append R).IsPath := by
                  apply concat_paths_meeting_at_end q1p R hq1p_path hR_path
                  intro v hv1p hvR
                  have hvb0 : v ≠ b0 := fun heq => hb0_notR (heq ▸ hvR)
                  exact hR_minS v hvR (Finset.mem_union_right _
                    (Finset.mem_erase.mpr ⟨hvb0, List.mem_toFinset.mpr (hq1p_sub v hv1p)⟩))
                refine ⟨a1, a2, b3, b0, q1p.append R, q2', ha1, ha2, hb3, hb0, ha12, hb3_ne,
                  hcat_path, hq2'_path, ?_, ?_, ?_, ?_, ?_⟩
                · intro v hvcat hv2'
                  rw [Walk.support_append, List.mem_append] at hvcat hv2'
                  rcases hvcat with hv1p | hvR
                  · rcases hv2' with hv2 | hve
                    · exact hq_disj v (hq1p_sub v hv1p) hv2
                    · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hve
                      exact hb0_notq1p (hve ▸ hv1p)
                  · have hvR' := List.tail_subset _ hvR
                    rcases hv2' with hv2 | hve
                    · have hvz : v = z := hR_minS v hvR'
                        (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hv2)))
                      exact hz2 (hvz ▸ hv2)
                    · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hve
                      exact hb0_notR (hve ▸ hvR')
                · intro v hvcat hvA
                  rw [Walk.support_append, List.mem_append] at hvcat
                  rcases hvcat with hv1p | hvR
                  · exact hq1_minA v (hq1p_sub v hv1p) hvA
                  · have hvR' := List.tail_subset _ hvR
                    have hvz : v = z := hR_minS v hvR' (Finset.mem_union_left _ (Finset.mem_union_left _ hvA))
                    exact hq1_minA v (hvz ▸ hz1) hvA
                · intro v hvcat hvB
                  rw [Walk.support_append, List.mem_append] at hvcat
                  rcases hvcat with hv1p | hvR
                  · have hvb0 : v = b0 := hq1_minB' v (hq1p_sub v hv1p) (Finset.mem_insert_of_mem hvB)
                    exact False.elim (hb0_notq1p (hvb0 ▸ hv1p))
                  · exact hR_minB v (List.tail_subset _ hvR) hvB
                · intro v hv2' hvA
                  rw [Walk.support_append, List.mem_append] at hv2'
                  rcases hv2' with hv2 | hve
                  · exact hq2_minA v hv2 hvA
                  · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hve
                    exact False.elim (Finset.disjoint_left.mp hdisj hvA (hve ▸ hb0))
                · intro v hv2' hvB
                  rw [Walk.support_append, List.mem_append] at hv2'
                  rcases hv2' with hv2 | hve
                  · exact False.elim (hc2B (hq2_minB' v hv2 (Finset.mem_insert_of_mem hvB) ▸ hvB))
                  · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hve
                    exact hve
              · -- z ∈ A \ (q1 ∪ q2): pair (q1 : a1 -> b0) with (R : z -> b3)
                have hzA : z ∈ A := by
                  rcases Finset.mem_union.mp hzS with h12 | h3
                  · rcases Finset.mem_union.mp h12 with hA | h2
                    · exact hA
                    · exact False.elim (hz2 (List.mem_toFinset.mp h2))
                  · exact False.elim (hz1 (List.mem_toFinset.mp (Finset.mem_of_mem_erase h3)))
                have hza1 : a1 ≠ z := fun heq => hz1 (heq ▸ Walk.start_mem_support q1)
                refine ⟨a1, z, b0, b3, q1, R, ha1, hzA, hb0, hb3, hza1, hb3_ne.symm,
                  hq1_path, hR_path, ?_, hq1_minA,
                  fun v hv hvB => hq1_minB' v hv (Finset.mem_insert_of_mem hvB),
                  fun v hv hvA => hR_minS v hv (Finset.mem_union_left _ (Finset.mem_union_left _ hvA)),
                  hR_minB⟩
                intro v hv1 hvR
                have hvb0 : v ≠ b0 := fun heq => hb0_notR (heq ▸ hvR)
                have hvz : v = z := hR_minS v hvR
                  (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hvb0, List.mem_toFinset.mpr hv1⟩))
                exact hz1 (hvz ▸ hv1)
      · -- c1 = w (so c2 ∈ B since c1 ≠ c2): completely symmetric by swapping (q1, q2)!
        have hc1w : c1 = w := by
          rcases Finset.mem_insert.mp hc1 with rfl | hmem
          · rfl
          · exact False.elim (hc1B hmem)
        have hc2B : c2 ∈ B := by
          rcases Finset.mem_insert.mp hc2 with heq | hmem
          · exact False.elim (hc12 (hc1w.trans heq.symm))
          · exact hmem
        subst hc1w
        by_cases hc2b0 : c2 ≠ b0
        · have hb0_notq1 : b0 ∉ q1.support := fun hb0q1 =>
            hc1B (hq1_minB' b0 hb0q1 (Finset.mem_insert_of_mem hb0) ▸ hb0)
          have hb0_notq2 : b0 ∉ q2.support := fun hb0q2 =>
            hc2b0 (hq2_minB' b0 hb0q2 (Finset.mem_insert_of_mem hb0)).symm
          let q1' : G.Walk a1 b0 := q1.append (Walk.cons hwb0 Walk.nil)
          have hq1'_path : q1'.IsPath := by
            apply concat_paths_meeting_at_end q1 (Walk.cons hwb0 Walk.nil) hq1_path
              (by rw [Walk.isPath_def]; simp [G.ne_of_adj hwb0])
            intro v hv1 hve
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hve
            rcases hve with rfl | rfl
            · rfl
            · exact False.elim (hb0_notq1 hv1)
          refine ⟨a1, a2, b0, c2, q1', q2, ha1, ha2, hb0, hc2B, ha12, hc2b0.symm,
            hq1'_path, hq2_path, ?_, ?_, ?_, hq2_minA,
            fun v hv hvB => hq2_minB' v hv (Finset.mem_insert_of_mem hvB)⟩
          · intro v hv1' hv2
            rw [Walk.support_append, List.mem_append] at hv1'
            rcases hv1' with hv1 | hve
            · exact hq_disj v hv1 hv2
            · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hve
              exact hb0_notq2 (hve ▸ hv2)
          · intro v hv1' hvA
            rw [Walk.support_append, List.mem_append] at hv1'
            rcases hv1' with hv1 | hve
            · exact hq1_minA v hv1 hvA
            · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hve
              exact False.elim (Finset.disjoint_left.mp hdisj hvA (hve ▸ hb0))
          · intro v hv1' hvB
            rw [Walk.support_append, List.mem_append] at hv1'
            rcases hv1' with hv1 | hve
            · exact False.elim (hc1B (hq1_minB' v hv1 (Finset.mem_insert_of_mem hvB) ▸ hvB))
            · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hve
              exact hve
        · push Not at hc2b0
          subst c2
          let S_src := A ∪ q1.support.toFinset ∪ (q2.support.toFinset.erase b0)
          let B_tgt := B.erase b0
          have hS_ne : S_src.Nonempty := ⟨a1, Finset.mem_union_left _ (Finset.mem_union_left _ ha1)⟩
          have hB_ne : B_tgt.Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hb0]; omega
          have hb0_notq1 : b0 ∉ q1.support := fun hb0q1 =>
            hc1B (hq1_minB' b0 hb0q1 (Finset.mem_insert_of_mem hb0) ▸ hb0)
          have hb0_notS : b0 ∉ S_src := by
            simp only [S_src, Finset.mem_union, Finset.mem_erase, List.mem_toFinset, not_or]
            exact ⟨⟨Finset.disjoint_right.mp hdisj hb0, hb0_notq1⟩, by simp⟩
          obtain ⟨z, b3, R, hzS, hb3_er, hR_path, hb0_notR, hR_minS, hR_minB_er⟩ :=
            exists_minimal_between_avoid G h2c b0 S_src B_tgt hS_ne hB_ne hb0_notS (Finset.notMem_erase b0 B)
          have hb3 : b3 ∈ B := Finset.mem_of_mem_erase hb3_er
          have hb3_ne : b3 ≠ b0 := (Finset.mem_erase.mp hb3_er).1
          have hR_minB : ∀ v ∈ R.support, v ∈ B → v = b3 := fun v hv hvB =>
            hR_minB_er v hv (Finset.mem_erase.mpr ⟨fun heq => hb0_notR (heq ▸ hv), hvB⟩)
          by_cases hz1 : z ∈ q1.support
          · obtain ⟨q1p, _, hq1p_path, _, hq1p_sub, _, _, _⟩ := split_path_at q1 hq1_path hz1
            have hcat_path : (q1p.append R).IsPath := by
              apply concat_paths_meeting_at_end q1p R hq1p_path hR_path
              intro v hv1 hvR
              exact hR_minS v hvR (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (hq1p_sub v hv1))))
            refine ⟨a1, a2, b3, b0, q1p.append R, q2, ha1, ha2, hb3, hb0, ha12, hb3_ne,
              hcat_path, hq2_path, ?_, ?_, ?_, hq2_minA,
              fun v hv hvB => hq2_minB' v hv (Finset.mem_insert_of_mem hvB)⟩
            · intro v hvcat hv2
              rw [Walk.support_append, List.mem_append] at hvcat
              rcases hvcat with hv1p | hvR
              · exact hq_disj v (hq1p_sub v hv1p) hv2
              · have hvR' := List.tail_subset _ hvR
                have hvb0 : v ≠ b0 := fun heq => hb0_notR (heq ▸ hvR')
                have hvz : v = z := hR_minS v hvR'
                  (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hvb0, List.mem_toFinset.mpr hv2⟩))
                exact hq_disj v (hvz ▸ hz1) hv2
            · intro v hvcat hvA
              rw [Walk.support_append, List.mem_append] at hvcat
              rcases hvcat with hv1p | hvR
              · exact hq1_minA v (hq1p_sub v hv1p) hvA
              · have hvR' := List.tail_subset _ hvR
                have hvz : v = z := hR_minS v hvR' (Finset.mem_union_left _ (Finset.mem_union_left _ hvA))
                exact hq1_minA v (hvz ▸ hz1) hvA
            · intro v hvcat hvB
              rw [Walk.support_append, List.mem_append] at hvcat
              rcases hvcat with hv1p | hvR
              · exact False.elim (hc1B (hq1_minB' v (hq1p_sub v hv1p) (Finset.mem_insert_of_mem hvB) ▸ hvB))
              · exact hR_minB v (List.tail_subset _ hvR) hvB
          · by_cases hz2 : z ∈ q2.support
            · obtain ⟨q2p, q2s, hq2p_path, _, hq2p_sub, _, hinter2, _⟩ := split_path_at q2 hq2_path hz2
              have hzb0 : z ≠ b0 := fun heq => hb0_notR (heq ▸ Walk.start_mem_support R)
              have hb0_notq2p : b0 ∉ q2p.support := fun hb0p =>
                hzb0 (hinter2 b0 hb0p (Walk.end_mem_support q2s)).symm
              let q1' : G.Walk a1 b0 := q1.append (Walk.cons hwb0 Walk.nil)
              have hq1'_path : q1'.IsPath := by
                apply concat_paths_meeting_at_end q1 (Walk.cons hwb0 Walk.nil) hq1_path
                  (by rw [Walk.isPath_def]; simp [G.ne_of_adj hwb0])
                intro v hv1 hve
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hve
                rcases hve with rfl | rfl
                · rfl
                · exact False.elim (hb0_notq1 hv1)
              have hcat_path : (q2p.append R).IsPath := by
                apply concat_paths_meeting_at_end q2p R hq2p_path hR_path
                intro v hv2p hvR
                have hvb0 : v ≠ b0 := fun heq => hb0_notR (heq ▸ hvR)
                exact hR_minS v hvR (Finset.mem_union_right _
                  (Finset.mem_erase.mpr ⟨hvb0, List.mem_toFinset.mpr (hq2p_sub v hv2p)⟩))
              refine ⟨a1, a2, b0, b3, q1', q2p.append R, ha1, ha2, hb0, hb3, ha12, hb3_ne.symm,
                hq1'_path, hcat_path, ?_, ?_, ?_, ?_, ?_⟩
              · intro v hv1' hvcat
                rw [Walk.support_append, List.mem_append] at hv1' hvcat
                rcases hvcat with hv2p | hvR
                · rcases hv1' with hv1 | hve
                  · exact hq_disj v hv1 (hq2p_sub v hv2p)
                  · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hve
                    exact hb0_notq2p (hve ▸ hv2p)
                · have hvR' := List.tail_subset _ hvR
                  rcases hv1' with hv1 | hve
                  · have hvz : v = z := hR_minS v hvR'
                      (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hv1)))
                    exact hz1 (hvz ▸ hv1)
                  · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hve
                    exact hb0_notR (hve ▸ hvR')
              · intro v hv1' hvA
                rw [Walk.support_append, List.mem_append] at hv1'
                rcases hv1' with hv1 | hve
                · exact hq1_minA v hv1 hvA
                · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hve
                  exact False.elim (Finset.disjoint_left.mp hdisj hvA (hve ▸ hb0))
              · intro v hv1' hvB
                rw [Walk.support_append, List.mem_append] at hv1'
                rcases hv1' with hv1 | hve
                · exact False.elim (hc1B (hq1_minB' v hv1 (Finset.mem_insert_of_mem hvB) ▸ hvB))
                · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hve
                  exact hve
              · intro v hvcat hvA
                rw [Walk.support_append, List.mem_append] at hvcat
                rcases hvcat with hv2p | hvR
                · exact hq2_minA v (hq2p_sub v hv2p) hvA
                · have hvR' := List.tail_subset _ hvR
                  have hvz : v = z := hR_minS v hvR' (Finset.mem_union_left _ (Finset.mem_union_left _ hvA))
                  exact hq2_minA v (hvz ▸ hz2) hvA
              · intro v hvcat hvB
                rw [Walk.support_append, List.mem_append] at hvcat
                rcases hvcat with hv2p | hvR
                · have hvb0 : v = b0 := hq2_minB' v (hq2p_sub v hv2p) (Finset.mem_insert_of_mem hvB)
                  exact False.elim (hb0_notq2p (hvb0 ▸ hv2p))
                · exact hR_minB v (List.tail_subset _ hvR) hvB
            · have hzA : z ∈ A := by
                rcases Finset.mem_union.mp hzS with h12 | h3
                · rcases Finset.mem_union.mp h12 with hA | h1
                  · exact hA
                  · exact False.elim (hz1 (List.mem_toFinset.mp h1))
                · exact False.elim (hz2 (List.mem_toFinset.mp (Finset.mem_of_mem_erase h3)))
              have hza2 : z ≠ a2 := fun heq => hz2 (heq ▸ Walk.start_mem_support q2)
              refine ⟨z, a2, b3, b0, R, q2, hzA, ha2, hb3, hb0, hza2, hb3_ne,
                hR_path, hq2_path, ?_,
                fun v hv hvA => hR_minS v hv (Finset.mem_union_left _ (Finset.mem_union_left _ hvA)),
                hR_minB, hq2_minA,
                fun v hv hvB => hq2_minB' v hv (Finset.mem_insert_of_mem hvB)⟩
              intro v hvR hv2
              have hvb0 : v ≠ b0 := fun heq => hb0_notR (heq ▸ hvR)
              have hvz : v = z := hR_minS v hvR
                (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hvb0, List.mem_toFinset.mpr hv2⟩))
              exact hz2 (hvz ▸ hv2)

/-- Given an odd cycle `f : Fin L -> V` in a 2-connected graph `G` and distinct `x, y : V`,
    there exist an even `(x, y)`-path of length `l0` and an odd `(x, y)`-path of length `l1`
    with `l0 + l1 >= L + (if x ∈ range f then 0 else 2) + (if y ∈ range f then 0 else 2)`. -/
theorem exists_both_parity_paths_of_odd_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : IsTwoConnected G)
    {L : ℕ} [NeZero L] (hL3 : 3 ≤ L) (hLodd : L % 2 = 1)
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1)))
    (x y : V) (hxy : x ≠ y) :
    ∃ l0 l1 : ℕ, l0 % 2 = 0 ∧ l1 % 2 = 1 ∧
      L + (if x ∈ Finset.univ.image f then 0 else 2) + (if y ∈ Finset.univ.image f then 0 else 2) ≤ l0 + l1 ∧
      HasPath G x y l0 ∧ HasPath G x y l1 := by
  classical
  let C : Finset V := Finset.univ.image f
  have hCcard : C.card = L := by rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
  have h1v : (1 : Fin L).val = 1 := by show 1 % L = 1; exact Nat.mod_eq_of_lt (by omega)
  -- Helper: two arcs along f between distinct indices ia ≠ ib have lengths d and L - d
  have harcs : ∀ (ia ib : Fin L), ia ≠ ib →
      ∃ (d : ℕ) (w1 w2 : G.Walk (f ia) (f ib)),
        1 ≤ d ∧ d ≤ L - 1 ∧
        w1.IsPath ∧ w2.IsPath ∧ w1.length = d ∧ w2.length = L - d ∧
        (∀ v ∈ w1.support, v ∈ C) ∧ (∀ v ∈ w2.support, v ∈ C) := by
    intro ia ib hab
    let d := (ib.val + L - ia.val) % L
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hdiv : L ∣ (ib.val + L - ia.val) := Nat.dvd_of_mod_eq_zero hd0
      obtain ⟨q, hq⟩ := hdiv
      have hq1 : q = 1 := by
        have h1 : 0 < ib.val + L - ia.val := by have := ia.isLt; have := ib.isLt; omega
        have h2 : ib.val + L - ia.val < 2 * L := by have := ia.isLt; have := ib.isLt; omega
        nlinarith
      have heq : ia.val = ib.val := by have := ia.isLt; have := ib.isLt; rw [hq1, mul_one] at hq; omega
      exact hab (Fin.ext heq)
    have hd_lt : d < L := Nat.mod_lt _ (by omega)
    let g1 : Fin (d + 1) → V := fun t => f ⟨(ia.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
    have hg1_inj : Function.Injective g1 := by
      intro s t hst
      have hmod : (ia.val + s.val) % L = (ia.val + t.val) % L := congrArg Fin.val (hfinj hst)
      have hsL : s.val < L := by have := s.isLt; omega
      have htL : t.val < L := by have := t.isLt; omega
      have hst_eq : s.val = t.val := by
        have h1 : (ia.val + s.val) = L * ((ia.val + s.val) / L) + (ia.val + s.val) % L := (Nat.div_add_mod _ _).symm
        have h2 : (ia.val + t.val) = L * ((ia.val + t.val) / L) + (ia.val + t.val) % L := (Nat.div_add_mod _ _).symm
        have hq : (ia.val + s.val) / L = (ia.val + t.val) / L := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have : L * ((ia.val + s.val) / L + 1) ≤ L * ((ia.val + t.val) / L) := Nat.mul_le_mul_left L hlt
            nlinarith
          · have : L * ((ia.val + t.val) / L + 1) ≤ L * ((ia.val + s.val) / L) := Nat.mul_le_mul_left L hlt
            nlinarith
        rw [hq, hmod] at h1; omega
      exact Fin.ext hst_eq
    have hg1_adj : ∀ t : Fin d, G.Adj (g1 t.castSucc) (g1 t.succ) := by
      intro t
      have hstep : (⟨(ia.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) + 1 =
          ⟨(ia.val + (t.val + 1)) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        simp only [Fin.val_add, h1v, Nat.mod_add_mod, Nat.add_assoc]
      simpa [g1, hstep] using hfadj ⟨(ia.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
    have hg1_0 : g1 0 = f ia := by
      simp only [g1, Fin.val_zero, Nat.add_zero]
      congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt ia.isLt
    have hg1_last : g1 (Fin.last d) = f ib := by
      simp only [g1, Fin.val_last]
      congr 1; apply Fin.ext
      show (ia.val + (ib.val + L - ia.val) % L) % L = ib.val
      rw [Nat.add_mod_mod]
      have : ia.val + (ib.val + L - ia.val) = ib.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ib.isLt]
    let w1 := (walkOfFin g1 hg1_adj).copy hg1_0 hg1_last
    have hw1_path : w1.IsPath := by
      rw [Walk.isPath_def]
      simp only [w1, Walk.support_copy, walkOfFin_support]
      exact (List.nodup_ofFn).mpr hg1_inj
    have hw1_sub : ∀ v ∈ w1.support, v ∈ C := by
      intro v hv
      simp only [w1, Walk.support_copy, walkOfFin_support, List.mem_ofFn] at hv
      obtain ⟨t, rfl⟩ := hv
      exact Finset.mem_image_of_mem f (Finset.mem_univ _)
    -- Arc 2: going backwards from ia to ib, length L - d
    let e := L - d
    have he_pos : 1 ≤ e := by omega
    let g2 : Fin (e + 1) → V := fun t => f ⟨(ia.val + L - t.val) % L, Nat.mod_lt _ (by omega)⟩
    have hg2_inj : Function.Injective g2 := by
      intro s t hst
      have hmod : (ia.val + L - s.val) % L = (ia.val + L - t.val) % L := congrArg Fin.val (hfinj hst)
      have hsL : s.val < L := by have := s.isLt; omega
      have htL : t.val < L := by have := t.isLt; omega
      have hst_eq : s.val = t.val := by
        have h1 : (ia.val + L - s.val) = L * ((ia.val + L - s.val) / L) + (ia.val + L - s.val) % L := (Nat.div_add_mod _ _).symm
        have h2 : (ia.val + L - t.val) = L * ((ia.val + L - t.val) / L) + (ia.val + L - t.val) % L := (Nat.div_add_mod _ _).symm
        have hdiff1 : ia.val + L - s.val < ia.val + L - t.val + L := by omega
        have hdiff2 : ia.val + L - t.val < ia.val + L - s.val + L := by omega
        have hq : (ia.val + L - s.val) / L = (ia.val + L - t.val) / L := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have : L * ((ia.val + L - s.val) / L + 1) ≤ L * ((ia.val + L - t.val) / L) := Nat.mul_le_mul_left L hlt
            nlinarith
          · have : L * ((ia.val + L - t.val) / L + 1) ≤ L * ((ia.val + L - s.val) / L) := Nat.mul_le_mul_left L hlt
            nlinarith
        rw [hq, hmod] at h1; omega
      exact Fin.ext hst_eq
    have hg2_adj : ∀ t : Fin e, G.Adj (g2 t.castSucc) (g2 t.succ) := by
      intro t
      have htlt : t.val < e := t.isLt
      have hstep : (⟨(ia.val + L - (t.val + 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) + 1 =
          ⟨(ia.val + L - t.val) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        simp only [Fin.val_add, h1v, Nat.mod_add_mod]
        congr 1; omega
      have h := hfadj ⟨(ia.val + L - (t.val + 1)) % L, Nat.mod_lt _ (by omega)⟩
      rw [hstep] at h
      exact h.symm
    have hg2_0 : g2 0 = f ia := by
      simp only [g2, Fin.val_zero, Nat.sub_zero]
      congr 1; apply Fin.ext
      show (ia.val + L) % L = ia.val
      rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt ia.isLt
    have hg2_last : g2 (Fin.last e) = f ib := by
      simp only [g2, Fin.val_last]
      congr 1; apply Fin.ext
      show (ia.val + L - (L - (ib.val + L - ia.val) % L)) % L = ib.val
      have : ia.val + L - (L - d) = ia.val + d := by omega
      rw [this]
      show (ia.val + (ib.val + L - ia.val) % L) % L = ib.val
      rw [Nat.add_mod_mod]
      have h2 : ia.val + (ib.val + L - ia.val) = ib.val + L := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ib.isLt]
    let w2 := (walkOfFin g2 hg2_adj).copy hg2_0 hg2_last
    have hw2_path : w2.IsPath := by
      rw [Walk.isPath_def]
      simp only [w2, Walk.support_copy, walkOfFin_support]
      exact (List.nodup_ofFn).mpr hg2_inj
    have hw2_sub : ∀ v ∈ w2.support, v ∈ C := by
      intro v hv
      simp only [w2, Walk.support_copy, walkOfFin_support, List.mem_ofFn] at hv
      obtain ⟨t, rfl⟩ := hv
      exact Finset.mem_image_of_mem f (Finset.mem_univ _)
    exact ⟨d, w1, w2, hd_pos, by omega, hw1_path, hw2_path,
      by simp [w1, walkOfFin_length], by simp [w2, walkOfFin_length, e], hw1_sub, hw2_sub⟩
  -- Helper: given vertex-disjoint paths p1 : x -> f ia and p2 : y -> f ib meeting C only at f ia, f ib
  have hcombine : ∀ (ia ib : Fin L) (p1 : G.Walk x (f ia)) (p2 : G.Walk y (f ib)),
      ia ≠ ib → p1.IsPath → p2.IsPath →
      (∀ v ∈ p1.support, v ∉ p2.support) →
      (∀ v ∈ p1.support, v ∈ C → v = f ia) →
      (∀ v ∈ p2.support, v ∈ C → v = f ib) →
      ∃ l0 l1 : ℕ, l0 % 2 = 0 ∧ l1 % 2 = 1 ∧
        L + 2 * p1.length + 2 * p2.length = l0 + l1 ∧
        HasPath G x y l0 ∧ HasPath G x y l1 := by
    intro ia ib p1 p2 hiab hp1 hp2 hdisj12 hp1C hp2C
    obtain ⟨d, w1, w2, _, hdle, hw1, hw2, hw1len, hw2len, hw1C, hw2C⟩ := harcs ia ib hiab
    have hmk : ∀ (w : G.Walk (f ia) (f ib)), w.IsPath → (∀ v ∈ w.support, v ∈ C) →
        HasPath G x y (p1.length + w.length + p2.length) := by
      intro w hw hwC
      have hpw : (p1.append w).IsPath := by
        apply concat_paths_meeting_at_end p1 w hp1 hw
        intro v hv1 hvw
        exact hp1C v hv1 (hwC v hvw)
      have hall : ((p1.append w).append p2.reverse).IsPath := by
        apply concat_paths_meeting_at_end (p1.append w) p2.reverse hpw hp2.reverse
        intro v hv1w hv2r
        have hv2 : v ∈ p2.support := by rwa [Walk.support_reverse, List.mem_reverse] at hv2r
        rw [Walk.support_append, List.mem_append] at hv1w
        rcases hv1w with hv1 | hvw
        · exact False.elim (hdisj12 v hv1 hv2)
        · exact hp2C v hv2 (hwC v (List.tail_subset _ hvw))
      refine ⟨(p1.append w).append p2.reverse, hall, ?_⟩
      simp [Walk.length_append, Walk.length_reverse]
    have h1 := hmk w1 hw1 hw1C
    have h2 := hmk w2 hw2 hw2C
    rw [hw1len] at h1
    rw [hw2len] at h2
    by_cases hpar : (p1.length + d + p2.length) % 2 = 0
    · exact ⟨p1.length + d + p2.length, p1.length + (L - d) + p2.length, hpar, by omega, by omega, h1, h2⟩
    · exact ⟨p1.length + (L - d) + p2.length, p1.length + d + p2.length, by omega, by omega, by omega, h2, h1⟩
  -- Now split on whether x ∈ C and y ∈ C
  by_cases hxC : x ∈ C
  · obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp hxC
    by_cases hyC : y ∈ C
    · obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp hyC
      have hiab : ia ≠ ib := fun h => hxy (congrArg f h)
      obtain ⟨l0, l1, h0, h1, hsum, hp0, hp1⟩ :=
        hcombine ia ib Walk.nil Walk.nil hiab Walk.IsPath.nil Walk.IsPath.nil
          (by intro v hv1 hv2; simp at hv1 hv2; exact hxy (hv1.symm.trans hv2))
          (by intro v hv _; simp at hv; exact hv)
          (by intro v hv _; simp at hv; exact hv)
      refine ⟨l0, l1, h0, h1, ?_, hp0, hp1⟩
      change L + (if _ ∈ C then 0 else 2) + (if _ ∈ C then 0 else 2) ≤ _; simp [hxC, hyC]; simp at hsum; omega
    · -- x ∈ C, y ∉ C: find minimal path from y to C \ {f ia} in G - f ia
      have hC'ne : (C.erase (f ia)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hxC, hCcard]; omega
      obtain ⟨y', u2, p2, hy', hu2_er, hp2, hia_notp2, hp2_miny, hp2_minC'⟩ :=
        exists_minimal_between_avoid G h2c (f ia) {y} (C.erase (f ia))
          (Finset.singleton_nonempty y) hC'ne (by simp [hxy]) (Finset.notMem_erase _ C)
      have hy'eq : y' = y := Finset.mem_singleton.mp hy'
      subst hy'eq
      have hu2C : u2 ∈ C := Finset.mem_of_mem_erase hu2_er
      obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp hu2C
      have hfib_ne : f ib ≠ f ia := (Finset.mem_erase.mp hu2_er).1
      have hiab : ia ≠ ib := fun h => hfib_ne (congrArg f h.symm)
      have hp2_pos : 1 ≤ p2.length := by
        cases p2 with
        | nil => exact False.elim (hyC hu2C)
        | cons _ _ => simp
      obtain ⟨l0, l1, h0, h1, hsum, hp0, hp1⟩ :=
        hcombine ia ib Walk.nil p2 hiab Walk.IsPath.nil hp2
          (by intro v hv1 hv2; simp at hv1; subst hv1; exact hia_notp2 hv2)
          (by intro v hv _; simp at hv; exact hv)
          (by intro v hv hvC; exact hp2_minC' v hv (Finset.mem_erase.mpr ⟨fun heq => hia_notp2 (heq ▸ hv), hvC⟩))
      refine ⟨l0, l1, h0, h1, ?_, hp0, hp1⟩
      change L + (if _ ∈ C then 0 else 2) + (if _ ∈ C then 0 else 2) ≤ _; simp [hxC, hyC]; simp at hsum; omega
  · by_cases hyC : y ∈ C
    · -- x ∉ C, y ∈ C: symmetric to above
      obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp hyC
      have hC'ne : (C.erase (f ib)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hyC, hCcard]; omega
      obtain ⟨x', u1, p1, hx', hu1_er, hp1, hib_notp1, _, hp1_minC'⟩ :=
        exists_minimal_between_avoid G h2c (f ib) {x} (C.erase (f ib))
          (Finset.singleton_nonempty x) hC'ne (by simp [hxy.symm]) (Finset.notMem_erase _ C)
      have hx'eq : x' = x := Finset.mem_singleton.mp hx'
      subst hx'eq
      have hu1C : u1 ∈ C := Finset.mem_of_mem_erase hu1_er
      obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp hu1C
      have hfia_ne : f ia ≠ f ib := (Finset.mem_erase.mp hu1_er).1
      have hiab : ia ≠ ib := fun h => hfia_ne (congrArg f h)
      have hp1_pos : 1 ≤ p1.length := by
        cases p1 with
        | nil => exact False.elim (hxC hu1C)
        | cons _ _ => simp
      obtain ⟨l0, l1, h0, h1, hsum, hp0, hp1'⟩ :=
        hcombine ia ib p1 Walk.nil hiab hp1 Walk.IsPath.nil
          (by intro v hv1 hv2; simp at hv2; subst hv2; exact hib_notp1 hv1)
          (by intro v hv hvC; exact hp1_minC' v hv (Finset.mem_erase.mpr ⟨fun heq => hib_notp1 (heq ▸ hv), hvC⟩))
          (by intro v hv _; simp at hv; exact hv)
      refine ⟨l0, l1, h0, h1, ?_, hp0, hp1'⟩
      change L + (if _ ∈ C then 0 else 2) + (if _ ∈ C then 0 else 2) ≤ _; simp [hxC, hyC]; simp at hsum; omega
    · -- Neither x nor y in C: apply 2-path Menger from {x, y} to C!
      let A : Finset V := {x, y}
      have hdisj : Disjoint A C := by
        rw [Finset.disjoint_left]
        intro v hv
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> assumption
      have hA2 : 2 ≤ A.card := by rw [Finset.card_pair hxy]
      have hC2 : 2 ≤ C.card := by omega

      have hGconn : G.Connected := by
        have : Nonempty V := ⟨x⟩
        refine Connected.mk ?_
        intro u v
        by_cases huv : u = v
        · subst huv; rfl
        · have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
            rw [Finset.card_univ, Finset.card_pair huv]; exact h2c.1
          obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          obtain ⟨pw⟩ := h2c.2 w ⟨u, Ne.symm hw.1⟩ ⟨v, Ne.symm hw.2⟩
          exact ⟨liftWalk pw⟩
      obtain ⟨pw0⟩ := hGconn x (f 0)
      obtain ⟨a1, a2, u1, u2, p1, p2, ha1, ha2, hu1, hu2, ha12, hu12,
        hp1, hp2, hdisj12, _, hp1C, _, hp2C⟩ :=
        exists_two_disjoint_paths G h2c pw0.length A C hdisj hA2 hC2
          ⟨x, Finset.mem_insert_self x {y}, f 0, Finset.mem_image_of_mem f (Finset.mem_univ 0), pw0, rfl⟩
      obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp hu1
      obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp hu2
      have hiab : ia ≠ ib := fun h => hu12 (congrArg f h)
      have ha_cases : (a1 = x ∧ a2 = y) ∨ (a1 = y ∧ a2 = x) := by
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha1 ha2
        rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
        · exact False.elim (ha12 rfl)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact False.elim (ha12 rfl)
      have hp1_pos : 1 ≤ p1.length := by
        cases p1 with
        | nil => exact False.elim (Finset.disjoint_left.mp hdisj ha1 hu1)
        | cons _ _ => simp
      have hp2_pos : 1 ≤ p2.length := by
        cases p2 with
        | nil => exact False.elim (Finset.disjoint_left.mp hdisj ha2 hu2)
        | cons _ _ => simp
      rcases ha_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨l0, l1, h0, h1, hsum, hpa, hpb⟩ :=
          hcombine ia ib p1 p2 hiab hp1 hp2 hdisj12 hp1C hp2C
        refine ⟨l0, l1, h0, h1, ?_, hpa, hpb⟩
        change L + (if _ ∈ C then 0 else 2) + (if _ ∈ C then 0 else 2) ≤ _; simp [hxC, hyC]; omega
      · obtain ⟨l0, l1, h0, h1, hsum, hpa, hpb⟩ :=
          hcombine ib ia p2 p1 hiab.symm hp2 hp1 (fun v hv2 hv1 => hdisj12 v hv1 hv2) hp2C hp1C
        refine ⟨l0, l1, h0, h1, ?_, hpa, hpb⟩
        change L + (if _ ∈ C then 0 else 2) + (if _ ∈ C then 0 else 2) ≤ _; simp [hxC, hyC]; omega

/-- In a 2-connected non-bipartite graph, any two distinct vertices `x, y` have both an even
    and an odd `(x, y)`-path (so `l0 >= 2` and `l1 >= 1`). -/
theorem exists_both_parity_paths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : IsTwoConnected G) (hnb : ¬ G.IsBipartite)
    (x y : V) (hxy : x ≠ y) :
    ∃ l0 l1 : ℕ, l0 % 2 = 0 ∧ l1 % 2 = 1 ∧ 2 ≤ l0 ∧ 1 ≤ l1 ∧
      HasPath G x y l0 ∧ HasPath G x y l1 := by
  obtain ⟨L, hL3, hLodd, hc⟩ := exists_odd_cycle_of_not_isBipartite G hnb
  have : NeZero L := ⟨by omega⟩
  obtain ⟨f, hfinj, hfadj⟩ := exists_fin_adj_of_cycleGraph hL3 hc
  obtain ⟨l0, l1, h0, h1, _, hp0, hp1⟩ :=
    exists_both_parity_paths_of_odd_cycle G h2c hL3 hLodd f hfinj hfadj x y hxy
  have hl0_pos : 1 ≤ l0 := by
    obtain ⟨p, _, hlen⟩ := hp0
    cases p with
    | nil => exact False.elim (hxy rfl)
    | cons _ _ => simp at hlen; omega
  exact ⟨l0, l1, h0, h1, by omega, by omega, hp0, hp1⟩

/- ### Section 2: Cut-Vertex Decomposition & Asymmetric Bipartite (x, y)-Path Theorem -/

/-- A 2-connected graph is connected. -/
theorem connected_of_isTwoConnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h2c : IsTwoConnected G) : G.Connected := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by have := h2c.1; omega)
  refine Connected.mk ?_
  intro u v
  by_cases huv : u = v
  · subst huv; rfl
  · have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ, Finset.card_pair huv]; exact h2c.1
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    obtain ⟨pw⟩ := h2c.2 w ⟨u, Ne.symm hw.1⟩ ⟨v, Ne.symm hw.2⟩
    exact ⟨liftWalk pw⟩

/-- If `addEdge G x y` is 2-connected (so `|V| >= 3`), then `G` itself is connected. -/
theorem connected_of_addEdge_isTwoConnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y : V} (hxy : x ≠ y)
    (h2c : IsTwoConnected (addEdge G x y)) : G.Connected := by
  classical
  -- In addEdge G x y, deleting x leaves G - x connected (and all vertices of V \ {x} reachable from y in G - x),
  -- and deleting y leaves G - y connected (so x reaches any third vertex w in G - y)!
  have h3 : 3 ≤ Fintype.card V := h2c.1
  have hlt : ({x, y} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ, Finset.card_pair hxy]; exact h3
  obtain ⟨w0, _, hw0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw0
  -- Note that (addEdge G x y).induce {u | u ≠ x} = G.induce {u | u ≠ x}!
  have hreach_x : ∀ u : V, u ≠ x → G.Reachable u w0 := by
    intro u hux
    obtain ⟨p⟩ := h2c.2 x ⟨u, hux⟩ ⟨w0, hw0.1⟩
    have hp : (G.induce {v : V | v ≠ x}).Walk ⟨u, hux⟩ ⟨w0, hw0.1⟩ := by
      refine p.mapLe ?_
      intro a b hab
      simp only [SimpleGraph.induce_adj, adj_addEdge] at hab ⊢
      rcases hab with h | ⟨hax, _⟩ | ⟨_, hbx⟩
      · exact h
      · exact False.elim (a.2 hax)
      · exact False.elim (b.2 hbx)
    exact ⟨liftWalk hp⟩
  have hreach_y : G.Reachable x w0 := by
    obtain ⟨p⟩ := h2c.2 y ⟨x, hxy⟩ ⟨w0, hw0.2⟩
    have hp : (G.induce {v : V | v ≠ y}).Walk ⟨x, hxy⟩ ⟨w0, hw0.2⟩ := by
      refine p.mapLe ?_
      intro a b hab
      simp only [SimpleGraph.induce_adj, adj_addEdge] at hab ⊢
      rcases hab with h | ⟨_, hby⟩ | ⟨hay, _⟩
      · exact h
      · exact False.elim (b.2 hby)
      · exact False.elim (a.2 hay)
    exact ⟨liftWalk hp⟩
  have : Nonempty V := ⟨x⟩
  refine Connected.mk ?_
  intro u v
  have hu : G.Reachable u w0 := by
    by_cases hux : u = x
    · rw [hux]; exact hreach_y
    · exact hreach_x u hux
  have hv : G.Reachable v w0 := by
    by_cases hvx : v = x
    · rw [hvx]; exact hreach_y
    · exact hreach_x v hvx
  exact hu.trans hv.symm

/-- Every vertex in a 2-connected graph has degree at least 2. -/
theorem two_le_degree_of_isTwoConnected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h2c : IsTwoConnected G) (v : V) :
    2 ≤ G.degree v := by
  by_contra hlt
  have hle1 : (G.neighborFinset v).card ≤ 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hlt; omega
  have hconn := connected_of_isTwoConnected h2c
  have hcard := h2c.1
  -- If deg v = 0, v is isolated, impossible since |V| >= 3 and connected
  by_cases h0 : (G.neighborFinset v).card = 0
  · obtain ⟨u, huv⟩ : ∃ u : V, u ≠ v := by
      have : ({v} : Finset V).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_univ, Finset.card_singleton]; omega
      obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card this
      exact ⟨u, Finset.notMem_singleton.mp hu⟩
    obtain ⟨p⟩ := hconn v u
    cases p with
    | nil => exact huv rfl
    | @cons _ w _ hvw _ =>
      have : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v w).mpr hvw
      rw [Finset.card_eq_zero] at h0
      rw [h0] at this; exact Finset.notMem_empty w this
  · have h1 : (G.neighborFinset v).card = 1 := by omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    -- Deleting u isolates v from any third vertex w ∉ {u, v}!
    have huv : u ≠ v := by
      have : u ∈ G.neighborFinset v := by rw [hu]; exact Finset.mem_singleton_self u
      exact G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v u).mp this) |>.symm
    have hlt2 : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ, Finset.card_pair huv]; omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    obtain ⟨p⟩ := h2c.2 u ⟨v, huv.symm⟩ ⟨w, hw.1⟩
    cases p with
    | nil => exact hw.2 rfl
    | @cons _ z _ hvz _ =>
      have hz_adj : G.Adj v z.1 := hvz
      have hz_mem : z.1 ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v z.1).mpr hz_adj
      rw [hu, Finset.mem_singleton] at hz_mem
      exact z.2 hz_mem

/-- If `addEdge G x y` is 2-connected (`x ≠ y`) and `G` is NOT 2-connected, then `G` has a
    cut-vertex `c ∉ {x, y}` splitting `V` into `C1 ∪ {c}` (containing `x`) and `C2 ∪ {c}` (containing `y`)
    with no cross edges between `C1` and `C2`, and `addEdge (G.induce (C1 ∪ {c})) x c` 2-connected
    whenever `|C1| >= 2` (and similarly for `C2`). -/
theorem split_of_not_isTwoConnected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x y : V) (hxy : x ≠ y)
    (h2c : IsTwoConnected (addEdge G x y)) (hnot2c : ¬ IsTwoConnected G) :
    ∃ (c : V) (S1 S2 : Finset V) (hxS1 : x ∈ S1) (hcS1 : c ∈ S1) (hyS2 : y ∈ S2) (hcS2 : c ∈ S2),
      c ≠ x ∧ c ≠ y ∧
      S1 ∪ S2 = Finset.univ ∧ S1 ∩ S2 = {c} ∧
      (∀ u ∈ S1, ∀ v ∈ S2, u ≠ c → v ≠ c → ¬ G.Adj u v) ∧
      (G.induce (S1 : Set V)).Connected ∧ (G.induce (S2 : Set V)).Connected ∧
      (3 ≤ S1.card → IsTwoConnected (addEdge (G.induce (S1 : Set V)) ⟨x, hxS1⟩ ⟨c, hcS1⟩)) ∧
      (3 ≤ S2.card → IsTwoConnected (addEdge (G.induce (S2 : Set V)) ⟨c, hcS2⟩ ⟨y, hyS2⟩)) := by
  classical
  have h3 : 3 ≤ Fintype.card V := h2c.1
  have hcut : ∃ c : V, ¬ (G.induce {u : V | u ≠ c}).Connected := by
    by_contra hall
    push Not at hall
    exact hnot2c ⟨h3, hall⟩
  obtain ⟨c, hc_disc⟩ := hcut
  -- c cannot be x or y because (addEdge G x y) - x = G - x!
  have hcx : c ≠ x := by
    rintro rfl
    apply hc_disc
    have hconn := h2c.2 c
    have : Nonempty {u : V | u ≠ c} := hconn.nonempty
    refine Connected.mk ?_
    intro a b
    obtain ⟨p⟩ := hconn a b
    refine ⟨p.mapLe ?_⟩
    intro u v huv
    simp only [SimpleGraph.induce_adj, adj_addEdge] at huv ⊢
    rcases huv with h | ⟨huc, _⟩ | ⟨_, hvc⟩
    · exact h
    · exact False.elim (u.2 huc)
    · exact False.elim (v.2 hvc)
  have hcy : c ≠ y := by
    rintro rfl
    apply hc_disc
    have hconn := h2c.2 c
    have : Nonempty {u : V | u ≠ c} := hconn.nonempty
    refine Connected.mk ?_
    intro a b
    obtain ⟨p⟩ := hconn a b
    refine ⟨p.mapLe ?_⟩
    intro u v huv
    simp only [SimpleGraph.induce_adj, adj_addEdge] at huv ⊢
    rcases huv with h | ⟨_, hvc⟩ | ⟨huc, _⟩
    · exact h
    · exact False.elim (v.2 hvc)
    · exact False.elim (u.2 huc)
  let Hc := G.induce {u : V | u ≠ c}
  let x' : {u : V | u ≠ c} := ⟨x, hcx.symm⟩
  let y' : {u : V | u ≠ c} := ⟨y, hcy.symm⟩
  -- Every vertex in G - c is reachable in Hc from EITHER x' OR y' (since (addEdge G x y) - c is connected!)
  have hreach_xy : ∀ u : {v : V | v ≠ c}, Hc.Reachable u x' ∨ Hc.Reachable u y' := by
    have hwalk : ∀ {u v : {w : V | w ≠ c}} (p : ((addEdge G x y).induce {w : V | w ≠ c}).Walk u v),
        v = x' → Hc.Reachable u x' ∨ Hc.Reachable u y' := by
      intro u v p hv
      induction p with
      | nil => rw [hv]; exact Or.inl (Reachable.refl _)
      | @cons a b _ hab p' ih =>
        simp only [SimpleGraph.induce_adj, adj_addEdge] at hab
        rcases hab with hG | ⟨hax, _⟩ | ⟨hay, _⟩
        · rcases ih hv with hbx' | hby'
          · exact Or.inl ((Adj.reachable (G := Hc) hG).trans hbx')
          · exact Or.inr ((Adj.reachable (G := Hc) hG).trans hby')
        · left; have : a = x' := Subtype.ext hax; rw [this]
        · right; have : a = y' := Subtype.ext hay; rw [this]
    intro u
    obtain ⟨p⟩ := h2c.2 c u x'
    exact hwalk p rfl
  -- And x' is NOT reachable from y' in Hc (otherwise Hc would be connected!)
  have hnot_xy : ¬ Hc.Reachable x' y' := by
    intro hxy_r
    apply hc_disc
    have : Nonempty {u : V | u ≠ c} := ⟨x'⟩
    refine Connected.mk ?_
    intro a b
    have ha : Hc.Reachable a x' := (hreach_xy a).elim id (fun h => h.trans hxy_r.symm)
    have hb : Hc.Reachable b x' := (hreach_xy b).elim id (fun h => h.trans hxy_r.symm)
    exact ha.trans hb.symm
  let C1 : Finset V := Finset.univ.filter (fun u => ∃ hu : u ≠ c, Hc.Reachable ⟨u, hu⟩ x')
  let C2 : Finset V := Finset.univ.filter (fun u => ∃ hu : u ≠ c, Hc.Reachable ⟨u, hu⟩ y')
  let S1 : Finset V := insert c C1
  let S2 : Finset V := insert c C2
  have hxS1 : x ∈ S1 := Finset.mem_insert_of_mem (by simp [C1, hcx.symm]; exact Reachable.refl _)
  have hyS2 : y ∈ S2 := Finset.mem_insert_of_mem (by simp [C2, hcy.symm]; exact Reachable.refl _)
  have hcS1 : c ∈ S1 := Finset.mem_insert_self c C1
  have hcS2 : c ∈ S2 := Finset.mem_insert_self c C2
  have hcover : S1 ∪ S2 = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, S1, S2, Finset.mem_insert, C1, C2, Finset.mem_filter, true_and]
    by_cases huc : u = c
    · exact Or.inl (Or.inl huc)
    · rcases hreach_xy ⟨u, huc⟩ with h1 | h2
      · exact Or.inl (Or.inr ⟨huc, h1⟩)
      · exact Or.inr (Or.inr ⟨huc, h2⟩)
  have hinter : S1 ∩ S2 = {c} := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_singleton, S1, S2, Finset.mem_insert, C1, C2, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1 | ⟨huc, h1⟩, h2 | ⟨_, h2⟩⟩
      · exact h1
      · exact h1
      · exact h2
      · exact False.elim (hnot_xy (h1.symm.trans h2))
    · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
  have hno_cross : ∀ u ∈ S1, ∀ v ∈ S2, u ≠ c → v ≠ c → ¬ G.Adj u v := by
    intro u hu1 v hv2 huc hvc huv
    have huC1 : Hc.Reachable ⟨u, huc⟩ x' := by
      rcases Finset.mem_insert.mp hu1 with rfl | h
      · exact False.elim (huc rfl)
      · exact (Finset.mem_filter.mp h).2.2
    have hvC2 : Hc.Reachable ⟨v, hvc⟩ y' := by
      rcases Finset.mem_insert.mp hv2 with rfl | h
      · exact False.elim (hvc rfl)
      · exact (Finset.mem_filter.mp h).2.2
    have huv_Hc : Hc.Adj ⟨u, huc⟩ ⟨v, hvc⟩ := huv
    exact hnot_xy ((huC1.symm.trans (Adj.reachable huv_Hc)).trans hvC2)
  have hGconn : G.Connected := connected_of_addEdge_isTwoConnected hxy h2c
  -- Helper: G[S1] is connected (every u ∈ C1 reaches x in C1, and c reaches x in S1)
  have hS1_conn : (G.induce (S1 : Set V)).Connected := by
    obtain ⟨p_cx⟩ := hGconn c x
    let q : G.Walk c x := p_cx.toPath.1
    have hqpath : q.IsPath := p_cx.toPath.2
    have hcx_S1 : (G.induce (S1 : Set V)).Reachable ⟨c, hcS1⟩ ⟨x, hxS1⟩ := by
      cases hq : q with
      | nil => exact False.elim (hcx rfl)
      | @cons _ w _ hcw q' =>
        have hc_not_q' : c ∉ q'.support := by
          have hnod := (hq ▸ hqpath).support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnod
          exact hnod.1
        have hall_C1 : ∀ {u v : V} (r : G.Walk u v), v = x → c ∉ r.support →
            ∃ huS1 : u ∈ S1, (G.induce (S1 : Set V)).Reachable ⟨u, huS1⟩ ⟨x, hxS1⟩ := by
          intro u v r hv hnot
          induction r with
          | nil => subst hv; exact ⟨hxS1, Reachable.refl _⟩
          | @cons a b _ hab r'' ih =>
            have hnot'' : c ∉ r''.support := fun h => hnot (List.mem_cons_of_mem _ h)
            obtain ⟨hbS1, hbx⟩ := ih hv hnot''
            have ha : a ≠ c := fun h => hnot (h ▸ Walk.start_mem_support _)
            have hb : b ≠ c := fun h => hnot'' (h ▸ Walk.start_mem_support _)
            have haS1 : a ∈ S1 := Finset.mem_insert_of_mem (by
              simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and]
              have hbC1 : Hc.Reachable ⟨b, hb⟩ x' := by
                rcases Finset.mem_insert.mp hbS1 with hbc | hmem
                · exact False.elim (hb hbc)
                · exact (Finset.mem_filter.mp hmem).2.2
              exact ⟨ha, (Adj.reachable (G := Hc) (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hab).trans hbC1⟩)
            exact ⟨haS1, (Adj.reachable (G := G.induce (S1 : Set V)) (u := ⟨a, haS1⟩) (v := ⟨b, hbS1⟩) hab).trans hbx⟩
        obtain ⟨hwS1, hwx⟩ := hall_C1 q' rfl hc_not_q'
        exact (Adj.reachable (G := G.induce (S1 : Set V)) (u := ⟨c, hcS1⟩) (v := ⟨w, hwS1⟩) hcw).trans hwx
    have hC1_to_x : ∀ u : {v : V | v ∈ S1}, (G.induce (S1 : Set V)).Reachable u ⟨x, hxS1⟩ := by
      intro ⟨u, hu⟩
      rcases Finset.mem_insert.mp hu with rfl | huC1
      · exact hcx_S1
      · obtain ⟨_, ⟨pw⟩⟩ := (Finset.mem_filter.mp huC1).2
        have hlift : ∀ {a b : {v : V | v ≠ c}} (r : Hc.Walk a b), b = x' →
            ∀ (haS1 : a.1 ∈ S1), (G.induce (S1 : Set V)).Reachable ⟨a.1, haS1⟩ ⟨x, hxS1⟩ := by
          intro a b r hb haS1
          induction r with
          | nil => subst hb; exact Reachable.refl _
          | @cons a0 b0 _ hab0 r' ih =>
            have hbS1 : b0.1 ∈ S1 := Finset.mem_insert_of_mem (by
              simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨b0.2, hb ▸ ⟨r'⟩⟩)
            exact (Adj.reachable (G := G.induce (S1 : Set V)) (u := ⟨a0.1, haS1⟩) (v := ⟨b0.1, hbS1⟩) hab0).trans (ih hb hbS1)
        exact hlift pw rfl hu
    have : Nonempty {v : V | v ∈ S1} := ⟨⟨x, hxS1⟩⟩
    refine Connected.mk ?_
    intro a b
    exact (hC1_to_x a).trans (hC1_to_x b).symm
  -- Symmetric: G[S2] is connected
  have hS2_conn : (G.induce (S2 : Set V)).Connected := by
    obtain ⟨p_cy⟩ := hGconn c y
    let q : G.Walk c y := p_cy.toPath.1
    have hqpath : q.IsPath := p_cy.toPath.2
    have hcy_S2 : (G.induce (S2 : Set V)).Reachable ⟨c, hcS2⟩ ⟨y, hyS2⟩ := by
      cases hq : q with
      | nil => exact False.elim (hcy rfl)
      | @cons _ w _ hcw q' =>
        have hc_not_q' : c ∉ q'.support := by
          have hnod := (hq ▸ hqpath).support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnod
          exact hnod.1
        have hall_C2 : ∀ {u v : V} (r : G.Walk u v), v = y → c ∉ r.support →
            ∃ huS2 : u ∈ S2, (G.induce (S2 : Set V)).Reachable ⟨u, huS2⟩ ⟨y, hyS2⟩ := by
          intro u v r hv hnot
          induction r with
          | nil => subst hv; exact ⟨hyS2, Reachable.refl _⟩
          | @cons a b _ hab r'' ih =>
            have hnot'' : c ∉ r''.support := fun h => hnot (List.mem_cons_of_mem _ h)
            obtain ⟨hbS2, hby⟩ := ih hv hnot''
            have ha : a ≠ c := fun h => hnot (h ▸ Walk.start_mem_support _)
            have hb : b ≠ c := fun h => hnot'' (h ▸ Walk.start_mem_support _)
            have haS2 : a ∈ S2 := Finset.mem_insert_of_mem (by
              simp only [C2, Finset.mem_filter, Finset.mem_univ, true_and]
              have hbC2 : Hc.Reachable ⟨b, hb⟩ y' := by
                rcases Finset.mem_insert.mp hbS2 with hbc | hmem
                · exact False.elim (hb hbc)
                · exact (Finset.mem_filter.mp hmem).2.2
              exact ⟨ha, (Adj.reachable (G := Hc) (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hab).trans hbC2⟩)
            exact ⟨haS2, (Adj.reachable (G := G.induce (S2 : Set V)) (u := ⟨a, haS2⟩) (v := ⟨b, hbS2⟩) hab).trans hby⟩
        obtain ⟨hwS2, hwy⟩ := hall_C2 q' rfl hc_not_q'
        exact (Adj.reachable (G := G.induce (S2 : Set V)) (u := ⟨c, hcS2⟩) (v := ⟨w, hwS2⟩) hcw).trans hwy
    have hC2_to_y : ∀ u : {v : V | v ∈ S2}, (G.induce (S2 : Set V)).Reachable u ⟨y, hyS2⟩ := by
      intro ⟨u, hu⟩
      rcases Finset.mem_insert.mp hu with rfl | huC2
      · exact hcy_S2
      · obtain ⟨_, ⟨pw⟩⟩ := (Finset.mem_filter.mp huC2).2
        have hlift : ∀ {a b : {v : V | v ≠ c}} (r : Hc.Walk a b), b = y' →
            ∀ (haS2 : a.1 ∈ S2), (G.induce (S2 : Set V)).Reachable ⟨a.1, haS2⟩ ⟨y, hyS2⟩ := by
          intro a b r hb haS2
          induction r with
          | nil => subst hb; exact Reachable.refl _
          | @cons a0 b0 _ hab0 r' ih =>
            have hbS2 : b0.1 ∈ S2 := Finset.mem_insert_of_mem (by
              simp only [C2, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨b0.2, hb ▸ ⟨r'⟩⟩)
            exact (Adj.reachable (G := G.induce (S2 : Set V)) (u := ⟨a0.1, haS2⟩) (v := ⟨b0.1, hbS2⟩) hab0).trans (ih hb hbS2)
        exact hlift pw rfl hu
    have : Nonempty {v : V | v ∈ S2} := ⟨⟨y, hyS2⟩⟩
    refine Connected.mk ?_
    intro a b
    exact (hC2_to_y a).trans (hC2_to_y b).symm
  -- Helper: addEdge (G.induce S1) x c is 2-connected when |S1| >= 3
  have h2c1 : 3 ≤ S1.card →
      IsTwoConnected (addEdge (G.induce (S1 : Set V)) ⟨x, hxS1⟩ ⟨c, hcS1⟩) := by
    intro hS1_3
    refine ⟨by simpa [Fintype.card_coe] using hS1_3, ?_⟩
    intro u
    by_cases huc : u.1 = c
    · -- Deleting c leaves C1, which is connected because every vertex in C1 reaches x in C1!
      have : Nonempty {v : (S1 : Set V) | v ≠ u} :=
        ⟨⟨⟨x, hxS1⟩, fun heq => hcx (huc.symm.trans (congrArg Subtype.val heq).symm)⟩⟩
      refine Connected.mk ?_
      intro a b
      have hreach_a : ∀ z : {v : (S1 : Set V) | v ≠ u},
          ((addEdge (G.induce (S1 : Set V)) ⟨x, hxS1⟩ ⟨c, hcS1⟩).induce {v | v ≠ u}).Reachable z
            ⟨⟨x, hxS1⟩, fun heq => hcx (huc.symm.trans (congrArg Subtype.val heq).symm)⟩ := by
        intro z
        have hzc : z.1.1 ≠ c := fun h => z.2 (Subtype.ext (h.trans huc.symm))
        have hzC1 : Hc.Reachable ⟨z.1.1, hzc⟩ x' := by
          rcases Finset.mem_insert.mp z.1.2 with h1 | h2
          · exact False.elim (hzc h1)
          · exact (Finset.mem_filter.mp h2).2.2
        obtain ⟨pw⟩ := hzC1
        have hlift : ∀ {a0 b0 : {v : V | v ≠ c}} (r : Hc.Walk a0 b0), b0 = x' →
            ∀ (ha0S1 : a0.1 ∈ S1),
              ((addEdge (G.induce (S1 : Set V)) ⟨x, hxS1⟩ ⟨c, hcS1⟩).induce {v | v ≠ u}).Reachable
                ⟨⟨a0.1, ha0S1⟩, fun heq => a0.2 ((congrArg Subtype.val heq).trans huc)⟩
                ⟨⟨x, hxS1⟩, fun heq => hcx (huc.symm.trans (congrArg Subtype.val heq).symm)⟩ := by
          intro a0 b0 r hb0 ha0S1
          induction r with
          | nil => subst hb0; exact Reachable.refl _
          | @cons a1 b1 _ hab1 r' ih =>
            have hb1S1 : b1.1 ∈ S1 := Finset.mem_insert_of_mem (by
              simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨b1.2, hb0 ▸ ⟨r'⟩⟩)
            have hadj : ((addEdge (G.induce (S1 : Set V)) ⟨x, hxS1⟩ ⟨c, hcS1⟩).induce {v | v ≠ u}).Adj
                ⟨⟨a1.1, ha0S1⟩, fun heq => a1.2 ((congrArg Subtype.val heq).trans huc)⟩
                ⟨⟨b1.1, hb1S1⟩, fun heq => b1.2 ((congrArg Subtype.val heq).trans huc)⟩ := by
              simp only [SimpleGraph.induce_adj, adj_addEdge]
              exact Or.inl hab1
            exact (Adj.reachable hadj).trans (ih hb0 hb1S1)
        exact hlift pw rfl z.1.2
      exact (hreach_a a).trans (hreach_a b).symm
    · -- Deleting u ≠ c: in (addEdge G x y) - u, every vertex of S1 \ {u} reaches c;
      -- any walk from z ∈ S1 \ {u} to c in (addEdge G x y) - u: if it enters C2, it must do so via edge (x, y)
      -- (since no other edge leaves C1 into C2 without passing through c!), and then we shortcut x -> c directly!
      let G1 := (addEdge (G.induce (S1 : Set V)) ⟨x, hxS1⟩ ⟨c, hcS1⟩).induce {v | v ≠ u}
      have hc_ne_u : (⟨c, hcS1⟩ : (S1 : Set V)) ≠ u := fun h => huc (congrArg Subtype.val h).symm
      have hto_c : ∀ z : {v : (S1 : Set V) | v ≠ u}, G1.Reachable z ⟨⟨c, hcS1⟩, hc_ne_u⟩ := by
        intro z
        obtain ⟨pw⟩ := h2c.2 u.1 ⟨z.1.1, fun h => z.2 (Subtype.ext h)⟩ ⟨c, Ne.symm huc⟩
        -- Induction on pw: whenever we are at a vertex in S1, we can reach c in G1
        let c' : {v : V | v ≠ u.1} := ⟨c, Ne.symm huc⟩
        have hwalk : ∀ {a b : {v : V | v ≠ u.1}} (r : ((addEdge G x y).induce {v : V | v ≠ u.1}).Walk a b),
            b = c' → ∀ (haS1 : a.1 ∈ S1), G1.Reachable ⟨⟨a.1, haS1⟩, fun h => a.2 (congrArg Subtype.val h)⟩ ⟨⟨c, hcS1⟩, hc_ne_u⟩ := by
          intro a b r hb haS1
          induction r with
          | nil => subst hb; exact Reachable.refl _
          | @cons a0 b0 _ hab0 r' ih =>
            by_cases ha0c : a0.1 = c
            · have : (⟨⟨a0.1, haS1⟩, fun h => a0.2 (congrArg Subtype.val h)⟩ : {v : (S1 : Set V) | v ≠ u}) =
                  ⟨⟨c, hcS1⟩, hc_ne_u⟩ := Subtype.ext (Subtype.ext ha0c)
              rw [this]
            · simp only [SimpleGraph.induce_adj, adj_addEdge] at hab0
              rcases hab0 with hG | ⟨hax, _⟩ | ⟨hay, _⟩
              · have hb0S1 : b0.1 ∈ S1 := by
                  by_cases hb0c : b0.1 = c
                  · exact hb0c ▸ hcS1
                  · by_contra hb0_not
                    have hb0S2 : b0.1 ∈ S2 := by
                      have hu_all : b0.1 ∈ S1 ∪ S2 := by rw [hcover]; exact Finset.mem_univ _
                      exact (Finset.mem_union.mp hu_all).resolve_left hb0_not
                    exact hno_cross a0.1 haS1 b0.1 hb0S2 ha0c hb0c hG
                have hadj : G1.Adj ⟨⟨a0.1, haS1⟩, fun h => a0.2 (congrArg Subtype.val h)⟩ ⟨⟨b0.1, hb0S1⟩, fun h => b0.2 (congrArg Subtype.val h)⟩ := by
                  simp only [G1, SimpleGraph.induce_adj, adj_addEdge]; exact Or.inl hG
                exact (Adj.reachable hadj).trans (ih hb hb0S1)
              · -- a0.1 = x: use the added edge (x, c) directly!
                have hadj : G1.Adj ⟨⟨a0.1, haS1⟩, fun h => a0.2 (congrArg Subtype.val h)⟩ ⟨⟨c, hcS1⟩, hc_ne_u⟩ := by
                  simp only [G1, SimpleGraph.induce_adj, adj_addEdge]
                  exact Or.inr ⟨Or.inl ⟨Subtype.ext hax, trivial⟩, fun h => ha0c (congrArg Subtype.val h)⟩
                exact Adj.reachable hadj
              · -- a0.1 = y: impossible since y ∈ S2 \ {c} and a0.1 ∈ S1 \ {c}!
                have : a0.1 ∈ S1 ∩ S2 := Finset.mem_inter.mpr ⟨haS1, hay ▸ hyS2⟩
                rw [hinter, Finset.mem_singleton] at this
                exact False.elim (ha0c this)
        exact hwalk pw rfl z.1.2
      have : Nonempty {v : (S1 : Set V) | v ≠ u} := ⟨⟨⟨c, hcS1⟩, hc_ne_u⟩⟩
      refine Connected.mk ?_
      intro a b
      exact (hto_c a).trans (hto_c b).symm
  -- Symmetric: addEdge (G.induce S2) c y is 2-connected when |S2| >= 3
  have h2c2 : 3 ≤ S2.card →
      IsTwoConnected (addEdge (G.induce (S2 : Set V)) ⟨c, hcS2⟩ ⟨y, hyS2⟩) := by
    intro hS2_3
    refine ⟨by simpa [Fintype.card_coe] using hS2_3, ?_⟩
    intro u
    by_cases huc : u.1 = c
    · have : Nonempty {v : (S2 : Set V) | v ≠ u} :=
        ⟨⟨⟨y, hyS2⟩, fun heq => hcy (huc.symm.trans (congrArg Subtype.val heq).symm)⟩⟩
      refine Connected.mk ?_
      intro a b
      have hreach_a : ∀ z : {v : (S2 : Set V) | v ≠ u},
          ((addEdge (G.induce (S2 : Set V)) ⟨c, hcS2⟩ ⟨y, hyS2⟩).induce {v | v ≠ u}).Reachable z
            ⟨⟨y, hyS2⟩, fun heq => hcy (huc.symm.trans (congrArg Subtype.val heq).symm)⟩ := by
        intro z
        have hzc : z.1.1 ≠ c := fun h => z.2 (Subtype.ext (h.trans huc.symm))
        have hzC2 : Hc.Reachable ⟨z.1.1, hzc⟩ y' := by
          rcases Finset.mem_insert.mp z.1.2 with h1 | h2
          · exact False.elim (hzc h1)
          · exact (Finset.mem_filter.mp h2).2.2
        obtain ⟨pw⟩ := hzC2
        have hlift : ∀ {a0 b0 : {v : V | v ≠ c}} (r : Hc.Walk a0 b0), b0 = y' →
            ∀ (ha0S2 : a0.1 ∈ S2),
              ((addEdge (G.induce (S2 : Set V)) ⟨c, hcS2⟩ ⟨y, hyS2⟩).induce {v | v ≠ u}).Reachable
                ⟨⟨a0.1, ha0S2⟩, fun heq => a0.2 ((congrArg Subtype.val heq).trans huc)⟩
                ⟨⟨y, hyS2⟩, fun heq => hcy (huc.symm.trans (congrArg Subtype.val heq).symm)⟩ := by
          intro a0 b0 r hb0 ha0S2
          induction r with
          | nil => subst hb0; exact Reachable.refl _
          | @cons a1 b1 _ hab1 r' ih =>
            have hb1S2 : b1.1 ∈ S2 := Finset.mem_insert_of_mem (by
              simp only [C2, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨b1.2, hb0 ▸ ⟨r'⟩⟩)
            have hadj : ((addEdge (G.induce (S2 : Set V)) ⟨c, hcS2⟩ ⟨y, hyS2⟩).induce {v | v ≠ u}).Adj
                ⟨⟨a1.1, ha0S2⟩, fun heq => a1.2 ((congrArg Subtype.val heq).trans huc)⟩
                ⟨⟨b1.1, hb1S2⟩, fun heq => b1.2 ((congrArg Subtype.val heq).trans huc)⟩ := by
              simp only [SimpleGraph.induce_adj, adj_addEdge]
              exact Or.inl hab1
            exact (Adj.reachable hadj).trans (ih hb0 hb1S2)
        exact hlift pw rfl z.1.2
      exact (hreach_a a).trans (hreach_a b).symm
    · let G2 := (addEdge (G.induce (S2 : Set V)) ⟨c, hcS2⟩ ⟨y, hyS2⟩).induce {v | v ≠ u}
      have hc_ne_u : (⟨c, hcS2⟩ : (S2 : Set V)) ≠ u := fun h => huc (congrArg Subtype.val h).symm
      have hto_c : ∀ z : {v : (S2 : Set V) | v ≠ u}, G2.Reachable z ⟨⟨c, hcS2⟩, hc_ne_u⟩ := by
        intro z
        obtain ⟨pw⟩ := h2c.2 u.1 ⟨z.1.1, fun h => z.2 (Subtype.ext h)⟩ ⟨c, Ne.symm huc⟩
        let c' : {v : V | v ≠ u.1} := ⟨c, Ne.symm huc⟩
        have hwalk : ∀ {a b : {v : V | v ≠ u.1}} (r : ((addEdge G x y).induce {v : V | v ≠ u.1}).Walk a b),
            b = c' → ∀ (haS2 : a.1 ∈ S2), G2.Reachable ⟨⟨a.1, haS2⟩, fun h => a.2 (congrArg Subtype.val h)⟩ ⟨⟨c, hcS2⟩, hc_ne_u⟩ := by
          intro a b r hb haS2
          induction r with
          | nil => subst hb; exact Reachable.refl _
          | @cons a0 b0 _ hab0 r' ih =>
            by_cases ha0c : a0.1 = c
            · have : (⟨⟨a0.1, haS2⟩, fun h => a0.2 (congrArg Subtype.val h)⟩ : {v : (S2 : Set V) | v ≠ u}) =
                  ⟨⟨c, hcS2⟩, hc_ne_u⟩ := Subtype.ext (Subtype.ext ha0c)
              rw [this]
            · simp only [SimpleGraph.induce_adj, adj_addEdge] at hab0
              rcases hab0 with hG | ⟨hax, _⟩ | ⟨hay, _⟩
              · have hb0S2 : b0.1 ∈ S2 := by
                  by_cases hb0c : b0.1 = c
                  · exact hb0c ▸ hcS2
                  · by_contra hb0_not
                    have hb0S1 : b0.1 ∈ S1 := by
                      have hu_all : b0.1 ∈ S1 ∪ S2 := by rw [hcover]; exact Finset.mem_univ _
                      exact (Finset.mem_union.mp hu_all).resolve_right hb0_not
                    exact hno_cross b0.1 hb0S1 a0.1 haS2 hb0c ha0c hG.symm
                have hadj : G2.Adj ⟨⟨a0.1, haS2⟩, fun h => a0.2 (congrArg Subtype.val h)⟩ ⟨⟨b0.1, hb0S2⟩, fun h => b0.2 (congrArg Subtype.val h)⟩ := by
                  simp only [G2, SimpleGraph.induce_adj, adj_addEdge]; exact Or.inl hG
                exact (Adj.reachable hadj).trans (ih hb hb0S2)
              · have : a0.1 ∈ S1 ∩ S2 := Finset.mem_inter.mpr ⟨hax ▸ hxS1, haS2⟩
                rw [hinter, Finset.mem_singleton] at this
                exact False.elim (ha0c this)
              · have hadj : G2.Adj ⟨⟨a0.1, haS2⟩, fun h => a0.2 (congrArg Subtype.val h)⟩ ⟨⟨c, hcS2⟩, hc_ne_u⟩ := by
                  simp only [G2, SimpleGraph.induce_adj, adj_addEdge]
                  exact Or.inr ⟨Or.inr ⟨Subtype.ext hay, trivial⟩, fun h => ha0c (congrArg Subtype.val h)⟩
                exact Adj.reachable hadj
        exact hwalk pw rfl z.1.2
      have : Nonempty {v : (S2 : Set V) | v ≠ u} := ⟨⟨⟨c, hcS2⟩, hc_ne_u⟩⟩
      refine Connected.mk ?_
      intro a b
      exact (hto_c a).trans (hto_c b).symm
  exact ⟨c, S1, S2, hxS1, hcS1, hyS2, hcS2, hcx, hcy, hcover, hinter, hno_cross, hS1_conn, hS2_conn, h2c1, h2c2⟩

/-- Minimal end-block extraction: if `G` is 2-connected, `x ≠ y`, `|V| >= 4`, and `G - y` is NOT
    2-connected, then there exist `c ≠ y` and nonempty `D ⊆ V \ {x, y, c}` such that:
    - no edge joins `D` to `V \ (D ∪ {c, y})`,
    - `G[D ∪ {c, y}] + c y` is 2-connected,
    - `G[V \ (D ∪ {y})]` is connected (containing `x` and `c`). -/
theorem minimal_endblock_of_delete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x y : V) (hxy : x ≠ y)
    (h2c : IsTwoConnected G) (h4 : 4 ≤ Fintype.card V)
    (hnot2c : ¬ IsTwoConnected (G.induce {u : V | u ≠ y})) :
    ∃ (c : V) (D : Finset V),
      c ≠ y ∧ D.Nonempty ∧ x ∉ D ∧ y ∉ D ∧ c ∉ D ∧
      (insert y (insert c D)).card < Fintype.card V ∧
      (∀ u ∈ D, ∀ v : V, G.Adj u v → v ∈ D ∨ v = c ∨ v = y) ∧
      IsTwoConnected (addEdge (G.induce ((insert y (insert c D) : Finset V) : Set V))
        ⟨c, by simp⟩ ⟨y, by simp⟩) ∧
      (G.induce ((Finset.univ \ (insert y D) : Finset V) : Set V)).Connected := by
  classical
  let Hy := G.induce {u : V | u ≠ y}
  have hHy_card : 3 ≤ Fintype.card {u : V | u ≠ y} := by
    have h1 : Fintype.card {u : V | u ≠ y} = (Finset.univ.erase y).card := by
      rw [← Fintype.card_coe]; apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun u => by simp)
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]; omega
  have hHy_conn : Hy.Connected := h2c.2 y
  -- A valid pair (c, D): c ≠ y, D nonempty, x ∉ D, y ∉ D, c ∉ D, D connected in G, no edges from D to V \ (D ∪ {c, y})
  let Valid : ℕ → Prop := fun k =>
    ∃ (c : V) (D : Finset V),
      D.card = k ∧ c ≠ y ∧ D.Nonempty ∧ x ∉ D ∧ y ∉ D ∧ c ∉ D ∧
      (insert y (insert c D)).card < Fintype.card V ∧
      (G.induce (D : Set V)).Connected ∧
      (∀ u ∈ D, ∀ v : V, G.Adj u v → v ∈ D ∨ v = c ∨ v = y)
  have hex : ∃ k, Valid k := by
    have hcut : ∃ c : {u : V | u ≠ y}, ¬ (Hy.induce {u | u ≠ c}).Connected := by
      by_contra hall; push Not at hall; exact hnot2c ⟨hHy_card, hall⟩
    obtain ⟨⟨c, hcy⟩, hc_disc⟩ := hcut
    let Hcy := Hy.induce {u | u ≠ ⟨c, hcy⟩}
    -- Pick a connected component of Hcy NOT containing x!
    have hu0_ex : ∃ u0 : {u : {v : V | v ≠ y} | u ≠ ⟨c, hcy⟩},
        ∀ (v : {u : {v : V | v ≠ y} | u ≠ ⟨c, hcy⟩}), Hcy.Reachable u0 v → v.1.1 ≠ x := by
      by_cases hxc : x = c
      · have hlt : ({y, c} : Finset V).card < (Finset.univ : Finset V).card := by
          rw [Finset.card_univ, Finset.card_pair (Ne.symm hcy)]; omega
        obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        exact ⟨⟨⟨w, hw.1⟩, fun h => hw.2 (congrArg Subtype.val h)⟩,
          fun v _ hvx => v.2 (Subtype.ext (hvx.trans hxc))⟩
      · have hx_ne : (⟨x, hxy⟩ : {v : V | v ≠ y}) ≠ ⟨c, hcy⟩ := fun h => hxc (congrArg Subtype.val h)
        have hex0 : ∃ u0 : {u : {v : V | v ≠ y} | u ≠ ⟨c, hcy⟩}, ¬ Hcy.Reachable u0 ⟨⟨x, hxy⟩, hx_ne⟩ := by
          by_contra hall; push Not at hall
          apply hc_disc
          have : Nonempty {u : {v : V | v ≠ y} | u ≠ ⟨c, hcy⟩} := ⟨⟨⟨x, hxy⟩, hx_ne⟩⟩
          refine Connected.mk ?_
          intro a b; exact (hall a).trans (hall b).symm
        obtain ⟨u0, hu0⟩ := hex0
        exact ⟨u0, fun v hr hvx => hu0 (hr.trans (by
          have : v = ⟨⟨x, hxy⟩, hx_ne⟩ := Subtype.ext (Subtype.ext hvx)
          rw [this]))⟩
    obtain ⟨u0, hu0⟩ := hu0_ex
    let D : Finset V := Finset.univ.filter (fun v =>
      ∃ (hvy : v ≠ y) (hvc : (⟨v, hvy⟩ : {u : V | u ≠ y}) ≠ ⟨c, hcy⟩), Hcy.Reachable u0 ⟨⟨v, hvy⟩, hvc⟩)
    have hu0D : u0.1.1 ∈ D := by
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u0.1.2, u0.2, Reachable.refl _⟩
    have hxD : x ∉ D := by
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
      intro h1 h2 hr; exact hu0 ⟨⟨x, h1⟩, h2⟩ hr rfl
    have hyD : y ∉ D := by
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
      intro h1; exact False.elim (h1 rfl)
    have hcD : c ∉ D := by
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
      intro h1 h2; exact False.elim (h2 (Subtype.ext rfl))
    have hD_adj : ∀ u ∈ D, ∀ v : V, G.Adj u v → v ∈ D ∨ v = c ∨ v = y := by
      intro u hu v huv
      by_cases hvy : v = y
      · exact Or.inr (Or.inr hvy)
      · by_cases hvc : v = c
        · exact Or.inr (Or.inl hvc)
        · left
          obtain ⟨huy, huc, hr⟩ := (Finset.mem_filter.mp hu).2
          have hvc' : (⟨v, hvy⟩ : {w : V | w ≠ y}) ≠ ⟨c, hcy⟩ := fun h => hvc (congrArg Subtype.val h)
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hvy, hvc', hr.trans (Adj.reachable (G := Hcy) huv)⟩
    have hD_conn : (G.induce (D : Set V)).Connected := by
      have : Nonempty (D : Set V) := ⟨⟨u0.1.1, hu0D⟩⟩
      refine Connected.mk ?_
      intro a b
      have hto_u0 : ∀ z : (D : Set V), (G.induce (D : Set V)).Reachable ⟨u0.1.1, hu0D⟩ z := by
        intro ⟨z, hz⟩
        obtain ⟨hzy, hzc, ⟨pw⟩⟩ := (Finset.mem_filter.mp hz).2
        have hlift_rev : ∀ {a0 b0 : {u : {v : V | v ≠ y} | u ≠ ⟨c, hcy⟩}} (r : Hcy.Walk a0 b0),
            Hcy.Reachable u0 a0 →
            ∀ (ha0D : a0.1.1 ∈ D) (hb0D : b0.1.1 ∈ D),
              (G.induce (D : Set V)).Reachable ⟨a0.1.1, ha0D⟩ ⟨b0.1.1, hb0D⟩ := by
          intro a0 b0 r hra0 ha0D hb0D
          induction r with
          | nil => exact Reachable.refl _
          | @cons a1 b1 _ hab1 r' ih =>
            have hrb1 : Hcy.Reachable u0 b1 := hra0.trans (Adj.reachable hab1)
            have hb1D : b1.1.1 ∈ D := by
              simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨b1.1.2, b1.2, hrb1⟩
            exact (Adj.reachable (G := G.induce (D : Set V)) (u := ⟨a1.1.1, ha0D⟩) (v := ⟨b1.1.1, hb1D⟩) hab1).trans
              (ih hrb1 hb1D hb0D)
        exact hlift_rev pw (Reachable.refl _) hu0D hz
      exact (hto_u0 a).symm.trans (hto_u0 b)
    have hD_lt_card : (insert y (insert c D)).card < Fintype.card V := by
      -- Since Hcy is disconnected, there is some w1 in Hcy NOT reachable from u0!
      have hex_out : ∃ w1 : {u : {v : V | v ≠ y} | u ≠ ⟨c, hcy⟩}, ¬ Hcy.Reachable u0 w1 := by
        by_contra hall; push Not at hall
        apply hc_disc
        have : Nonempty {u : {v : V | v ≠ y} | u ≠ ⟨c, hcy⟩} := ⟨u0⟩
        refine Connected.mk ?_
        intro a b; exact (hall a).symm.trans (hall b)
      obtain ⟨w1, hw1⟩ := hex_out
      have hw1_not : w1.1.1 ∉ insert y (insert c D) := by
        simp only [Finset.mem_insert, not_or]
        refine ⟨w1.1.2, fun h => w1.2 (Subtype.ext h), ?_⟩
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
        intro h1 h2 hr
        exact hw1 (by convert hr)
      calc (insert y (insert c D)).card
          < (insert w1.1.1 (insert y (insert c D))).card := by rw [Finset.card_insert_of_notMem hw1_not]; omega
        _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (fun _ _ => Finset.mem_univ _)
        _ = Fintype.card V := Finset.card_univ
    exact ⟨D.card, c, D, rfl, hcy, ⟨u0.1.1, hu0D⟩, hxD, hyD, hcD, hD_lt_card, hD_conn, hD_adj⟩
  -- Take a minimal Valid pair (c, D)!
  let k0 := Nat.find hex
  obtain ⟨c, D, hDcard, hcy, hDne, hxD, hyD, hcD, hDlt, hDconn, hDadj⟩ := Nat.find_spec hex
  have hmin : ∀ k < k0, ¬ Valid k := fun k hlt => Nat.find_min hex hlt
  -- D has an edge to c (since Hy is connected and x ∉ D) and an edge to y (since G - c is connected!)
  have hedge_c : ∃ u ∈ D, G.Adj u c := by
    obtain ⟨u0, hu0⟩ := hDne
    have hu0y : u0 ≠ y := fun h => hyD (h ▸ hu0)
    obtain ⟨p⟩ := hHy_conn ⟨u0, hu0y⟩ ⟨c, hcy⟩
    -- Walk in Hy from u0 ∈ D to c ∉ D: first exit from D must hit c!
    have hexit : ∀ {a b : {v : V | v ≠ y}} (r : Hy.Walk a b), b = ⟨c, hcy⟩ → a.1 ∈ D → ∃ u ∈ D, G.Adj u c := by
      intro a b r hb haD
      induction r with
      | nil => subst hb; exact False.elim (hcD haD)
      | @cons a0 b0 _ hab0 r' ih =>
        rcases hDadj a0.1 haD b0.1 hab0 with hb0D | hb0c | hb0y
        · exact ih hb hb0D
        · exact ⟨a0.1, haD, hb0c ▸ hab0⟩
        · exact False.elim (b0.2 hb0y)
    exact hexit p rfl hu0
  have hedge_y : ∃ u ∈ D, G.Adj u y := by
    obtain ⟨u0, hu0⟩ := hDne
    have hu0c : u0 ≠ c := fun h => hcD (h ▸ hu0)
    obtain ⟨p⟩ := h2c.2 c ⟨u0, hu0c⟩ ⟨y, hcy.symm⟩
    have hexit : ∀ {a b : {v : V | v ≠ c}} (r : (G.induce {v : V | v ≠ c}).Walk a b),
        b = ⟨y, hcy.symm⟩ → a.1 ∈ D → ∃ u ∈ D, G.Adj u y := by
      intro a b r hb haD
      induction r with
      | nil => subst hb; exact False.elim (hyD haD)
      | @cons a0 b0 _ hab0 r' ih =>
        rcases hDadj a0.1 haD b0.1 hab0 with hb0D | hb0c | hb0y
        · exact ih hb hb0D
        · exact False.elim (b0.2 hb0c)
        · exact ⟨a0.1, haD, hb0y ▸ hab0⟩
    exact hexit p rfl hu0
  let S : Finset V := insert y (insert c D)
  have hScard : 3 ≤ S.card := by
    have h1 : c ∉ D := hcD
    have h2 : y ∉ insert c D := by simp [hcy.symm, hyD]
    rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1]
    have : 1 ≤ D.card := Finset.card_pos.mpr hDne
    omega
  -- Prove addEdge (G.induce S) c y is 2-connected!
  have h2cS : IsTwoConnected (addEdge (G.induce (S : Set V)) ⟨c, by simp [S]⟩ ⟨y, by simp [S]⟩) := by
    refine ⟨by simpa [Fintype.card_coe] using hScard, ?_⟩
    intro u
    let GS := (addEdge (G.induce (S : Set V)) ⟨c, by simp [S]⟩ ⟨y, by simp [S]⟩).induce {v | v ≠ u}
    by_cases huy : u.1 = y
    · -- Deleting y leaves D ∪ {c}: D is connected and has an edge to c!
      obtain ⟨uc, hucD, huc_adj⟩ := hedge_c
      have huc_ne : (⟨uc, by simp [S, hucD]⟩ : (S : Set V)) ≠ u := fun h => hyD ((congrArg Subtype.val h).trans huy ▸ hucD)
      have hc_ne : (⟨c, by simp [S]⟩ : (S : Set V)) ≠ u := fun h => hcy ((congrArg Subtype.val h).trans huy)
      have hto_c : ∀ z : {v : (S : Set V) | v ≠ u}, GS.Reachable z ⟨⟨c, by simp [S]⟩, hc_ne⟩ := by
        intro z
        have hz_cases : z.1.1 = c ∨ z.1.1 ∈ D := by
          have hzS := z.1.2
          simp only [S, Finset.mem_coe, Finset.mem_insert] at hzS
          rcases hzS with h1 | h2 | h3
          · exact False.elim (z.2 (Subtype.ext (h1.trans huy.symm)))
          · exact Or.inl h2
          · exact Or.inr h3
        rcases hz_cases with hzc | hzD
        · have : z = ⟨⟨c, by simp [S]⟩, hc_ne⟩ := Subtype.ext (Subtype.ext hzc)
          rw [this]
        · obtain ⟨pw⟩ := hDconn ⟨z.1.1, hzD⟩ ⟨uc, hucD⟩
          have hlift : ∀ {a0 b0 : (D : Set V)} (r : (G.induce (D : Set V)).Walk a0 b0), b0 = ⟨uc, hucD⟩ →
              GS.Reachable ⟨⟨a0.1, by simp [S, a0.2]⟩, fun h => hyD ((congrArg Subtype.val h).trans huy ▸ a0.2)⟩
                ⟨⟨uc, by simp [S, hucD]⟩, huc_ne⟩ := by
            intro a0 b0 r hb0
            induction r with
            | nil => subst hb0; exact Reachable.refl _
            | @cons a1 b1 _ hab1 r' ih =>
              have hadj : GS.Adj ⟨⟨a1.1, by simp [S, a1.2]⟩, fun h => hyD ((congrArg Subtype.val h).trans huy ▸ a1.2)⟩
                  ⟨⟨b1.1, by simp [S, b1.2]⟩, fun h => hyD ((congrArg Subtype.val h).trans huy ▸ b1.2)⟩ := by
                simp only [GS, SimpleGraph.induce_adj, adj_addEdge]; exact Or.inl hab1
              exact (Adj.reachable hadj).trans (ih hb0)
          have hstep : GS.Adj ⟨⟨uc, by simp [S, hucD]⟩, huc_ne⟩ ⟨⟨c, by simp [S]⟩, hc_ne⟩ := by
            simp only [GS, SimpleGraph.induce_adj, adj_addEdge]; exact Or.inl huc_adj
          exact (hlift pw rfl).trans (Adj.reachable hstep)
      have : Nonempty {v : (S : Set V) | v ≠ u} := ⟨⟨⟨c, by simp [S]⟩, hc_ne⟩⟩
      refine Connected.mk ?_
      intro a b; exact (hto_c a).trans (hto_c b).symm
    · by_cases huc : u.1 = c
      · -- Deleting c leaves D ∪ {y}: D is connected and has an edge to y!
        obtain ⟨uy, huyD, huy_adj⟩ := hedge_y
        have huy_ne : (⟨uy, by simp [S, huyD]⟩ : (S : Set V)) ≠ u := fun h => hcD ((congrArg Subtype.val h).trans huc ▸ huyD)
        have hy_ne : (⟨y, by simp [S]⟩ : (S : Set V)) ≠ u := fun h => hcy ((congrArg Subtype.val h).trans huc).symm
        have hto_y : ∀ z : {v : (S : Set V) | v ≠ u}, GS.Reachable z ⟨⟨y, by simp [S]⟩, hy_ne⟩ := by
          intro z
          have hz_cases : z.1.1 = y ∨ z.1.1 ∈ D := by
            have hzS := z.1.2
            simp only [S, Finset.mem_coe, Finset.mem_insert] at hzS
            rcases hzS with h1 | h2 | h3
            · exact Or.inl h1
            · exact False.elim (z.2 (Subtype.ext (h2.trans huc.symm)))
            · exact Or.inr h3
          rcases hz_cases with hzy | hzD
          · have : z = ⟨⟨y, by simp [S]⟩, hy_ne⟩ := Subtype.ext (Subtype.ext hzy)
            rw [this]
          · obtain ⟨pw⟩ := hDconn ⟨z.1.1, hzD⟩ ⟨uy, huyD⟩
            have hlift : ∀ {a0 b0 : (D : Set V)} (r : (G.induce (D : Set V)).Walk a0 b0), b0 = ⟨uy, huyD⟩ →
                GS.Reachable ⟨⟨a0.1, by simp [S, a0.2]⟩, fun h => hcD ((congrArg Subtype.val h).trans huc ▸ a0.2)⟩
                  ⟨⟨uy, by simp [S, huyD]⟩, huy_ne⟩ := by
              intro a0 b0 r hb0
              induction r with
              | nil => subst hb0; exact Reachable.refl _
              | @cons a1 b1 _ hab1 r' ih =>
                have hadj : GS.Adj ⟨⟨a1.1, by simp [S, a1.2]⟩, fun h => hcD ((congrArg Subtype.val h).trans huc ▸ a1.2)⟩
                    ⟨⟨b1.1, by simp [S, b1.2]⟩, fun h => hcD ((congrArg Subtype.val h).trans huc ▸ b1.2)⟩ := by
                  simp only [GS, SimpleGraph.induce_adj, adj_addEdge]; exact Or.inl hab1
                exact (Adj.reachable hadj).trans (ih hb0)
            have hstep : GS.Adj ⟨⟨uy, by simp [S, huyD]⟩, huy_ne⟩ ⟨⟨y, by simp [S]⟩, hy_ne⟩ := by
              simp only [GS, SimpleGraph.induce_adj, adj_addEdge]; exact Or.inl huy_adj
            exact (hlift pw rfl).trans (Adj.reachable hstep)
        have : Nonempty {v : (S : Set V) | v ≠ u} := ⟨⟨⟨y, by simp [S]⟩, hy_ne⟩⟩
        refine Connected.mk ?_
        intro a b; exact (hto_y a).trans (hto_y b).symm
      · -- Deleting u ∈ D: by minimality of |D|, every vertex of D \ {u} reaches c in (D ∪ {c}) \ {u},
        -- and y reaches c directly via the added edge (c, y)!
        have huD : u.1 ∈ D := by
          have huS := u.2
          simp only [S, Finset.mem_coe, Finset.mem_insert] at huS
          rcases huS with h1 | h2 | h3
          · exact False.elim (huy h1)
          · exact False.elim (huc h2)
          · exact h3
        have hc_ne : (⟨c, by simp [S]⟩ : (S : Set V)) ≠ u := fun h => huc (congrArg Subtype.val h).symm
        have hy_ne : (⟨y, by simp [S]⟩ : (S : Set V)) ≠ u := fun h => huy (congrArg Subtype.val h).symm
        have hy_to_c : GS.Reachable ⟨⟨y, by simp [S]⟩, hy_ne⟩ ⟨⟨c, by simp [S]⟩, hc_ne⟩ := by
          refine Adj.reachable ?_
          simp [GS, adj_addEdge]; exact Or.inr (Ne.symm hcy)
        -- Every z ∈ D \ {u} must reach c in GS! Otherwise the component D' of z in (G[D] - u) has |D'| < |D| and is Valid!
        have hto_c : ∀ z : {v : (S : Set V) | v ≠ u}, GS.Reachable z ⟨⟨c, by simp [S]⟩, hc_ne⟩ := by
          intro z
          by_cases hzy : z.1.1 = y
          · have : z = ⟨⟨y, by simp [S]⟩, hy_ne⟩ := Subtype.ext (Subtype.ext hzy)
            rw [this]; exact hy_to_c
          · by_cases hzc : z.1.1 = c
            · have : z = ⟨⟨c, by simp [S]⟩, hc_ne⟩ := Subtype.ext (Subtype.ext hzc)
              rw [this]
            · by_contra hnot
              have hzD : z.1.1 ∈ D := by
                have hzS := z.1.2
                simp only [S, Finset.mem_coe, Finset.mem_insert] at hzS
                rcases hzS with h1 | h2 | h3
                · exact False.elim (hzy h1)
                · exact False.elim (hzc h2)
                · exact h3
              -- Let D' be the component of z in G[D \ {u}]
              let HDu := G.induce ((D.erase u.1 : Finset V) : Set V)
              have hz_er : z.1.1 ∈ D.erase u.1 := Finset.mem_erase.mpr ⟨fun h => z.2 (Subtype.ext h), hzD⟩
              let D' : Finset V := Finset.univ.filter (fun v =>
                ∃ hv : v ∈ D.erase u.1, HDu.Reachable ⟨z.1.1, hz_er⟩ ⟨v, hv⟩)
              have hD'sub : D' ⊆ D.erase u.1 := fun v hv => (Finset.mem_filter.mp hv).2.1
              have hD'lt : D'.card < k0 := by
                show D'.card < Nat.find hex
                rw [← hDcard]
                calc D'.card ≤ (D.erase u.1).card := Finset.card_le_card hD'sub
                  _ < D.card := Finset.card_erase_lt_of_mem huD
              have hzD' : z.1.1 ∈ D' := by
                simp only [D', Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hz_er, Reachable.refl _⟩
              have hD'subD : D' ⊆ D := hD'sub.trans (Finset.erase_subset u.1 D)
              have hD'adj : ∀ w ∈ D', ∀ v : V, G.Adj w v → v ∈ D' ∨ v = u.1 ∨ v = y := by
                intro w hw v hwv
                have hwD : w ∈ D := hD'subD hw
                rcases hDadj w hwD v hwv with hvD | hvc | hvy
                · by_cases hvu : v = u.1
                  · exact Or.inr (Or.inl hvu)
                  · left
                    obtain ⟨hw_er, hr⟩ := (Finset.mem_filter.mp hw).2
                    have hv_er : v ∈ D.erase u.1 := Finset.mem_erase.mpr ⟨hvu, hvD⟩
                    simp only [D', Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨hv_er, hr.trans (Adj.reachable (G := HDu) hwv)⟩
                · -- w ∈ D' is adjacent to c! Then z reaches w in D' ⊆ GS, and w -> c in GS, contradicting hnot!
                  obtain ⟨hw_er, ⟨pw⟩⟩ := (Finset.mem_filter.mp hw).2
                  have hzw : GS.Reachable z ⟨⟨w, by simp [S, hwD]⟩, fun h => (Finset.mem_erase.mp hw_er).1 (congrArg Subtype.val h)⟩ := by
                    have hlift : ∀ {a0 b0 : ((D.erase u.1 : Finset V) : Set V)} (r : HDu.Walk a0 b0),
                        GS.Reachable ⟨⟨a0.1, by simp [S, Finset.mem_of_mem_erase a0.2]⟩,
                            fun h => (Finset.mem_erase.mp a0.2).1 (congrArg Subtype.val h)⟩
                          ⟨⟨b0.1, by simp [S, Finset.mem_of_mem_erase b0.2]⟩,
                            fun h => (Finset.mem_erase.mp b0.2).1 (congrArg Subtype.val h)⟩ := by
                      intro a0 b0 r
                      induction r with
                      | nil => exact Reachable.refl _
                      | @cons a1 b1 _ hab1 r' ih =>
                        have hadj : GS.Adj
                            ⟨⟨a1.1, by simp [S, Finset.mem_of_mem_erase a1.2]⟩,
                              fun h => (Finset.mem_erase.mp a1.2).1 (congrArg Subtype.val h)⟩
                            ⟨⟨b1.1, by simp [S, Finset.mem_of_mem_erase b1.2]⟩,
                              fun h => (Finset.mem_erase.mp b1.2).1 (congrArg Subtype.val h)⟩ := by
                          simp only [GS, SimpleGraph.induce_adj, adj_addEdge]; exact Or.inl hab1
                        exact (Adj.reachable hadj).trans ih
                    exact hlift pw
                  have hwc : GS.Adj ⟨⟨w, by simp [S, hwD]⟩, fun h => (Finset.mem_erase.mp hw_er).1 (congrArg Subtype.val h)⟩ ⟨⟨c, by simp [S]⟩, hc_ne⟩ := by
                    simp only [GS, SimpleGraph.induce_adj, adj_addEdge]; exact Or.inl (hvc ▸ hwv)
                  exact False.elim (hnot (hzw.trans (Adj.reachable hwc)))
                · exact Or.inr (Or.inr hvy)
              have hD'conn : (G.induce (D' : Set V)).Connected := by
                have : Nonempty (D' : Set V) := ⟨⟨z.1.1, hzD'⟩⟩
                refine Connected.mk ?_
                intro a b
                have hto : ∀ t : (D' : Set V), (G.induce (D' : Set V)).Reachable ⟨z.1.1, hzD'⟩ t := by
                  intro ⟨t, ht⟩
                  obtain ⟨ht_er, ⟨pw⟩⟩ := (Finset.mem_filter.mp ht).2
                  have hlift : ∀ {a0 b0 : ((D.erase u.1 : Finset V) : Set V)} (r : HDu.Walk a0 b0),
                      HDu.Reachable ⟨z.1.1, hz_er⟩ a0 →
                      ∀ (ha0 : a0.1 ∈ D') (hb0 : b0.1 ∈ D'),
                        (G.induce (D' : Set V)).Reachable ⟨a0.1, ha0⟩ ⟨b0.1, hb0⟩ := by
                    intro a0 b0 r hra0 ha0 hb0
                    induction r with
                    | nil => exact Reachable.refl _
                    | @cons a1 b1 _ hab1 r' ih =>
                      have hrb1 : HDu.Reachable ⟨z.1.1, hz_er⟩ b1 := hra0.trans (Adj.reachable hab1)
                      have hb1D' : b1.1 ∈ D' := by
                        simp only [D', Finset.mem_filter, Finset.mem_univ, true_and]
                        exact ⟨b1.2, hrb1⟩
                      exact (Adj.reachable (G := G.induce (D' : Set V)) (u := ⟨a1.1, ha0⟩) (v := ⟨b1.1, hb1D'⟩) hab1).trans
                        (ih hrb1 hb1D' hb0)
                  exact hlift pw (Reachable.refl _) hzD' ht
                exact (hto a).symm.trans (hto b)
              have hD'lt_card : (insert y (insert u.1 D')).card < Fintype.card V := by
                have hc_not : c ∉ insert y (insert u.1 D') := by
                  simp only [Finset.mem_insert, not_or]
                  exact ⟨hcy, Ne.symm huc, fun h => hcD (hD'subD h)⟩
                calc (insert y (insert u.1 D')).card
                    < (insert c (insert y (insert u.1 D'))).card := by rw [Finset.card_insert_of_notMem hc_not]; omega
                  _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (fun _ _ => Finset.mem_univ _)
                  _ = Fintype.card V := Finset.card_univ
              exact hmin D'.card hD'lt ⟨u.1, D', rfl, huy, ⟨z.1.1, hzD'⟩,
                fun h => hxD (hD'subD h), fun h => hyD (hD'subD h),
                fun h => (Finset.mem_erase.mp (hD'sub h)).1 rfl, hD'lt_card, hD'conn, hD'adj⟩
        have : Nonempty {v : (S : Set V) | v ≠ u} := ⟨⟨⟨c, by simp [S]⟩, hc_ne⟩⟩
        refine Connected.mk ?_
        intro a b; exact (hto_c a).trans (hto_c b).symm
  -- Finally, prove G[V \ (D ∪ {y})] is connected!
  have hrest_conn : (G.induce ((Finset.univ \ (insert y D) : Finset V) : Set V)).Connected := by
    let R : Finset V := Finset.univ \ insert y D
    have hcR : c ∈ R := by simp [R, hcy, hcD]
    have hto_c : ∀ z : (R : Set V), (G.induce (R : Set V)).Reachable z ⟨c, hcR⟩ := by
      intro ⟨z, hz⟩
      have hzy : z ≠ y := by simp only [R, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_insert, not_or] at hz; exact hz.2.1
      have hzD : z ∉ D := by simp only [R, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_insert, not_or] at hz; exact hz.2.2
      obtain ⟨pw⟩ := hHy_conn ⟨z, hzy⟩ ⟨c, hcy⟩
      have hmemR : ∀ {u : {v : V | v ≠ y}}, u.1 ∉ D → u.1 ∈ R := fun {u} huD =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          simp only [Finset.mem_insert, not_or]; exact ⟨u.2, huD⟩⟩
      have hwalk : ∀ {a b : {v : V | v ≠ y}} (r : Hy.Walk a b), b = ⟨c, hcy⟩ →
          ∀ (haD : a.1 ∉ D), (G.induce (R : Set V)).Reachable ⟨a.1, hmemR haD⟩ ⟨c, hcR⟩ := by
        intro a b r hb haD
        induction r with
        | nil => subst hb; exact Reachable.refl _
        | @cons a0 b0 _ hab0 r' ih =>
          by_cases ha0c : a0.1 = c
          · have : (⟨a0.1, hmemR haD⟩ : (R : Set V)) = ⟨c, hcR⟩ := Subtype.ext ha0c
            rw [this]
          · have hb0D : b0.1 ∉ D := by
              intro hb0D
              rcases hDadj b0.1 hb0D a0.1 hab0.symm with ha1 | ha2 | ha3
              · exact haD ha1
              · exact ha0c ha2
              · exact a0.2 ha3
            have hadj : (G.induce (R : Set V)).Adj ⟨a0.1, hmemR haD⟩ ⟨b0.1, hmemR hb0D⟩ := hab0
            exact (Adj.reachable hadj).trans (ih hb hb0D)
      exact hwalk pw rfl hzD
    have : Nonempty (R : Set V) := ⟨⟨c, hcR⟩⟩
    refine Connected.mk ?_
    intro a b; exact (hto_c a).trans (hto_c b).symm
  exact ⟨c, D, hcy, hDne, hxD, hyD, hcD, hDlt, hDadj, h2cS, hrest_conn⟩

/-- Helper: degree of `w ∈ S` in `G.induce S` when all neighbors of `w` in `G` lie in `S`. -/
theorem degree_induce_of_closed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (w : V) (hw : w ∈ S)
    (hclosed : ∀ v : V, G.Adj w v → v ∈ S) :
    (G.induce (S : Set V)).degree ⟨w, hw⟩ = G.degree w := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (u : (S : Set V)) _ => u.1) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact hu
  · intro u1 _ u2 _ h; exact Subtype.ext h
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    exact ⟨⟨v, hclosed v hv⟩, by rw [SimpleGraph.mem_neighborFinset]; exact hv, rfl⟩

/-- Helper: degree of `w` in `G - y` equals `G.degree w - (if G.Adj w y then 1 else 0)`. -/
theorem degree_delete_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y w : V) (hwy : w ≠ y) :
    (G.induce {u : V | u ≠ y}).degree ⟨w, hwy⟩ =
      G.degree w - (if G.Adj w y then 1 else 0) := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hcard_er : ((G.neighborFinset w).erase y).card =
      (G.neighborFinset w).card - (if G.Adj w y then 1 else 0) := by
    by_cases hadj : G.Adj w y
    · simp only [hadj, ↓reduceIte]
      exact Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G w y).mpr hadj)
    · simp only [hadj, ↓reduceIte, Nat.sub_zero]
      rw [Finset.erase_eq_of_notMem]
      intro h; exact hadj ((SimpleGraph.mem_neighborFinset G w y).mp h)
  rw [← hcard_er]
  refine Finset.card_bij (fun (u : {u : V | u ≠ y}) _ => u.1) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    exact Finset.mem_erase.mpr ⟨u.2, (SimpleGraph.mem_neighborFinset G w u.1).mpr hu⟩
  · intro u1 _ u2 _ h; exact Subtype.ext h
  · intro v hv
    obtain ⟨hvy, hvN⟩ := Finset.mem_erase.mp hv
    exact ⟨⟨v, hvy⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((SimpleGraph.mem_neighborFinset G w v).mp hvN), rfl⟩

/-- Target length function for `bip_xy_path_asym`. -/
def bipTarget (d0 d1 : ℕ) (cx cy : Bool) : ℕ :=
  if cx = cy then (if cx = false then 2 * min d0 (d1 - 1) else 2 * min (d0 - 1) d1)
  else 2 * min d0 d1 - 1

/-- Asymmetric Bipartite `(x, y)`-Path Theorem:
    If `K` has proper 2-coloring `col : V -> Bool`, `|V| >= 3`, `x ≠ y`,
    `addEdge K x y` is 2-connected, `1 <= d0`, `1 <= d1`, and every `w ∉ {x, y}` satisfies
    `(if col w then d1 else d0) <= K.degree w`, then `K` contains a simple `(x, y)`-path
    of length `>= bipTarget d0 d1 (col x) (col y)`. -/
theorem bip_xy_path_asym :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (K : SimpleGraph V) [DecidableRel K.Adj]
      (col : V → Bool), (∀ u v, K.Adj u v → col u ≠ col v) →
      Fintype.card V = n → 3 ≤ n →
      ∀ (x y : V), x ≠ y →
      IsTwoConnected (addEdge K x y) →
      ∀ (d0 d1 : ℕ), 1 ≤ d0 → 1 ≤ d1 →
      (∀ w : V, w ≠ x → w ≠ y → (if col w then d1 else d0) ≤ K.degree w) →
      ∃ L : ℕ, bipTarget d0 d1 (col x) (col y) ≤ L ∧ HasPath K x y L := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ K _ col hcol hcard hn3 x y hxy h2c d0 d1 hd0 hd1 hdeg
    -- Base case: d0 = 1 or d1 = 1
    by_cases hbase : d0 = 1 ∨ d1 = 1
    · have hconn : K.Connected := connected_of_addEdge_isTwoConnected hxy h2c
      obtain ⟨w⟩ := hconn x y
      let p := w.toPath
      have hp_pos : 1 ≤ p.1.length := by
        cases h : p.1 with
        | nil => exact False.elim (hxy rfl)
        | cons _ _ => simp
      have hpar := walk_color_parity col hcol p.1
      refine ⟨p.1.length, ?_, ⟨p.1, p.2, rfl⟩⟩
      unfold bipTarget
      cases hx : col x <;> cases hy : col y <;> simp
      · have hev : p.1.length % 2 = 0 := hpar.mp (hx.trans hy.symm)
        rcases hbase with rfl | rfl <;> omega
      · omega
      · omega
      · have hev : p.1.length % 2 = 0 := hpar.mp (hx.trans hy.symm)
        rcases hbase with rfl | rfl <;> omega
    · push Not at hbase
      have hd0_2 : 2 ≤ d0 := by omega
      have hd1_2 : 2 ≤ d1 := by omega
      -- Case 0: K itself is NOT 2-connected
      by_cases hK2c : IsTwoConnected K
      · -- K IS 2-connected! First note |V| >= 4 (no 2-connected bipartite graph on 3 vertices)
        have hn4 : 4 ≤ n := by
          by_contra hlt
          have hn3' : Fintype.card V = 3 := by omega
          -- Every vertex has degree >= 2 in K, so K = K_3, contradicting 2-colorability!
          have hlt2 : ({x, y} : Finset V).card < (Finset.univ : Finset V).card := by
            rw [Finset.card_univ, Finset.card_pair hxy, hn3']; omega
          obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          have hall_eq : ({x, y, z} : Finset V) = Finset.univ := by
            apply Finset.eq_of_subset_of_card_le (fun _ _ => Finset.mem_univ _)
            rw [Finset.card_univ, hn3', Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hz.2)]
            · simp [hxy, Ne.symm hz.1]
          have hdeg_le : ∀ a : V, K.neighborFinset a ⊆ Finset.univ.erase a := fun a v hv =>
            Finset.mem_erase.mpr ⟨(K.ne_of_adj ((SimpleGraph.mem_neighborFinset K a v).mp hv)).symm, Finset.mem_univ v⟩
          have hcard_er : ∀ a : V, (Finset.univ.erase a).card = 2 := fun a => by
            rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hn3']
          have hfull : ∀ a b : V, a ≠ b → K.Adj a b := by
            intro a b hab
            have heq : K.neighborFinset a = Finset.univ.erase a := by
              apply Finset.eq_of_subset_of_card_le (hdeg_le a)
              rw [hcard_er a, SimpleGraph.card_neighborFinset_eq_degree]
              exact two_le_degree_of_isTwoConnected K hK2c a
            have hb : b ∈ K.neighborFinset a := by rw [heq]; exact Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
            exact (SimpleGraph.mem_neighborFinset K a b).mp hb
          have h1 := hcol x y (hfull x y hxy)
          have h2 := hcol y z (hfull y z (Ne.symm hz.2))
          have h3 := hcol z x (hfull z x hz.1)
          cases hx : col x <;> cases hy : col y <;> cases hz' : col z <;>
            (rw [hx, hy] at h1; rw [hy, hz'] at h2; rw [hz', hx] at h3; contradiction)
        -- Case 1 vs Case 2: is K - y 2-connected?
        by_cases hKy2c : IsTwoConnected (K.induce {u : V | u ≠ y})
        · -- Case 2: K - y IS 2-connected!
          let Ky := K.induce {u : V | u ≠ y}
          have hKy_card : Fintype.card {u : V | u ≠ y} = n - 1 := by
            have h1 : Fintype.card {u : V | u ≠ y} = (Finset.univ.erase y).card := by
              rw [← Fintype.card_coe]; apply Fintype.card_congr
              exact Equiv.subtypeEquivRight (fun u => by simp)
            rw [h1, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hcard]
          -- Pick z ∈ N_K(y) \ {x} (exists since deg_K(y) >= 2)
          have hdy : 2 ≤ (K.neighborFinset y).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            exact two_le_degree_of_isTwoConnected K hK2c y
          have hex_z : ∃ z ∈ K.neighborFinset y, z ≠ x := by
            by_contra hno; push Not at hno
            have hsub : K.neighborFinset y ⊆ {x} := fun z hz => Finset.mem_singleton.mpr (hno z hz)
            have := Finset.card_le_card hsub
            rw [Finset.card_singleton] at this; omega
          obtain ⟨z, hzN, hzx⟩ := hex_z
          have hyz : K.Adj y z := (SimpleGraph.mem_neighborFinset K y z).mp hzN
          have hzy : z ≠ y := (K.ne_of_adj hyz).symm
          have hcol_yz : col y ≠ col z := hcol y z hyz
          let d0' := if col y = false then d0 else d0 - 1
          let d1' := if col y = false then d1 - 1 else d1
          have hd0' : 1 ≤ d0' := by dsimp [d0']; split_ifs <;> omega
          have hd1' : 1 ≤ d1' := by dsimp [d1']; split_ifs <;> omega
          have hKy_2c_add : IsTwoConnected (addEdge Ky ⟨x, hxy⟩ ⟨z, hzy⟩) :=
            isTwoConnected_mono (le_addEdge Ky ⟨x, hxy⟩ ⟨z, hzy⟩) hKy2c
          have hdeg' : ∀ w : {u : V | u ≠ y}, w ≠ ⟨x, hxy⟩ → w ≠ ⟨z, hzy⟩ →
              (if col w.1 then d1' else d0') ≤ Ky.degree w := by
            intro w hwx hwz
            have hwx' : w.1 ≠ x := fun h => hwx (Subtype.ext h)
            have hwy' : w.1 ≠ y := w.2
            have hw_orig := hdeg w.1 hwx' hwy'
            have hdel := degree_delete_eq K y w.1 hwy'
            change Ky.degree w = _ at hdel
            rw [hdel]
            by_cases hadj : K.Adj w.1 y
            · have hcol_wy : col w.1 ≠ col y := hcol w.1 y hadj
              simp only [hadj, ↓reduceIte]
              dsimp [d0', d1']
              cases hyc : col y <;> cases hwc : col w.1
              · exact False.elim (hcol_wy (hwc.trans hyc.symm))
              · rw [hwc] at hw_orig; simp at hw_orig ⊢; omega
              · rw [hwc] at hw_orig; simp at hw_orig ⊢; omega
              · exact False.elim (hcol_wy (hwc.trans hyc.symm))
            · simp only [hadj, ↓reduceIte, Nat.sub_zero]
              dsimp [d0', d1']
              cases hyc : col y <;> cases hwc : col w.1 <;>
                (rw [hwc] at hw_orig; simp at hw_orig ⊢; omega)
          obtain ⟨L', hL'ge, ⟨p', hp'path, hp'len⟩⟩ :=
            ih (n - 1) (by omega) Ky (fun u => col u.1) (fun u v huv => hcol u.1 v.1 huv)
              hKy_card (by omega) ⟨x, hxy⟩ ⟨z, hzy⟩ (fun h => hzx (congrArg Subtype.val h).symm)
              hKy_2c_add d0' d1' hd0' hd1' hdeg'
          -- Lift p' to K and append edge (z, y)!
          let pl := liftWalk p'
          have hpl_path : pl.IsPath := liftWalk_isPath hp'path
          have hy_not_pl : y ∉ pl.support := fun hy => (liftWalk_mem_support p' hy) rfl
          let q : K.Walk x y := pl.append (Walk.cons hyz.symm Walk.nil)
          have hq_path : q.IsPath := by
            apply concat_paths_meeting_at_end pl (Walk.cons hyz.symm Walk.nil) hpl_path
              (by rw [Walk.isPath_def]; simp [hzy])
            intro v hvp hve
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hve
            rcases hve with rfl | rfl
            · rfl
            · exact False.elim (hy_not_pl hvp)
          have hq_len : q.length = L' + 1 := by
            simp [q, pl, Walk.length_append, liftWalk_length, hp'len]
          refine ⟨L' + 1, ?_, ⟨q, hq_path, hq_len⟩⟩
          -- Exact arithmetic check across all 4 color cases of (col x, col y)!
          unfold bipTarget at hL'ge ⊢
          dsimp [d0', d1'] at hL'ge
          have hstep : ∀ (cx cy cz : Bool), cy ≠ cz →
              (if cx = cz then (if cx = false then 2 * min (if cy = false then d0 else d0 - 1) ((if cy = false then d1 - 1 else d1) - 1)
                else 2 * min ((if cy = false then d0 else d0 - 1) - 1) (if cy = false then d1 - 1 else d1))
               else 2 * min (if cy = false then d0 else d0 - 1) (if cy = false then d1 - 1 else d1) - 1) + 1 ≥
              (if cx = cy then (if cx = false then 2 * min d0 (d1 - 1) else 2 * min (d0 - 1) d1)
               else 2 * min d0 d1 - 1) := by
            intro cx cy cz hne
            cases cx <;> cases cy <;> cases cz <;> (try exact False.elim (hne rfl)) <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;> omega
          have := hstep (col x) (col y) (col z) hcol_yz
          omega
        · -- Case 1: K is 2-connected, K - y is NOT 2-connected!
          obtain ⟨c, D, hcy, hDne, hxD, hyD, hcD, hSlt, hDadj, h2cS, hrest_conn⟩ :=
            minimal_endblock_of_delete K x y hxy hK2c (by omega) hKy2c
          let S : Finset V := insert y (insert c D)
          let R : Finset V := Finset.univ \ insert y D
          have hScard_lt : S.card < n := by rw [← hcard]; exact hSlt
          have hScard_ge3 : 3 ≤ S.card := by
            have hy_not : y ∉ insert c D := by simp [hcy.symm, hyD]
            rw [Finset.card_insert_of_notMem hy_not, Finset.card_insert_of_notMem hcD]
            have : 1 ≤ D.card := Finset.card_pos.mpr hDne; omega
          have hdegS : ∀ w : (S : Set V), w ≠ ⟨c, by simp [S]⟩ → w ≠ ⟨y, by simp [S]⟩ →
              (if col w.1 then d1 else d0) ≤ (K.induce (S : Set V)).degree w := by
            intro w hwc hwy
            have hwc' : w.1 ≠ c := fun h => hwc (Subtype.ext h)
            have hwy' : w.1 ≠ y := fun h => hwy (Subtype.ext h)
            have hwD : w.1 ∈ D := by
              have hwS := w.2; simp only [S, Finset.mem_coe, Finset.mem_insert] at hwS
              rcases hwS with h1 | h2 | h3
              · exact False.elim (hwy' h1)
              · exact False.elim (hwc' h2)
              · exact h3
            have hwx' : w.1 ≠ x := fun h => hxD (h ▸ hwD)
            rw [degree_induce_of_closed K S w.1 w.2]
            · exact hdeg w.1 hwx' hwy'
            · intro v hkv
              rcases hDadj w.1 hwD v hkv with hvD | rfl | rfl
              · simp [S, hvD]
              · simp [S]
              · simp [S]
          obtain ⟨L1, hL1ge, ⟨p1, hp1path, hp1len⟩⟩ :=
            ih S.card hScard_lt (K.induce (S : Set V)) (fun u => col u.1) (fun u v huv => hcol u.1 v.1 huv)
              (Fintype.card_coe S) hScard_ge3 ⟨c, by simp [S]⟩ ⟨y, by simp [S]⟩
              (fun h => hcy (congrArg Subtype.val h)) h2cS d0 d1 hd0 hd1 hdegS
          have hxR : x ∈ R := by simp [R, hxy, hxD]
          have hcR : c ∈ R := by simp [R, hcy, hcD]
          obtain ⟨w_xc⟩ := hrest_conn ⟨x, hxR⟩ ⟨c, hcR⟩
          let p2 := w_xc.toPath
          let q_xc : K.Walk x c := liftWalk p2.1
          let q_cy : K.Walk c y := liftWalk p1
          have hglue_path : (q_xc.append q_cy).IsPath := by
            apply concat_paths_meeting_at_end q_xc q_cy
              (liftWalk_isPath p2.2) (liftWalk_isPath hp1path)
            intro v hv2 hv1
            have hR : v ∈ R := liftWalk_mem_support p2.1 hv2
            have hS : v ∈ S := liftWalk_mem_support p1 hv1
            simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or] at hR
            simp only [S, Finset.mem_insert] at hS
            rcases hS with rfl | rfl | hvD
            · exact False.elim (hR.1 rfl)
            · rfl
            · exact False.elim (hR.2 hvD)
          have hlen_tot : (q_xc.append q_cy).length = p2.1.length + L1 := by
            simp [q_xc, q_cy, Walk.length_append, liftWalk_length, hp1len]
          refine ⟨p2.1.length + L1, ?_, ⟨q_xc.append q_cy, hglue_path, hlen_tot⟩⟩
          dsimp only at hL1ge
          by_cases hxc : x = c
          · subst hxc
            unfold bipTarget at hL1ge ⊢; omega
          · have hp2_pos : 1 ≤ p2.1.length := by
              cases h : p2.1 with
              | nil => exact False.elim (hxc rfl)
              | cons _ _ => simp
            have hpar := walk_color_parity (fun u : (R : Set V) => col u.1) (fun u v huv => hcol u.1 v.1 huv) p2.1
            have hp2_ge : (if col x = col c then 2 else 1) ≤ p2.1.length := by
              split_ifs with heq
              · have : p2.1.length % 2 = 0 := hpar.mp heq; omega
              · exact hp2_pos
            have hstep : ∀ (cx cc cy : Bool),
                (if cx = cc then 2 else 1) + bipTarget d0 d1 cc cy ≥ bipTarget d0 d1 cx cy := by
              intro cx cc cy; unfold bipTarget
              cases cx <;> cases cc <;> cases cy <;> simp <;> omega
            have := hstep (col x) (col c) (col y)
            omega
      · -- Case 0: K is NOT 2-connected
        obtain ⟨c, S1, S2, hxS1, hcS1, hyS2, hcS2, hcx, hcy, hcover, hinter, hno_cross, hS1_conn, hS2_conn, h2c1, h2c2⟩ :=
          split_of_not_isTwoConnected K x y hxy h2c hK2c
        have hS1_lt : S1.card < n := by
          rw [← hcard]
          have hy_not : y ∉ S1 := fun hy1 => hcy (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hy1, hyS2⟩)).symm
          calc S1.card < (insert y S1).card := by rw [Finset.card_insert_of_notMem hy_not]; omega
            _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (fun _ _ => Finset.mem_univ _)
        have hS2_lt : S2.card < n := by
          rw [← hcard]
          have hx_not : x ∉ S2 := fun hx2 => hcx (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hxS1, hx2⟩)).symm
          calc S2.card < (insert x S2).card := by rw [Finset.card_insert_of_notMem hx_not]; omega
            _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (fun _ _ => Finset.mem_univ _)
        have hS1_ge2 : 2 ≤ S1.card := by
          have : ({x, c} : Finset V) ⊆ S1 := by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
          calc 2 = ({x, c} : Finset V).card := (Finset.card_pair hcx.symm).symm
            _ ≤ S1.card := Finset.card_le_card this
        have hS2_ge2 : 2 ≤ S2.card := by
          have : ({c, y} : Finset V) ⊆ S2 := by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
          calc 2 = ({c, y} : Finset V).card := (Finset.card_pair hcy).symm
            _ ≤ S2.card := Finset.card_le_card this
        -- Helper to concat a path in K[S1] (x -> c) with a path in K[S2] (c -> y)
        have hglue : ∀ {L1 L2 : ℕ}, HasPath (K.induce (S1 : Set V)) ⟨x, hxS1⟩ ⟨c, hcS1⟩ L1 →
            HasPath (K.induce (S2 : Set V)) ⟨c, hcS2⟩ ⟨y, hyS2⟩ L2 →
            HasPath K x y (L1 + L2) := by
          intro L1 L2 ⟨p1, hp1, hl1⟩ ⟨p2, hp2, hl2⟩
          let q1 : K.Walk x c := liftWalk p1
          let q2 : K.Walk c y := liftWalk p2
          refine ⟨q1.append q2, ?_, by simp [q1, q2, Walk.length_append, liftWalk_length, hl1, hl2]⟩
          apply concat_paths_meeting_at_end q1 q2 (liftWalk_isPath hp1) (liftWalk_isPath hp2)
          intro v hv1 hv2
          have h1 : v ∈ S1 := liftWalk_mem_support p1 hv1
          have h2 : v ∈ S2 := liftWalk_mem_support p2 hv2
          exact Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨h1, h2⟩)
        -- Helper: any connected induced graph gives a simple path of length >= 1 (and >= 2 if same color)
        have hmin_path1 : ∃ L1 : ℕ, (if col x = col c then 2 else 1) ≤ L1 ∧
            HasPath (K.induce (S1 : Set V)) ⟨x, hxS1⟩ ⟨c, hcS1⟩ L1 := by
          obtain ⟨w⟩ := hS1_conn ⟨x, hxS1⟩ ⟨c, hcS1⟩
          let p := w.toPath
          have hpos : 1 ≤ p.1.length := by
            cases h : p.1 with
            | nil => exact False.elim (hcx rfl)
            | cons _ _ => simp
          have hpar := walk_color_parity (fun u : (S1 : Set V) => col u.1) (fun u v huv => hcol u.1 v.1 huv) p.1
          refine ⟨p.1.length, ?_, ⟨p.1, p.2, rfl⟩⟩
          split_ifs with heq
          · have : p.1.length % 2 = 0 := hpar.mp heq; omega
          · exact hpos
        have hmin_path2 : ∃ L2 : ℕ, (if col c = col y then 2 else 1) ≤ L2 ∧
            HasPath (K.induce (S2 : Set V)) ⟨c, hcS2⟩ ⟨y, hyS2⟩ L2 := by
          obtain ⟨w⟩ := hS2_conn ⟨c, hcS2⟩ ⟨y, hyS2⟩
          let p := w.toPath
          have hpos : 1 ≤ p.1.length := by
            cases h : p.1 with
            | nil => exact False.elim (hcy rfl)
            | cons _ _ => simp
          have hpar := walk_color_parity (fun u : (S2 : Set V) => col u.1) (fun u v huv => hcol u.1 v.1 huv) p.1
          refine ⟨p.1.length, ?_, ⟨p.1, p.2, rfl⟩⟩
          split_ifs with heq
          · have : p.1.length % 2 = 0 := hpar.mp heq; omega
          · exact hpos
        by_cases hS1_3 : 3 ≤ S1.card
        · -- Apply IH to S1!
          have hdeg1 : ∀ w : (S1 : Set V), w ≠ ⟨x, hxS1⟩ → w ≠ ⟨c, hcS1⟩ →
              (if col w.1 then d1 else d0) ≤ (K.induce (S1 : Set V)).degree w := by
            intro w hwx hwc
            have hwc' : w.1 ≠ c := fun h => hwc (Subtype.ext h)
            have hwx' : w.1 ≠ x := fun h => hwx (Subtype.ext h)
            have hwy' : w.1 ≠ y := fun h => hwc' (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨w.2, h ▸ hyS2⟩))
            rw [degree_induce_of_closed K S1 w.1 w.2]
            · exact hdeg w.1 hwx' hwy'
            · intro v hkv
              by_contra hv1
              have hv2 : v ∈ S2 := (Finset.mem_union.mp (hcover ▸ Finset.mem_univ v)).resolve_left hv1
              have hvc : v ≠ c := fun h => hv1 (h ▸ hcS1)
              exact hno_cross w.1 w.2 v hv2 hwc' hvc hkv
          obtain ⟨L1, hL1ge, hp1⟩ :=
            ih S1.card hS1_lt (K.induce (S1 : Set V)) (fun u => col u.1) (fun u v huv => hcol u.1 v.1 huv)
              (Fintype.card_coe S1) hS1_3 ⟨x, hxS1⟩ ⟨c, hcS1⟩ (fun h => hcx (congrArg Subtype.val h).symm)
              (h2c1 hS1_3) d0 d1 hd0 hd1 hdeg1
          obtain ⟨L2, hL2ge, hp2⟩ := hmin_path2
          dsimp only at hL1ge
          refine ⟨L1 + L2, ?_, hglue hp1 hp2⟩
          have hstep : ∀ (cx cc cy : Bool),
              bipTarget d0 d1 cx cc + (if cc = cy then 2 else 1) ≥ bipTarget d0 d1 cx cy := by
            intro cx cc cy; unfold bipTarget
            cases cx <;> cases cc <;> cases cy <;> simp <;> omega
          have := hstep (col x) (col c) (col y)
          omega
        · by_cases hS2_3 : 3 ≤ S2.card
          · -- Apply IH to S2!
            have hdeg2 : ∀ w : (S2 : Set V), w ≠ ⟨c, hcS2⟩ → w ≠ ⟨y, hyS2⟩ →
                (if col w.1 then d1 else d0) ≤ (K.induce (S2 : Set V)).degree w := by
              intro w hwc hwy
              have hwc' : w.1 ≠ c := fun h => hwc (Subtype.ext h)
              have hwy' : w.1 ≠ y := fun h => hwy (Subtype.ext h)
              have hwx' : w.1 ≠ x := fun h => hwc' (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨h ▸ hxS1, w.2⟩))
              rw [degree_induce_of_closed K S2 w.1 w.2]
              · exact hdeg w.1 hwx' hwy'
              · intro v hkv
                by_contra hv2
                have hv1 : v ∈ S1 := (Finset.mem_union.mp (hcover ▸ Finset.mem_univ v)).resolve_right hv2
                have hvc : v ≠ c := fun h => hv2 (h ▸ hcS2)
                exact hno_cross v hv1 w.1 w.2 hvc hwc' hkv.symm
            obtain ⟨L2, hL2ge, hp2⟩ :=
              ih S2.card hS2_lt (K.induce (S2 : Set V)) (fun u => col u.1) (fun u v huv => hcol u.1 v.1 huv)
                (Fintype.card_coe S2) hS2_3 ⟨c, hcS2⟩ ⟨y, hyS2⟩ (fun h => hcy (congrArg Subtype.val h))
                (h2c2 hS2_3) d0 d1 hd0 hd1 hdeg2
            obtain ⟨L1, hL1ge, hp1⟩ := hmin_path1
            dsimp only at hL2ge
            refine ⟨L1 + L2, ?_, hglue hp1 hp2⟩
            have hstep : ∀ (cx cc cy : Bool),
                (if cx = cc then 2 else 1) + bipTarget d0 d1 cc cy ≥ bipTarget d0 d1 cx cy := by
              intro cx cc cy; unfold bipTarget
              cases cx <;> cases cc <;> cases cy <;> simp <;> omega
            have := hstep (col x) (col c) (col y)
            omega
          · -- Both |S1| = 2 and |S2| = 2: so |V| = 3 and deg_K(c) <= 2!
            have hS1_eq : S1.card = 2 := by omega
            have hS2_eq : S2.card = 2 := by omega
            have hn3' : n = 3 := by
              have hu := Finset.card_union_add_card_inter S1 S2
              rw [hcover, Finset.card_univ, hcard, hinter, Finset.card_singleton] at hu
              omega
            have hdc_le : K.degree c ≤ 2 := by
              have h1 : K.neighborFinset c ⊆ Finset.univ.erase c := fun v hv =>
                Finset.mem_erase.mpr ⟨(K.ne_of_adj ((SimpleGraph.mem_neighborFinset K c v).mp hv)).symm, Finset.mem_univ v⟩
              calc K.degree c = (K.neighborFinset c).card := (SimpleGraph.card_neighborFinset_eq_degree K c).symm
                _ ≤ (Finset.univ.erase c).card := Finset.card_le_card h1
                _ = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, hcard, hn3']
            have hdc_ge := hdeg c hcx hcy
            obtain ⟨L1, hL1ge, hp1⟩ := hmin_path1
            obtain ⟨L2, hL2ge, hp2⟩ := hmin_path2
            -- Also c has an edge to x (in S1 = {x, c}) and to y (in S2 = {c, y}), so col x ≠ col c and col y ≠ col c!
            have hxc_adj : K.Adj x c := by
              obtain ⟨w⟩ := hS1_conn ⟨x, hxS1⟩ ⟨c, hcS1⟩
              cases w with
              | nil => exact False.elim (hcx rfl)
              | @cons _ u _ hxu w' =>
                have hu_mem : u.1 ∈ ({x, c} : Finset V) := by
                  have hsub : ({x, c} : Finset V) ⊆ S1 := by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
                  have heq : ({x, c} : Finset V) = S1 := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hcx.symm, hS1_eq])
                  rw [heq]; exact u.2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
                rcases hu_mem with rfl | rfl
                · exact False.elim (K.loopless.irrefl _ hxu)
                · exact hxu
            have hcy_adj : K.Adj c y := by
              obtain ⟨w⟩ := hS2_conn ⟨c, hcS2⟩ ⟨y, hyS2⟩
              cases w with
              | nil => exact False.elim (hcy rfl)
              | @cons _ u _ hcu w' =>
                have hu_mem : u.1 ∈ ({c, y} : Finset V) := by
                  have hsub : ({c, y} : Finset V) ⊆ S2 := by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
                  have heq : ({c, y} : Finset V) = S2 := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hcy, hS2_eq])
                  rw [heq]; exact u.2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
                rcases hu_mem with rfl | rfl
                · exact False.elim (K.loopless.irrefl _ hcu)
                · exact hcu
            have hcol1 := hcol x c hxc_adj
            have hcol2 := hcol c y hcy_adj
            refine ⟨L1 + L2, ?_, hglue hp1 hp2⟩
            have hstep : ∀ (cx cc cy : Bool), cx ≠ cc → cc ≠ cy →
                (if cc then d1 else d0) ≤ 2 →
                (if cx = cc then 2 else 1) + (if cc = cy then 2 else 1) ≥ bipTarget d0 d1 cx cy := by
              intro cx cc cy h1 h2 h3; unfold bipTarget
              cases cx <;> cases cc <;> cases cy <;> (try exact False.elim (h1 rfl)) <;> (try exact False.elim (h2 rfl)) <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at h3 ⊢ <;> omega
            have := hstep (col x) (col c) (col y) hcol1 hcol2 (by omega)
            omega


/-
## Section 3: The Parity-Sum Path Theorem (`voss_sum`) and Bad `C`-Path Bounds
-/

/-- A graph is bipartite iff it admits a proper `Bool` 2-coloring. -/
theorem isBipartite_iff_bool_coloring {V : Type*} (G : SimpleGraph V) :
    G.IsBipartite ↔ ∃ col : V → Bool, ∀ u v : V, G.Adj u v → col u ≠ col v := by
  constructor
  · rintro ⟨c⟩
    refine ⟨fun v => decide ((c v).val = 1), ?_⟩
    intro u v huv heq
    have hne : c u ≠ c v := c.valid huv
    have hu : (c u).val < 2 := (c u).isLt
    have hv : (c v).val < 2 := (c v).isLt
    have hval : (c u).val = (c v).val := by
      dsimp only at heq
      cases hu1 : decide ((c u).val = 1)
      · rw [hu1] at heq
        have h1 : (c u).val ≠ 1 := of_decide_eq_false hu1
        have h2 : (c v).val ≠ 1 := of_decide_eq_false heq.symm
        omega
      · rw [hu1] at heq
        have h1 : (c u).val = 1 := of_decide_eq_true hu1
        have h2 : (c v).val = 1 := of_decide_eq_true heq.symm
        omega
    exact hne (Fin.ext hval)
  · rintro ⟨col, hcol⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => if col v then ⟨1, by omega⟩ else ⟨0, by omega⟩) ?_⟩
    intro u v huv heq
    have hne := hcol u v huv
    cases hu : col u <;> cases hv : col v <;> rw [hu, hv] at heq
    · exact hne (hu.trans hv.symm)
    · simp at heq
    · simp at heq
    · exact hne (hu.trans hv.symm)

/-- Gluing two bipartite graphs across a single cut-vertex `c` yields a bipartite graph. -/
theorem isBipartite_of_cut_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : V) (S1 S2 : Finset V)
    (hcS1 : c ∈ S1) (hcS2 : c ∈ S2)
    (hcover : S1 ∪ S2 = Finset.univ) (hinter : S1 ∩ S2 = {c})
    (hno_cross : ∀ u ∈ S1, ∀ v ∈ S2, u ≠ c → v ≠ c → ¬ G.Adj u v)
    (hbip1 : (G.induce (S1 : Set V)).IsBipartite)
    (hbip2 : (G.induce (S2 : Set V)).IsBipartite) :
    G.IsBipartite := by
  classical
  obtain ⟨col1, hcol1⟩ := (isBipartite_iff_bool_coloring _).mp hbip1
  obtain ⟨col2_raw, hcol2_raw⟩ := (isBipartite_iff_bool_coloring _).mp hbip2
  let flip : Bool := col1 ⟨c, hcS1⟩ != col2_raw ⟨c, hcS2⟩
  let col2 : {x : V // x ∈ (S2 : Set V)} → Bool := fun u => xor (col2_raw u) flip
  have hcol2 : ∀ u v : (S2 : Set V), (G.induce (S2 : Set V)).Adj u v → col2 u ≠ col2 v := by
    intro u v huv heq
    have hne := hcol2_raw u v huv
    dsimp [col2] at heq
    cases a : col2_raw u <;> cases b : col2_raw v <;> cases fl : flip <;>
      rw [a, b, fl] at heq <;> first | exact hne (a.trans b.symm) | exact Bool.noConfusion heq
  have hagree : col1 ⟨c, hcS1⟩ = col2 ⟨c, hcS2⟩ := by
    dsimp [col2, flip]
    cases col1 ⟨c, hcS1⟩ <;> cases col2_raw ⟨c, hcS2⟩ <;> rfl
  let col : V → Bool := fun v =>
    if hv1 : v ∈ S1 then col1 ⟨v, hv1⟩
    else col2 ⟨v, (Finset.mem_union.mp (hcover ▸ Finset.mem_univ v)).resolve_left hv1⟩
  have hcol_S2 : ∀ (v : V) (hv2 : v ∈ S2), col v = col2 ⟨v, hv2⟩ := by
    intro v hv2
    dsimp [col]
    split_ifs with hv1
    · have hvc : v = c := Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hv1, hv2⟩)
      subst hvc; exact hagree
    · rfl
  rw [isBipartite_iff_bool_coloring]
  refine ⟨col, ?_⟩
  intro u v huv
  by_cases hu1 : u ∈ S1
  · by_cases hv1 : v ∈ S1
    · simp only [col, hu1, hv1, ↓reduceDIte]
      exact hcol1 ⟨u, hu1⟩ ⟨v, hv1⟩ huv
    · have hv2 : v ∈ S2 := (Finset.mem_union.mp (hcover ▸ Finset.mem_univ v)).resolve_left hv1
      have hvc : v ≠ c := fun h => hv1 (h ▸ hcS1)
      have huc : u = c := by
        by_contra huc
        exact hno_cross u hu1 v hv2 huc hvc huv
      rw [hcol_S2 u (huc ▸ hcS2), hcol_S2 v hv2]
      exact hcol2 ⟨u, huc ▸ hcS2⟩ ⟨v, hv2⟩ huv
  · have hu2 : u ∈ S2 := (Finset.mem_union.mp (hcover ▸ Finset.mem_univ u)).resolve_left hu1
    have huc : u ≠ c := fun h => hu1 (h ▸ hcS1)
    by_cases hv1 : v ∈ S1
    · have hvc : v = c := by
        by_contra hvc
        exact hno_cross v hv1 u hu2 hvc huc huv.symm
      rw [hcol_S2 u hu2, hcol_S2 v (hvc ▸ hcS2)]
      exact hcol2 ⟨u, hu2⟩ ⟨v, hvc ▸ hcS2⟩ huv
    · have hv2 : v ∈ S2 := (Finset.mem_union.mp (hcover ▸ Finset.mem_univ v)).resolve_left hv1
      rw [hcol_S2 u hu2, hcol_S2 v hv2]
      exact hcol2 ⟨u, hu2⟩ ⟨v, hv2⟩ huv

/-- Adjacency characterization of `cycleGraph L` for any `3 <= L`. -/
theorem cycleGraph_adj_iff_ge3 {L : ℕ} [NeZero L] (hL3 : 3 ≤ L) (a b : Fin L) :
    (cycleGraph L).Adj a b ↔ a - b = 1 ∨ b - a = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  exact SimpleGraph.cycleGraph_adj

/-- Build a cycle subgraph `cycleGraph L ⊑ G` from an injective cyclic map `f : Fin L -> V`. -/
theorem cycleGraph_le_of_fin {V : Type*} {G : SimpleGraph V}
    {L : ℕ} [NeZero L] (hL3 : 3 ≤ L) (f : Fin L → V)
    (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hfinj⟩⟩
  intro a b hab
  rw [cycleGraph_adj_iff_ge3 hL3] at hab
  rcases hab with h1 | h2
  · have ha : a = b + 1 := by
      have := sub_add_cancel a b; rw [h1, add_comm] at this; exact this.symm
    rw [ha]; exact (hfadj b).symm
  · have hb : b = a + 1 := by
      have := sub_add_cancel b a; rw [h2, add_comm] at this; exact this.symm
    rw [hb]; exact hfadj a

/-- Close a simple `(x, y)`-path of length `>= 2` with an edge `G.Adj y x` into `cycleGraph (p.length + 1) ⊑ G`. -/
theorem cycle_of_path_and_edge {V : Type*} {G : SimpleGraph V}
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (hlen : 2 ≤ p.length) (hyx : G.Adj y x) :
    cycleGraph (p.length + 1) ⊑ G := by
  let L := p.length + 1
  have hL3 : 3 ≤ L := by omega
  have : NeZero L := ⟨by omega⟩
  let f : Fin L → V := fun i => p.getVert i.val
  have hfinj : Function.Injective f := by
    intro a b hab
    have ha : a.val < p.support.length := by rw [Walk.length_support]; exact a.isLt
    have hb : b.val < p.support.length := by rw [Walk.length_support]; exact b.isLt
    dsimp [f] at hab
    rw [← Walk.support_getElem_eq_getVert p ha, ← Walk.support_getElem_eq_getVert p hb] at hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hp.support_nodup).mp hab)
  have hfadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1)) := by
    intro i
    have h1v : (1 : Fin L).val = 1 := by show 1 % L = 1; exact Nat.mod_eq_of_lt (by omega)
    by_cases hlast : i.val + 1 < L
    · have hval : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1v, Nat.mod_eq_of_lt hlast]
      simp only [f, hval]
      exact p.adj_getVert_succ (by omega)
    · have hiL : i.val = p.length := by have := i.isLt; omega
      have hval : (i + 1).val = 0 := by
        rw [Fin.val_add, h1v, hiL]
        exact Nat.mod_self L
      simp only [f, hval, hiL, Walk.getVert_length, Walk.getVert_zero]
      exact hyx
  exact cycleGraph_le_of_fin hL3 f hfinj hfadj

/-- Lift a `cycleGraph L ⊑ G.induce S` embedding to `cycleGraph L ⊑ G`. -/
theorem cycle_lift_induce {V : Type*} {G : SimpleGraph V} {S : Set V} {L : ℕ}
    (h : cycleGraph L ⊑ G.induce S) : cycleGraph L ⊑ G := by
  obtain ⟨c⟩ := h
  exact ⟨⟨⟨fun i => (c.toEmbedding i).1, fun {_ _} hab => c.toHom.map_rel hab⟩,
    Subtype.val_injective.comp c.toEmbedding.injective⟩⟩

/-- Delete a single edge `{s(x, y)}` from `K`: adding `x y` back gives `K` when `K.Adj x y`. -/
theorem addEdge_deleteEdge_eq {V : Type*} [DecidableEq V]
    (K : SimpleGraph V) (x y : V) (hxy : K.Adj x y) :
    addEdge (K.deleteEdges {s(x, y)}) x y = K := by
  ext u v
  simp only [adj_addEdge, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩)
    · exact h
    · exact hxy
    · exact hxy.symm
  · intro huv
    by_cases h : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · exact Or.inr ⟨h, K.ne_of_adj huv⟩
    · exact Or.inl ⟨huv, h⟩

/-- The Parity-Sum `(x, y)`-Path Theorem (`voss_sum`):
    If `|V| >= 3`, `x ≠ y`, `K + xy` is 2-connected, `d >= 2`, and every `w ∉ {x, y}` has
    `K.degree w >= d`, then EITHER:
    - `K` is bipartite, OR
    - `K` contains an odd cycle of length `>= 2*d - 1`, OR
    - `K` contains both an even-length `(x, y)`-path (`l0`) and an odd-length `(x, y)`-path (`l1`)
      with `l0 + l1 >= 2*d - 1`. -/
theorem voss_sum :
    ∀ (d : ℕ), 2 ≤ d →
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (K : SimpleGraph V) [DecidableRel K.Adj],
      Fintype.card V = n → 3 ≤ n →
      ∀ (x y : V), x ≠ y →
      IsTwoConnected (addEdge K x y) →
      (∀ w : V, w ≠ x → w ≠ y → d ≤ K.degree w) →
      K.IsBipartite ∨
      (∃ L : ℕ, 2 * d - 1 ≤ L ∧ L % 2 = 1 ∧ cycleGraph L ⊑ K) ∨
      (∃ l0 l1 : ℕ, l0 % 2 = 0 ∧ l1 % 2 = 1 ∧ 2 * d - 1 ≤ l0 + l1 ∧
        HasPath K x y l0 ∧ HasPath K x y l1) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih_d =>
    intro hd2 n
    induction n using Nat.strong_induction_on with
    | h n ih_n =>
      intro V _ _ K _ hcard hn3 x y hxy h2c hdeg
      classical
      by_cases hbip : K.IsBipartite
      · exact Or.inl hbip
      by_cases hd_base : d = 2
      · subst hd_base
        obtain ⟨L, hL3, hLodd, hcyc⟩ := exists_odd_cycle_of_not_isBipartite K hbip
        exact Or.inr (Or.inl ⟨L, by omega, hLodd, hcyc⟩)
      have hd3 : 3 ≤ d := by omega
      have horient : ∀ {a b : ℕ}, (a + b) % 2 = 1 → 2 * d - 1 ≤ a + b →
          HasPath K x y a → HasPath K x y b →
          ∃ l0 l1 : ℕ, l0 % 2 = 0 ∧ l1 % 2 = 1 ∧ 2 * d - 1 ≤ l0 + l1 ∧
            HasPath K x y l0 ∧ HasPath K x y l1 := by
        intro a b hpar hsum ha hb
        by_cases ha0 : a % 2 = 0
        · exact ⟨a, b, ha0, by omega, hsum, ha, hb⟩
        · exact ⟨b, a, by omega, by omega, by omega, hb, ha⟩
      by_cases hK2c : IsTwoConnected K
      · have hn4 : 4 ≤ n := by
          by_contra hlt
          have hlt2 : ({x, y} : Finset V).card < (Finset.univ : Finset V).card := by
            rw [Finset.card_univ, Finset.card_pair hxy, hcard]; omega
          obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          have hdw := hdeg w hw.1 hw.2
          have hle : K.degree w ≤ n - 1 := by
            have hsub : K.neighborFinset w ⊆ Finset.univ.erase w := fun v hv =>
              Finset.mem_erase.mpr ⟨(K.ne_of_adj ((SimpleGraph.mem_neighborFinset K w v).mp hv)).symm, Finset.mem_univ v⟩
            calc K.degree w = (K.neighborFinset w).card := (SimpleGraph.card_neighborFinset_eq_degree K w).symm
              _ ≤ (Finset.univ.erase w).card := Finset.card_le_card hsub
              _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hcard]
          omega
        by_cases hKy2c : IsTwoConnected (K.induce {u : V | u ≠ y})
        · -- Case 2: K - y IS 2-connected!
          let Ky := K.induce {u : V | u ≠ y}
          have hKy_card : Fintype.card {u : V | u ≠ y} = n - 1 := by
            have h1 : Fintype.card {u : V | u ≠ y} = (Finset.univ.erase y).card := by
              rw [← Fintype.card_coe]; apply Fintype.card_congr
              exact Equiv.subtypeEquivRight (fun u => by simp)
            rw [h1, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hcard]
          have hdy : 2 ≤ (K.neighborFinset y).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            exact two_le_degree_of_isTwoConnected K hK2c y
          have hex_z : ∃ z ∈ K.neighborFinset y, z ≠ x := by
            by_contra hno; push Not at hno
            have hsub : K.neighborFinset y ⊆ {x} := fun z hz => Finset.mem_singleton.mpr (hno z hz)
            have := Finset.card_le_card hsub
            rw [Finset.card_singleton] at this; omega
          obtain ⟨z, hzN, hzx⟩ := hex_z
          have hyz : K.Adj y z := (SimpleGraph.mem_neighborFinset K y z).mp hzN
          have hzy : z ≠ y := (K.ne_of_adj hyz).symm
          have hKy_2c_add : IsTwoConnected (addEdge Ky ⟨x, hxy⟩ ⟨z, hzy⟩) :=
            isTwoConnected_mono (le_addEdge Ky ⟨x, hxy⟩ ⟨z, hzy⟩) hKy2c
          have hdeg_Ky : ∀ w : {u : V | u ≠ y}, w ≠ ⟨x, hxy⟩ → w ≠ ⟨z, hzy⟩ →
              d - 1 ≤ Ky.degree w := by
            intro w hwx _
            have hwx' : w.1 ≠ x := fun h => hwx (Subtype.ext h)
            have hwy' : w.1 ≠ y := w.2
            have hw_orig := hdeg w.1 hwx' hwy'
            have hdel := degree_delete_eq K y w.1 hwy'
            change Ky.degree w = _ at hdel
            rw [hdel]
            split_ifs <;> omega
          have happend : ∀ (u : {v : V | v ≠ y}) (huy : K.Adj y u.1) {L : ℕ},
              HasPath Ky ⟨x, hxy⟩ u L → HasPath K x y (L + 1) := by
            intro u huy L ⟨p, hp, hlen⟩
            let pl : K.Walk x u.1 := liftWalk p
            have hy_not_pl : y ∉ pl.support := fun hy => (liftWalk_mem_support p hy) rfl
            let q : K.Walk x y := pl.append (Walk.cons huy.symm Walk.nil)
            refine ⟨q, ?_, by simp [q, pl, Walk.length_append, liftWalk_length, hlen]⟩
            apply concat_paths_meeting_at_end pl (Walk.cons huy.symm Walk.nil) (liftWalk_isPath hp)
              (by rw [Walk.isPath_def]; simp; exact u.2)
            intro v hvp hve
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hve
            rcases hve with rfl | rfl
            · rfl
            · exact False.elim (hy_not_pl hvp)
          have hres := ih_d (d - 1) (by omega) (by omega) (n - 1) Ky hKy_card (by omega)
            ⟨x, hxy⟩ ⟨z, hzy⟩ (fun h => hzx (congrArg Subtype.val h).symm) hKy_2c_add hdeg_Ky
          rcases hres with hKy_bip | ⟨LO, hLOge, hLOodd, hLOcyc⟩ | ⟨l0, l1, hl0, hl1, hsum, hp0, hp1⟩
          · -- Subcase 2c: `K - y` is bipartite!
            obtain ⟨col', hcol'⟩ := (isBipartite_iff_bool_coloring Ky).mp hKy_bip
            by_cases hboth : ∃ z0 z1 : {u : V | u ≠ y}, z0.1 ≠ x ∧ z1.1 ≠ x ∧
                K.Adj y z0.1 ∧ K.Adj y z1.1 ∧ col' z0 ≠ col' z1
            · obtain ⟨z0, z1, hz0x, hz1x, hyz0, hyz1, hcol01⟩ := hboth
              have hdeg0 : ∀ w : {u : V | u ≠ y}, w ≠ ⟨x, hxy⟩ → w ≠ z0 →
                  (if col' w then d - 1 else d - 1) ≤ Ky.degree w := by
                intro w hwx _
                simp only [ite_self]
                have hdel := degree_delete_eq K y w.1 w.2
                change Ky.degree w = _ at hdel; rw [hdel]
                have := hdeg w.1 (fun h => hwx (Subtype.ext h)) w.2
                split_ifs <;> omega
              have hdeg1 : ∀ w : {u : V | u ≠ y}, w ≠ ⟨x, hxy⟩ → w ≠ z1 →
                  (if col' w then d - 1 else d - 1) ≤ Ky.degree w := by
                intro w hwx _
                simp only [ite_self]
                have hdel := degree_delete_eq K y w.1 w.2
                change Ky.degree w = _ at hdel; rw [hdel]
                have := hdeg w.1 (fun h => hwx (Subtype.ext h)) w.2
                split_ifs <;> omega
              obtain ⟨L0, hL0ge, hp0⟩ := bip_xy_path_asym (n - 1) Ky col' hcol' hKy_card (by omega)
                ⟨x, hxy⟩ z0 (fun h => hz0x (congrArg Subtype.val h).symm)
                (isTwoConnected_mono (le_addEdge Ky ⟨x, hxy⟩ z0) hKy2c)
                (d - 1) (d - 1) (by omega) (by omega) hdeg0
              obtain ⟨L1, hL1ge, hp1⟩ := bip_xy_path_asym (n - 1) Ky col' hcol' hKy_card (by omega)
                ⟨x, hxy⟩ z1 (fun h => hz1x (congrArg Subtype.val h).symm)
                (isTwoConnected_mono (le_addEdge Ky ⟨x, hxy⟩ z1) hKy2c)
                (d - 1) (d - 1) (by omega) (by omega) hdeg1
              obtain ⟨p0, hp0p, hl0⟩ := hp0
              obtain ⟨p1, hp1p, hl1⟩ := hp1
              have hpar0 := walk_color_parity col' hcol' p0
              have hpar1 := walk_color_parity col' hcol' p1
              rw [hl0] at hpar0; rw [hl1] at hpar1
              have hdiff_par : ((L0 + 1) + (L1 + 1)) % 2 = 1 := by
                cases hx' : col' ⟨x, hxy⟩ <;> cases h0 : col' z0 <;> cases h1 : col' z1
                · exact False.elim (hcol01 (h0.trans h1.symm))
                · have e0 : L0 % 2 = 0 := hpar0.mp (hx'.trans h0.symm)
                  have o1 : L1 % 2 = 1 := by by_contra he; exact Bool.noConfusion (hx'.symm.trans ((hpar1.mpr (by omega)).trans h1))
                  omega
                · have o0 : L0 % 2 = 1 := by by_contra he; exact Bool.noConfusion (hx'.symm.trans ((hpar0.mpr (by omega)).trans h0))
                  have e1 : L1 % 2 = 0 := hpar1.mp (hx'.trans h1.symm)
                  omega
                · exact False.elim (hcol01 (h0.trans h1.symm))
                · exact False.elim (hcol01 (h0.trans h1.symm))
                · have o0 : L0 % 2 = 1 := by by_contra he; exact Bool.noConfusion (hx'.symm.trans ((hpar0.mpr (by omega)).trans h0))
                  have e1 : L1 % 2 = 0 := hpar1.mp (hx'.trans h1.symm)
                  omega
                · have e0 : L0 % 2 = 0 := hpar0.mp (hx'.trans h0.symm)
                  have o1 : L1 % 2 = 1 := by by_contra he; exact Bool.noConfusion (hx'.symm.trans ((hpar1.mpr (by omega)).trans h1))
                  omega
                · exact False.elim (hcol01 (h0.trans h1.symm))
              have hsum_ge : 2 * d - 1 ≤ (L0 + 1) + (L1 + 1) := by
                unfold bipTarget at hL0ge hL1ge
                cases hx' : col' ⟨x, hxy⟩ <;> cases h0 : col' z0 <;> cases h1 : col' z1 <;>
                  (try exact False.elim (hcol01 (h0.trans h1.symm))) <;>
                  (rw [hx', h0] at hL0ge; rw [hx', h1] at hL1ge; simp at hL0ge hL1ge; omega)
              exact Or.inr (Or.inr (horient hdiff_par hsum_ge (happend z0 hyz0 ⟨p0, hp0p, hl0⟩) (happend z1 hyz1 ⟨p1, hp1p, hl1⟩)))
            · push Not at hboth
              let c0 : Bool := col' ⟨z, hzy⟩
              have hall_c0 : ∀ u : {v : V | v ≠ y}, u.1 ≠ x → K.Adj y u.1 → col' u = c0 := by
                intro u hux hyu
                exact hboth u ⟨z, hzy⟩ hux hzx hyu hyz
              let col : V → Bool := fun v => if hv : v = y then !c0 else col' ⟨v, hv⟩
              have hxy_bad : K.Adj x y ∧ col x = col y := by
                by_contra hok
                apply hbip
                rw [isBipartite_iff_bool_coloring]
                refine ⟨col, ?_⟩
                intro u v huv
                by_cases huy : u = y
                · subst huy
                  have hvy : v ≠ u := (K.ne_of_adj huv).symm
                  by_cases hvx : v = x
                  · subst hvx
                    intro heq; exact hok ⟨huv.symm, heq.symm⟩
                  · simp only [col, ↓reduceDIte, hvy]
                    rw [hall_c0 ⟨v, hvy⟩ hvx huv]
                    cases c0 <;> decide
                · by_cases hvy : v = y
                  · subst hvy
                    by_cases hux : u = x
                    · subst hux
                      intro heq; exact hok ⟨huv, heq⟩
                    · simp only [col, huy, ↓reduceDIte]
                      rw [hall_c0 ⟨u, huy⟩ hux huv.symm]
                      cases c0 <;> decide
                  · simp only [col, huy, hvy, ↓reduceDIte]
                    exact hcol' ⟨u, huy⟩ ⟨v, hvy⟩ huv
              let K' := K.deleteEdges {s(x, y)}
              have hcol_K' : ∀ u v : V, K'.Adj u v → col u ≠ col v := by
                intro u v huv
                rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at huv
                obtain ⟨hKuv, hne_xy⟩ := huv
                by_cases huy : u = y
                · subst huy
                  have hvy : v ≠ u := (K.ne_of_adj hKuv).symm
                  have hvx : v ≠ x := fun h => hne_xy (Or.inr ⟨rfl, h⟩)
                  simp only [col, ↓reduceDIte, hvy]
                  rw [hall_c0 ⟨v, hvy⟩ hvx hKuv]
                  cases c0 <;> decide
                · by_cases hvy : v = y
                  · subst hvy
                    have hux : u ≠ x := fun h => hne_xy (Or.inl ⟨h, rfl⟩)
                    simp only [col, huy, ↓reduceDIte]
                    rw [hall_c0 ⟨u, huy⟩ hux hKuv.symm]
                    cases c0 <;> decide
                  · simp only [col, huy, hvy, ↓reduceDIte]
                    exact hcol' ⟨u, huy⟩ ⟨v, hvy⟩ hKuv
              have hadd_K' : IsTwoConnected (addEdge K' x y) := by
                rwa [addEdge_deleteEdge_eq K x y hxy_bad.1]
              have hdeg_K' : ∀ w : V, w ≠ x → w ≠ y → (if col w then d else d) ≤ K'.degree w := by
                intro w hwx hwy
                simp only [ite_self]
                have heq_N : K'.neighborFinset w = K.neighborFinset w := by
                  ext v
                  simp only [SimpleGraph.mem_neighborFinset, K', SimpleGraph.deleteEdges_adj,
                    Set.mem_singleton_iff, Sym2.eq_iff, and_iff_left_iff_imp]
                  rintro _ (⟨h1, _⟩ | ⟨h2, _⟩)
                  · exact hwx h1
                  · exact hwy h2
                rw [← SimpleGraph.card_neighborFinset_eq_degree, heq_N, SimpleGraph.card_neighborFinset_eq_degree]
                exact hdeg w hwx hwy
              obtain ⟨Lp, hLpge, ⟨p, hppath, hplen⟩⟩ :=
                bip_xy_path_asym n K' col hcol_K' hcard hn3 x y hxy hadd_K' d d (by omega) (by omega) hdeg_K'
              have hLp_ge : 2 * d - 2 ≤ Lp := by
                unfold bipTarget at hLpge
                rw [hxy_bad.2] at hLpge
                cases col y <;> simp at hLpge <;> omega
              have hLp_even : Lp % 2 = 0 := by
                rw [← hplen]
                exact (walk_color_parity col hcol_K' p).mp hxy_bad.2
              let pK : K.Walk x y := p.mapLe (SimpleGraph.deleteEdges_le _)
              have hpK_path : pK.IsPath := by
                rw [Walk.isPath_def]; dsimp [pK]; rw [Walk.support_map]
                exact hppath.support_nodup.map (fun _ _ h => h)
              have hpK_len : pK.length = Lp := by rw [Walk.length_mapLe, hplen]
              have hcyc := cycle_of_path_and_edge pK hpK_path (by omega) hxy_bad.1.symm
              rw [hpK_len] at hcyc
              exact Or.inr (Or.inl ⟨Lp + 1, by omega, by omega, hcyc⟩)
          · -- Subcase 2b: Odd cycle of length `LO >= 2*d - 3` in `K - y`!
            by_cases hbig : 2 * d - 1 ≤ LO
            · exact Or.inr (Or.inl ⟨LO, hbig, hLOodd, cycle_lift_induce hLOcyc⟩)
            · obtain ⟨c⟩ := hLOcyc
              let f : Fin LO → V := fun i => (c.toEmbedding i).1
              have hfinj : Function.Injective f := Subtype.val_injective.comp c.toEmbedding.injective
              have hLO3 : 3 ≤ LO := by omega
              have : NeZero LO := ⟨by omega⟩
              have hfadj : ∀ i : Fin LO, K.Adj (f i) (f (i + 1)) := by
                intro i
                have hadj_c : (cycleGraph LO).Adj i (i + 1) := by
                  rw [cycleGraph_adj_iff_ge3 hLO3]
                  right; rw [add_comm, add_sub_cancel_right]
                exact c.toHom.map_rel hadj_c
              have hy_not : y ∉ Finset.univ.image f := by
                intro hy
                obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
                exact (c.toEmbedding i).2 hi
              obtain ⟨l0, l1, hl0, hl1, hsum, hp0, hp1⟩ :=
                exists_both_parity_paths_of_odd_cycle K hK2c hLO3 hLOodd f hfinj hfadj x y hxy
              simp only [hy_not, ↓reduceIte] at hsum
              exact Or.inr (Or.inr ⟨l0, l1, hl0, hl1, by omega, hp0, hp1⟩)
          · -- Subcase 2a: Sum `l0 + l1 >= 2*d - 3` in `K - y`!
            have hpar : ((l0 + 1) + (l1 + 1)) % 2 = 1 := by omega
            have hsum' : 2 * d - 1 ≤ (l0 + 1) + (l1 + 1) := by omega
            exact Or.inr (Or.inr (horient hpar hsum' (happend ⟨z, hzy⟩ hyz hp0) (happend ⟨z, hzy⟩ hyz hp1)))
        · -- Case 1: `K` is 2-connected, `K - y` is NOT 2-connected!
          obtain ⟨c, D, hcy, hDne, hxD, hyD, hcD, hSlt, hDadj, h2cS, hrest_conn⟩ :=
            minimal_endblock_of_delete K x y hxy hK2c (hcard ▸ hn4) hKy2c
          let S : Finset V := insert y (insert c D)
          let R : Finset V := Finset.univ \ insert y D
          have hScard_lt : S.card < n := by rw [← hcard]; exact hSlt
          have hScard_ge3 : 3 ≤ S.card := by
            have hy_not : y ∉ insert c D := by simp [hcy.symm, hyD]
            rw [Finset.card_insert_of_notMem hy_not, Finset.card_insert_of_notMem hcD]
            have : 1 ≤ D.card := Finset.card_pos.mpr hDne; omega
          have hdegS : ∀ w : (S : Set V), w ≠ ⟨c, by simp [S]⟩ → w ≠ ⟨y, by simp [S]⟩ →
              d ≤ (K.induce (S : Set V)).degree w := by
            intro w hwc hwy
            have hwc' : w.1 ≠ c := fun h => hwc (Subtype.ext h)
            have hwy' : w.1 ≠ y := fun h => hwy (Subtype.ext h)
            have hwD : w.1 ∈ D := by
              have hwS := w.2; simp only [S, Finset.mem_coe, Finset.mem_insert] at hwS
              rcases hwS with h1 | h2 | h3
              · exact False.elim (hwy' h1)
              · exact False.elim (hwc' h2)
              · exact h3
            have hwx' : w.1 ≠ x := fun h => hxD (h ▸ hwD)
            rw [degree_induce_of_closed K S w.1 w.2]
            · exact hdeg w.1 hwx' hwy'
            · intro v hkv
              rcases hDadj w.1 hwD v hkv with hvD | rfl | rfl
              · simp [S, hvD]
              · simp [S]
              · simp [S]
          have hxR : x ∈ R := by simp [R, hxy, hxD]
          have hcR : c ∈ R := by simp [R, hcy, hcD]
          obtain ⟨w_xc⟩ := hrest_conn ⟨x, hxR⟩ ⟨c, hcR⟩
          let p_xc := w_xc.toPath
          have hglueS : ∀ {L1 : ℕ}, HasPath (K.induce (S : Set V)) ⟨c, by simp [S]⟩ ⟨y, by simp [S]⟩ L1 →
              HasPath K x y (p_xc.1.length + L1) := by
            intro L1 ⟨p1, hp1, hl1⟩
            let q1 : K.Walk x c := liftWalk p_xc.1
            let q2 : K.Walk c y := liftWalk p1
            refine ⟨q1.append q2, ?_, by simp [q1, q2, Walk.length_append, liftWalk_length, hl1]⟩
            apply concat_paths_meeting_at_end q1 q2 (liftWalk_isPath p_xc.2) (liftWalk_isPath hp1)
            intro v hv1 hv2
            have hR : v ∈ R := liftWalk_mem_support p_xc.1 hv1
            have hS : v ∈ S := liftWalk_mem_support p1 hv2
            simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or] at hR
            simp only [S, Finset.mem_insert] at hS
            rcases hS with rfl | rfl | hvD
            · exact False.elim (hR.1 rfl)
            · rfl
            · exact False.elim (hR.2 hvD)
          have hres := ih_n S.card hScard_lt (K.induce (S : Set V)) (Fintype.card_coe S) hScard_ge3
            ⟨c, by simp [S]⟩ ⟨y, by simp [S]⟩ (fun h => hcy (congrArg Subtype.val h)) h2cS hdegS
          rcases hres with hSbip | ⟨LO, hLOge, hLOodd, hLOcyc⟩ | ⟨l0, l1, hl0, hl1, hsum, hp0, hp1⟩
          · obtain ⟨colS, hcolS⟩ := (isBipartite_iff_bool_coloring _).mp hSbip
            obtain ⟨L1, hL1ge, hp1⟩ := bip_xy_path_asym S.card (K.induce (S : Set V)) colS hcolS
              (Fintype.card_coe S) hScard_ge3 ⟨c, by simp [S]⟩ ⟨y, by simp [S]⟩
              (fun h => hcy (congrArg Subtype.val h)) h2cS d d (by omega) (by omega)
              (fun w hwc hwy => by simp only [ite_self]; exact hdegS w hwc hwy)
            have hL1_ge : 2 * d - 2 ≤ L1 := by
              unfold bipTarget at hL1ge
              cases hcS : colS ⟨c, by simp [S]⟩ <;> cases hyS : colS ⟨y, by simp [S]⟩ <;>
                (rw [hcS, hyS] at hL1ge; simp at hL1ge; omega)
            have hPstar : HasPath K x y (p_xc.1.length + L1) := hglueS hp1
            obtain ⟨le, lo, hle, hlo, hle_pos, hlo_pos, hpe, hpo⟩ := exists_both_parity_paths K hK2c hbip x y hxy
            by_cases hpar : (p_xc.1.length + L1) % 2 = 0
            · exact Or.inr (Or.inr ⟨p_xc.1.length + L1, lo, hpar, hlo, by omega, hPstar, hpo⟩)
            · exact Or.inr (Or.inr ⟨le, p_xc.1.length + L1, hle, by omega, by omega, hpe, hPstar⟩)
          · exact Or.inr (Or.inl ⟨LO, hLOge, hLOodd, cycle_lift_induce hLOcyc⟩)
          · exact Or.inr (Or.inr (horient (by omega) (by omega) (hglueS hp0) (hglueS hp1)))
      · -- Case 0: `K` is NOT 2-connected!
        obtain ⟨c, S1, S2, hxS1, hcS1, hyS2, hcS2, hcx, hcy, hcover, hinter, hno_cross, hS1_conn, hS2_conn, h2c1, h2c2⟩ :=
          split_of_not_isTwoConnected K x y hxy h2c hK2c
        have hS1_lt : S1.card < n := by
          rw [← hcard]
          have hy_not : y ∉ S1 := fun hy1 => hcy (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hy1, hyS2⟩)).symm
          calc S1.card < (insert y S1).card := by rw [Finset.card_insert_of_notMem hy_not]; omega
            _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (fun _ _ => Finset.mem_univ _)
        have hS2_lt : S2.card < n := by
          rw [← hcard]
          have hx_not : x ∉ S2 := fun hx2 => hcx (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hxS1, hx2⟩)).symm
          calc S2.card < (insert x S2).card := by rw [Finset.card_insert_of_notMem hx_not]; omega
            _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (fun _ _ => Finset.mem_univ _)
        have hglue : ∀ {L1 L2 : ℕ}, HasPath (K.induce (S1 : Set V)) ⟨x, hxS1⟩ ⟨c, hcS1⟩ L1 →
            HasPath (K.induce (S2 : Set V)) ⟨c, hcS2⟩ ⟨y, hyS2⟩ L2 →
            HasPath K x y (L1 + L2) := by
          intro L1 L2 ⟨p1, hp1, hl1⟩ ⟨p2, hp2, hl2⟩
          let q1 : K.Walk x c := liftWalk p1
          let q2 : K.Walk c y := liftWalk p2
          refine ⟨q1.append q2, ?_, by simp [q1, q2, Walk.length_append, liftWalk_length, hl1, hl2]⟩
          apply concat_paths_meeting_at_end q1 q2 (liftWalk_isPath hp1) (liftWalk_isPath hp2)
          intro v hv1 hv2
          have h1 : v ∈ S1 := liftWalk_mem_support p1 hv1
          have h2 : v ∈ S2 := liftWalk_mem_support p2 hv2
          exact Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨h1, h2⟩)
        obtain ⟨w1⟩ := hS1_conn ⟨x, hxS1⟩ ⟨c, hcS1⟩
        let p1_base := w1.toPath
        obtain ⟨w2⟩ := hS2_conn ⟨c, hcS2⟩ ⟨y, hyS2⟩
        let p2_base := w2.toPath
        have hS1_case : (K.induce (S1 : Set V)).IsBipartite ∨
            (∃ L : ℕ, 2 * d - 1 ≤ L ∧ L % 2 = 1 ∧ cycleGraph L ⊑ K) ∨
            (∃ l0 l1 : ℕ, l0 % 2 = 0 ∧ l1 % 2 = 1 ∧ 2 * d - 1 ≤ l0 + l1 ∧
              HasPath K x y l0 ∧ HasPath K x y l1) := by
          by_cases hS1_3 : 3 ≤ S1.card
          · have hdeg1 : ∀ w : (S1 : Set V), w ≠ ⟨x, hxS1⟩ → w ≠ ⟨c, hcS1⟩ →
                d ≤ (K.induce (S1 : Set V)).degree w := by
              intro w hwx hwc
              have hwc' : w.1 ≠ c := fun h => hwc (Subtype.ext h)
              have hwx' : w.1 ≠ x := fun h => hwx (Subtype.ext h)
              have hwy' : w.1 ≠ y := fun h => hwc' (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨w.2, h ▸ hyS2⟩))
              rw [degree_induce_of_closed K S1 w.1 w.2]
              · exact hdeg w.1 hwx' hwy'
              · intro v hkv
                by_contra hv1
                have hv2 : v ∈ S2 := (Finset.mem_union.mp (hcover ▸ Finset.mem_univ v)).resolve_left hv1
                have hvc : v ≠ c := fun h => hv1 (h ▸ hcS1)
                exact hno_cross w.1 w.2 v hv2 hwc' hvc hkv
            rcases ih_n S1.card hS1_lt (K.induce (S1 : Set V)) (Fintype.card_coe S1) hS1_3
                ⟨x, hxS1⟩ ⟨c, hcS1⟩ (fun h => hcx (congrArg Subtype.val h).symm) (h2c1 hS1_3) hdeg1 with
              hbip1 | ⟨LO, hLOge, hLOodd, hLOcyc⟩ | ⟨l0, l1, hl0, hl1, hsum, hp0, hp1⟩
            · exact Or.inl hbip1
            · exact Or.inr (Or.inl ⟨LO, hLOge, hLOodd, cycle_lift_induce hLOcyc⟩)
            · exact Or.inr (Or.inr (horient (by omega) (by omega)
                (hglue hp0 ⟨p2_base.1, p2_base.2, rfl⟩) (hglue hp1 ⟨p2_base.1, p2_base.2, rfl⟩)))
          · left
            rw [isBipartite_iff_bool_coloring]
            refine ⟨fun u => decide (u.1 = x), ?_⟩
            intro u v huv
            have hS1_eq : ({x, c} : Finset V) = S1 := by
              apply Finset.eq_of_subset_of_card_le
              · intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
              · rw [Finset.card_pair hcx.symm]; omega
            have hu : u.1 = x ∨ u.1 = c := by
              have hmem : u.1 ∈ ({x, c} : Finset V) := hS1_eq.symm ▸ (Finset.mem_coe.mp u.2)
              simpa using hmem
            have hv : v.1 = x ∨ v.1 = c := by
              have hmem : v.1 ∈ ({x, c} : Finset V) := hS1_eq.symm ▸ (Finset.mem_coe.mp v.2)
              simpa using hmem
            have hne : u.1 ≠ v.1 := K.ne_of_adj huv
            rcases hu with hu | hu <;> rcases hv with hv | hv
            · exact False.elim (hne (hu.trans hv.symm))
            · simp [hu, hv, hcx]
            · simp [hu, hv, hcx]
            · exact False.elim (hne (hu.trans hv.symm))
        rcases hS1_case with hbip1 | hcyc | hsum
        · have hS2_case : (K.induce (S2 : Set V)).IsBipartite ∨
              (∃ L : ℕ, 2 * d - 1 ≤ L ∧ L % 2 = 1 ∧ cycleGraph L ⊑ K) ∨
              (∃ l0 l1 : ℕ, l0 % 2 = 0 ∧ l1 % 2 = 1 ∧ 2 * d - 1 ≤ l0 + l1 ∧
                HasPath K x y l0 ∧ HasPath K x y l1) := by
            by_cases hS2_3 : 3 ≤ S2.card
            · have hdeg2 : ∀ w : (S2 : Set V), w ≠ ⟨c, hcS2⟩ → w ≠ ⟨y, hyS2⟩ →
                  d ≤ (K.induce (S2 : Set V)).degree w := by
                intro w hwc hwy
                have hwc' : w.1 ≠ c := fun h => hwc (Subtype.ext h)
                have hwy' : w.1 ≠ y := fun h => hwy (Subtype.ext h)
                have hwx' : w.1 ≠ x := fun h => hwc' (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨h ▸ hxS1, w.2⟩))
                rw [degree_induce_of_closed K S2 w.1 w.2]
                · exact hdeg w.1 hwx' hwy'
                · intro v hkv
                  by_contra hv2
                  have hv1 : v ∈ S1 := (Finset.mem_union.mp (hcover ▸ Finset.mem_univ v)).resolve_right hv2
                  have hvc : v ≠ c := fun h => hv2 (h ▸ hcS2)
                  exact hno_cross v hv1 w.1 w.2 hvc hwc' hkv.symm
              rcases ih_n S2.card hS2_lt (K.induce (S2 : Set V)) (Fintype.card_coe S2) hS2_3
                  ⟨c, hcS2⟩ ⟨y, hyS2⟩ (fun h => hcy (congrArg Subtype.val h)) (h2c2 hS2_3) hdeg2 with
                hbip2 | ⟨LO, hLOge, hLOodd, hLOcyc⟩ | ⟨l0, l1, hl0, hl1, hsum, hp0, hp1⟩
              · exact Or.inl hbip2
              · exact Or.inr (Or.inl ⟨LO, hLOge, hLOodd, cycle_lift_induce hLOcyc⟩)
              · exact Or.inr (Or.inr (horient (by omega) (by omega)
                  (hglue ⟨p1_base.1, p1_base.2, rfl⟩ hp0) (hglue ⟨p1_base.1, p1_base.2, rfl⟩ hp1)))
            · left
              rw [isBipartite_iff_bool_coloring]
              refine ⟨fun u => decide (u.1 = c), ?_⟩
              intro u v huv
              have hS2_eq : ({c, y} : Finset V) = S2 := by
                apply Finset.eq_of_subset_of_card_le
                · intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
                · rw [Finset.card_pair hcy]; omega
              have hu : u.1 = c ∨ u.1 = y := by
                have hmem : u.1 ∈ ({c, y} : Finset V) := hS2_eq.symm ▸ (Finset.mem_coe.mp u.2)
                simpa using hmem
              have hv : v.1 = c ∨ v.1 = y := by
                have hmem : v.1 ∈ ({c, y} : Finset V) := hS2_eq.symm ▸ (Finset.mem_coe.mp v.2)
                simpa using hmem
              have hne : u.1 ≠ v.1 := K.ne_of_adj huv
              rcases hu with hu | hu <;> rcases hv with hv | hv
              · exact False.elim (hne (hu.trans hv.symm))
              · simp [hu, hv, hcy.symm]
              · simp [hu, hv, hcy.symm]
              · exact False.elim (hne (hu.trans hv.symm))
          rcases hS2_case with hbip2 | hcyc | hsum
          · exact False.elim (hbip (isBipartite_of_cut_split K c S1 S2 hcS1 hcS2 hcover hinter hno_cross hbip1 hbip2))
          · exact Or.inr (Or.inl hcyc)
          · exact Or.inr (Or.inr hsum)
        · exact Or.inr (Or.inl hcyc)
        · exact Or.inr (Or.inr hsum)

/-- Cyclic distance on `Fin L` (`min ((b - a) % L) (L - (b - a) % L)`). -/
def cycDist (L : ℕ) (a b : Fin L) : ℕ :=
  let t := (b.val + L - a.val) % L
  min t (L - t)

/-- Cyclic distance is symmetric. -/
theorem cycDist_symm {L : ℕ} (a b : Fin L) : cycDist L a b = cycDist L b a := by
  unfold cycDist; dsimp only
  have ha := a.isLt; have hb := b.isLt
  by_cases hab : a.val = b.val
  · rw [hab]
  · have h1 : (b.val + L - a.val) % L + (a.val + L - b.val) % L = L := by
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · have e1 : (b.val + L - a.val) % L = b.val - a.val := by
          have : b.val + L - a.val = (b.val - a.val) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have e2 : (a.val + L - b.val) % L = a.val + L - b.val := Nat.mod_eq_of_lt (by omega)
        omega
      · have e1 : (b.val + L - a.val) % L = b.val + L - a.val := Nat.mod_eq_of_lt (by omega)
        have e2 : (a.val + L - b.val) % L = a.val - b.val := by
          have : a.val + L - b.val = (a.val - b.val) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    omega

/-- Given a cycle `f : Fin L -> V` (`3 <= L`), distinct `a, b : Fin L`, and an internally
    `C`-disjoint `(f a, f b)`-path `p`, combining `p` with either arc of `C` produces a cycle
    of length `p.length + t` (whenever `>= 3`) and `p.length + (L - t)` (whenever `>= 3`). -/
theorem cycles_of_C_path {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL3 : 3 ≤ L)
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1)))
    {a b : Fin L} (hab : a ≠ b)
    (p : G.Walk (f a) (f b)) (hp : p.IsPath)
    (hint : ∀ v ∈ p.support, v ∈ Finset.univ.image f → v = f a ∨ v = f b) :
    let t := (b.val + L - a.val) % L
    1 ≤ t ∧ t ≤ L - 1 ∧
    (3 ≤ p.length + t → cycleGraph (p.length + t) ⊑ G) ∧
    (3 ≤ p.length + (L - t) → cycleGraph (p.length + (L - t)) ⊑ G) := by
  classical
  let C : Finset V := Finset.univ.image f
  have h1v : (1 : Fin L).val = 1 := by show 1 % L = 1; exact Nat.mod_eq_of_lt (by omega)
  let t := (b.val + L - a.val) % L
  have ht_lt : t < L := Nat.mod_lt _ (by omega)
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero ht0
    have h1 : 0 < b.val + L - a.val := by have := a.isLt; have := b.isLt; omega
    have h2 : b.val + L - a.val < 2 * L := by have := a.isLt; have := b.isLt; omega
    have hq1 : q = 1 := by nlinarith
    have heq : a.val = b.val := by have := a.isLt; have := b.isLt; rw [hq1, mul_one] at hq; omega
    exact hab (Fin.ext heq)
  have hp_pos : 1 ≤ p.length := by
    by_contra h0
    have hl0 : p.length = 0 := by omega
    exact hab (hfinj (Walk.eq_of_length_eq_zero hl0))
  have hmk : ∀ (len : ℕ) (g : Fin (len + 1) → V),
      1 ≤ len → 3 ≤ p.length + len →
      Function.Injective g →
      (∀ i : Fin len, G.Adj (g i.castSucc) (g i.succ)) →
      g 0 = f b → g (Fin.last len) = f a →
      (∀ i : Fin (len + 1), g i ∈ C) →
      cycleGraph (p.length + len) ⊑ G := by
    intro len g hlen1 hM3 hginj hgadj hg0 hglast hgC
    let M := p.length + len
    have : NeZero M := ⟨by omega⟩
    let cyc : Fin M → V := fun i =>
      if hi : i.val < p.length then p.getVert i.val
      else g ⟨i.val - p.length, by have := i.isLt; omega⟩
    have hp_inj : ∀ i j : ℕ, i ≤ p.length → j ≤ p.length → p.getVert i = p.getVert j → i = j := by
      intro i j hi hj heq
      have hi' : i < p.support.length := by rw [Walk.length_support]; omega
      have hj' : j < p.support.length := by rw [Walk.length_support]; omega
      rw [← Walk.support_getElem_eq_getVert p hi', ← Walk.support_getElem_eq_getVert p hj'] at heq
      exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp heq
    have hcyc_inj : Function.Injective cyc := by
      intro i j hij
      dsimp [cyc] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (hp_inj i.val j.val (by omega) (by omega) hij)
      · have hvC : p.getVert i.val ∈ C := hij ▸ hgC _
        rcases hint (p.getVert i.val) (Walk.getVert_mem_support p i.val) hvC with hfa | hfb
        · have hi0 : i.val = 0 := hp_inj i.val 0 (by omega) (by omega) (hfa.trans (Walk.getVert_zero p).symm)
          have hge : g ⟨j.val - p.length, by have := j.isLt; omega⟩ = g (Fin.last len) :=
            hij.symm.trans (hfa.trans hglast.symm)
          have hjeq := congrArg Fin.val (hginj hge)
          simp at hjeq; have := j.isLt; omega
        · have hil : i.val = p.length := hp_inj i.val p.length (by omega) (le_refl _) (hfb.trans (Walk.getVert_length p).symm)
          omega
      · have hvC : p.getVert j.val ∈ C := hij.symm ▸ hgC _
        rcases hint (p.getVert j.val) (Walk.getVert_mem_support p j.val) hvC with hfa | hfb
        · have hge : g ⟨i.val - p.length, by have := i.isLt; omega⟩ = g (Fin.last len) :=
            hij.trans (hfa.trans hglast.symm)
          have hieq := congrArg Fin.val (hginj hge)
          simp at hieq; have := i.isLt; omega
        · have hjl : j.val = p.length := hp_inj j.val p.length (by omega) (le_refl _) (hfb.trans (Walk.getVert_length p).symm)
          omega
      · have heq := congrArg Fin.val (hginj hij)
        dsimp at heq
        exact Fin.ext (by omega)
    have hcyc_adj : ∀ i : Fin M, G.Adj (cyc i) (cyc (i + 1)) := by
      intro i
      have h1M : (1 : Fin M).val = 1 := by show 1 % M = 1; exact Nat.mod_eq_of_lt (by omega)
      by_cases h1 : i.val + 1 < p.length
      · have hv : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1M, Nat.mod_eq_of_lt (by omega)]
        simp only [cyc, show i.val < p.length by omega, hv, h1, ↓reduceDIte]
        exact p.adj_getVert_succ (by omega)
      · by_cases h2 : i.val + 1 = p.length
        · have hv : (i + 1).val = p.length := by rw [Fin.val_add, h1M, h2, Nat.mod_eq_of_lt (by omega)]
          simp only [cyc, show i.val < p.length by omega, hv, lt_irrefl, ↓reduceDIte, Nat.sub_self]
          have h0 : g ⟨0, by omega⟩ = f b := hg0
          rw [h0]
          have hstep := p.adj_getVert_succ (by omega : i.val < p.length)
          rwa [h2, Walk.getVert_length] at hstep
        · by_cases h3 : i.val + 1 < M
          · have hv : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1M, Nat.mod_eq_of_lt h3]
            have hni : ¬ i.val < p.length := by omega
            have hni1 : ¬ i.val + 1 < p.length := by omega
            simp only [cyc, hni, hv, hni1, ↓reduceDIte]
            have hk : i.val - p.length < len := by omega
            have hstep := hgadj ⟨i.val - p.length, hk⟩
            have heq : i.val + 1 - p.length = i.val - p.length + 1 := by omega
            simpa [Fin.castSucc, Fin.succ, heq] using hstep
          · have hiM : i.val = M - 1 := by have := i.isLt; omega
            have hv : (i + 1).val = 0 := by
              rw [Fin.val_add, h1M, hiM]
              have : M - 1 + 1 = M := by omega
              rw [this, Nat.mod_self]
            have hni : ¬ i.val < p.length := by omega
            have h0lt : 0 < p.length := by omega
            simp only [cyc, hni, hv, h0lt, ↓reduceDIte, Walk.getVert_zero]
            have hstep := hgadj ⟨len - 1, by omega⟩
            have h1' : (⟨len - 1, by omega⟩ : Fin len).castSucc = ⟨i.val - p.length, by have := i.isLt; omega⟩ :=
              Fin.ext (by dsimp; omega)
            have h2' : (⟨len - 1, by omega⟩ : Fin len).succ = Fin.last len := Fin.ext (by dsimp; omega)
            rw [h1', h2', hglast] at hstep
            exact hstep
    exact cycleGraph_le_of_fin hM3 cyc hcyc_inj hcyc_adj
  -- Arc 1: from `f b` backwards to `f a`, length `t`!
  let g1 : Fin (t + 1) → V := fun i => f ⟨(b.val + L - i.val) % L, Nat.mod_lt _ (by omega)⟩
  have hg1_inj : Function.Injective g1 := by
    intro s r hsr
    have hmod : (b.val + L - s.val) % L = (b.val + L - r.val) % L := congrArg Fin.val (hfinj hsr)
    have hsL : s.val < L := by have := s.isLt; omega
    have hrL : r.val < L := by have := r.isLt; omega
    have h1 : b.val + L - s.val = L * ((b.val + L - s.val) / L) + (b.val + L - s.val) % L := (Nat.div_add_mod _ _).symm
    have h2 : b.val + L - r.val = L * ((b.val + L - r.val) / L) + (b.val + L - r.val) % L := (Nat.div_add_mod _ _).symm
    have hd1 : b.val + L - s.val < b.val + L - r.val + L := by omega
    have hd2 : b.val + L - r.val < b.val + L - s.val + L := by omega
    have hq : (b.val + L - s.val) / L = (b.val + L - r.val) / L := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := Nat.mul_le_mul_left L hlt; nlinarith
      · have := Nat.mul_le_mul_left L hlt; nlinarith
    rw [hq, hmod] at h1
    exact Fin.ext (by omega)
  have hg1_adj : ∀ i : Fin t, G.Adj (g1 i.castSucc) (g1 i.succ) := by
    intro i
    have hilt : i.val < t := i.isLt
    have hstep : (⟨(b.val + L - (i.val + 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) + 1 =
        ⟨(b.val + L - i.val) % L, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      simp only [Fin.val_add, h1v, Nat.mod_add_mod]
      congr 1; omega
    have h := hfadj ⟨(b.val + L - (i.val + 1)) % L, Nat.mod_lt _ (by omega)⟩
    rw [hstep] at h
    exact h.symm
  have hg1_0 : g1 0 = f b := by
    simp only [g1, Fin.val_zero, Nat.sub_zero]
    congr 1; apply Fin.ext
    show (b.val + L) % L = b.val
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
  have hg1_last : g1 (Fin.last t) = f a := by
    simp only [g1, Fin.val_last]
    congr 1; apply Fin.ext
    show (b.val + L - t) % L = a.val
    have ha := a.isLt; have hb := b.isLt
    by_cases hle : a.val ≤ b.val
    · have ht_eq : t = b.val - a.val := by
        show (b.val + L - a.val) % L = b.val - a.val
        have : b.val + L - a.val = (b.val - a.val) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [ht_eq]
      have : b.val + L - (b.val - a.val) = a.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    · have ht_eq : t = b.val + L - a.val := Nat.mod_eq_of_lt (by omega)
      rw [ht_eq]
      have : b.val + L - (b.val + L - a.val) = a.val := by omega
      rw [this, Nat.mod_eq_of_lt ha]
  -- Arc 2: from `f b` forwards to `f a`, length `L - t`!
  let g2 : Fin (L - t + 1) → V := fun i => f ⟨(b.val + i.val) % L, Nat.mod_lt _ (by omega)⟩
  have hg2_inj : Function.Injective g2 := by
    intro s r hsr
    have hmod : (b.val + s.val) % L = (b.val + r.val) % L := congrArg Fin.val (hfinj hsr)
    have hsL : s.val < L := by have := s.isLt; omega
    have hrL : r.val < L := by have := r.isLt; omega
    have h1 : b.val + s.val = L * ((b.val + s.val) / L) + (b.val + s.val) % L := (Nat.div_add_mod _ _).symm
    have h2 : b.val + r.val = L * ((b.val + r.val) / L) + (b.val + r.val) % L := (Nat.div_add_mod _ _).symm
    have hq : (b.val + s.val) / L = (b.val + r.val) / L := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := Nat.mul_le_mul_left L hlt; nlinarith
      · have := Nat.mul_le_mul_left L hlt; nlinarith
    rw [hq, hmod] at h1
    exact Fin.ext (by omega)
  have hg2_adj : ∀ i : Fin (L - t), G.Adj (g2 i.castSucc) (g2 i.succ) := by
    intro i
    have hstep : (⟨(b.val + i.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) + 1 =
        ⟨(b.val + (i.val + 1)) % L, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      simp only [Fin.val_add, h1v, Nat.mod_add_mod, Nat.add_assoc]
    simpa [g2, hstep] using hfadj ⟨(b.val + i.val) % L, Nat.mod_lt _ (by omega)⟩
  have hg2_0 : g2 0 = f b := by
    simp only [g2, Fin.val_zero, Nat.add_zero]
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt b.isLt
  have hg2_last : g2 (Fin.last (L - t)) = f a := by
    simp only [g2, Fin.val_last]
    congr 1; apply Fin.ext
    show (b.val + (L - t)) % L = a.val
    have ha := a.isLt; have hb := b.isLt
    by_cases hle : a.val ≤ b.val
    · have ht_eq : t = b.val - a.val := by
        show (b.val + L - a.val) % L = b.val - a.val
        have : b.val + L - a.val = (b.val - a.val) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [ht_eq]
      have : b.val + (L - (b.val - a.val)) = a.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    · have ht_eq : t = b.val + L - a.val := Nat.mod_eq_of_lt (by omega)
      rw [ht_eq]
      have : b.val + (L - (b.val + L - a.val)) = a.val := by omega
      rw [this, Nat.mod_eq_of_lt ha]
  refine ⟨ht_pos, by omega, ?_, ?_⟩
  · intro h3
    exact hmk t g1 ht_pos h3 hg1_inj hg1_adj hg1_0 hg1_last (fun i => Finset.mem_image_of_mem f (Finset.mem_univ _))
  · intro h3
    exact hmk (L - t) g2 (by omega) h3 hg2_inj hg2_adj hg2_0 hg2_last (fun i => Finset.mem_image_of_mem f (Finset.mem_univ _))

/-- Longest-cycle gap bound: if `C` (length `L`) is a longest cycle of `G` and `p` is an internally
    `C`-disjoint `(f a, f b)`-path (`a ≠ b`), then `cycDist L a b >= p.length`. -/
theorem c_path_long_gap {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL3 : 3 ≤ L)
    (hmax : ∀ L' : ℕ, L < L' → ¬ (cycleGraph L' ⊑ G))
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1)))
    {a b : Fin L} (hab : a ≠ b)
    (p : G.Walk (f a) (f b)) (hp : p.IsPath)
    (hint : ∀ v ∈ p.support, v ∈ Finset.univ.image f → v = f a ∨ v = f b) :
    p.length ≤ cycDist L a b := by
  obtain ⟨ht1, htle, hcyc1, hcyc2⟩ := cycles_of_C_path hL3 f hfinj hfadj hab p hp hint
  unfold cycDist; dsimp only
  have hp1 : 1 ≤ p.length := by
    by_contra h0
    have hl0 : p.length = 0 := by omega
    exact hab (hfinj (Walk.eq_of_length_eq_zero hl0))
  have h1 : p.length + (b.val + L - a.val) % L ≤ L := by
    by_contra hgt
    exact hmax _ (by omega) (hcyc1 (by omega))
  have h2 : p.length + (L - (b.val + L - a.val) % L) ≤ L := by
    by_contra hgt
    exact hmax _ (by omega) (hcyc2 (by omega))
  omega

/-- Bad `C`-path bounds: if `C` is an even cycle of length `L >= 2*d` (`d >= 3`), `G` has NO odd
    cycle of length `>= 2*d - 1`, and `p` is a bad `C`-path (`(t + p.length) % 2 = 1`) between
    distinct `f a, f b`, then:
    - `L + 2 * p.length <= 4 * d - 6`,
    - `L <= 4 * d - 8`, `p.length <= d - 3`, `4 <= d`,
    - `L - 2 * d + 3 + p.length <= cycDist L a b`. -/
theorem bad_C_path_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d L : ℕ} [NeZero L] (hd3 : 3 ≤ d) (hLge : 2 * d ≤ L) (hLeven : L % 2 = 0)
    (hnoodd : ∀ L' : ℕ, 2 * d - 1 ≤ L' → L' % 2 = 1 → ¬ (cycleGraph L' ⊑ G))
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1)))
    {a b : Fin L} (hab : a ≠ b)
    (p : G.Walk (f a) (f b)) (hp : p.IsPath)
    (hint : ∀ v ∈ p.support, v ∈ Finset.univ.image f → v = f a ∨ v = f b)
    (hbad : ((b.val + L - a.val) % L + p.length) % 2 = 1) :
    L + 2 * p.length ≤ 4 * d - 6 ∧
    L ≤ 4 * d - 8 ∧
    p.length ≤ d - 3 ∧
    4 ≤ d ∧
    L - 2 * d + 3 + p.length ≤ cycDist L a b := by
  obtain ⟨ht1, htle, hcyc1, hcyc2⟩ := cycles_of_C_path (by omega) f hfinj hfadj hab p hp hint
  have hp1 : 1 ≤ p.length := by
    by_contra h0
    have hl0 : p.length = 0 := by omega
    exact hab (hfinj (Walk.eq_of_length_eq_zero hl0))
  set t := (b.val + L - a.val) % L
  have h1 : p.length + t ≤ 2 * d - 3 := by
    by_contra hgt
    exact hnoodd (p.length + t) (by omega) (by omega) (hcyc1 (by omega))
  have h2 : p.length + (L - t) ≤ 2 * d - 3 := by
    by_contra hgt
    exact hnoodd (p.length + (L - t)) (by omega) (by omega) (hcyc2 (by omega))
  unfold cycDist; dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Existence of a bad `C`-path: in any 2-connected non-bipartite graph `G` containing an even
    cycle `C` (`4 <= L`, `L % 2 = 0`), there exists an internally `C`-disjoint simple path `p`
    between distinct `f a, f b` of opposite parity to `(b - a) % L`. -/
theorem exists_bad_C_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : IsTwoConnected G) (hnb : ¬ G.IsBipartite)
    {L : ℕ} [NeZero L] (hL4 : 4 ≤ L) (hLeven : L % 2 = 0)
    (f : Fin L → V) (hfinj : Function.Injective f)
    (_hfadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    ∃ (a b : Fin L) (p : G.Walk (f a) (f b)),
      a ≠ b ∧ 1 ≤ p.length ∧ p.IsPath ∧
      (∀ v ∈ p.support, v ∈ Finset.univ.image f → v = f a ∨ v = f b) ∧
      ((b.val + L - a.val) % L + p.length) % 2 = 1 := by
  classical
  let C : Finset V := Finset.univ.image f
  have hCcard : C.card = L := by rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
  -- Take ANY odd cycle `O` of `G`
  obtain ⟨LO, hLO3, hLOodd, ⟨cO⟩⟩ := exists_odd_cycle_of_not_isBipartite G hnb
  have : NeZero LO := ⟨by omega⟩
  let g : Fin LO → V := fun i => cO.toEmbedding i
  have hginj : Function.Injective g := cO.toEmbedding.injective
  have hgadj : ∀ i : Fin LO, G.Adj (g i) (g (i + 1)) := by
    intro i
    have hadj : (cycleGraph LO).Adj i (i + 1) := by rw [cycleGraph_adj_iff_ge3 hLO3]; right; rw [add_comm, add_sub_cancel_right]
    exact cO.toHom.map_rel hadj
  let O : Finset V := Finset.univ.image g
  have hOcard : O.card = LO := by rw [Finset.card_image_of_injective _ hginj, Finset.card_fin]
  have h1O : (1 : Fin LO).val = 1 := by show 1 % LO = 1; exact Nat.mod_eq_of_lt (by omega)
  -- Helper: given distinct `ia, ib : Fin LO`, build the two opposite-parity arcs of `O` between `g ia` and `g ib`
  have harcsO : ∀ (ia ib : Fin LO), ia ≠ ib →
      ∃ (w1 w2 : G.Walk (g ia) (g ib)),
        w1.IsPath ∧ w2.IsPath ∧
        (∀ v ∈ w1.support, v ∈ O) ∧ (∀ v ∈ w2.support, v ∈ O) ∧
        (w1.length + w2.length) % 2 = 1 := by
    intro ia ib hab
    let d := (ib.val + LO - ia.val) % LO
    have hd_lt : d < LO := Nat.mod_lt _ (by omega)
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hd0
      have h1 : 0 < ib.val + LO - ia.val := by have := ia.isLt; have := ib.isLt; omega
      have h2 : ib.val + LO - ia.val < 2 * LO := by have := ia.isLt; have := ib.isLt; omega
      have hq1 : q = 1 := by nlinarith
      have heq : ia.val = ib.val := by have := ia.isLt; have := ib.isLt; rw [hq1, mul_one] at hq; omega
      exact hab (Fin.ext heq)
    let g1 : Fin (d + 1) → V := fun t => g ⟨(ia.val + t.val) % LO, Nat.mod_lt _ (by omega)⟩
    have hg1_inj : Function.Injective g1 := by
      intro s r hsr
      have hmod : (ia.val + s.val) % LO = (ia.val + r.val) % LO := congrArg Fin.val (hginj hsr)
      have hsL : s.val < LO := by have := s.isLt; omega
      have hrL : r.val < LO := by have := r.isLt; omega
      have h1 : ia.val + s.val = LO * ((ia.val + s.val) / LO) + (ia.val + s.val) % LO := (Nat.div_add_mod _ _).symm
      have h2 : ia.val + r.val = LO * ((ia.val + r.val) / LO) + (ia.val + r.val) % LO := (Nat.div_add_mod _ _).symm
      have hq : (ia.val + s.val) / LO = (ia.val + r.val) / LO := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := Nat.mul_le_mul_left LO hlt; nlinarith
        · have := Nat.mul_le_mul_left LO hlt; nlinarith
      rw [hq, hmod] at h1; exact Fin.ext (by omega)
    have hg1_adj : ∀ t : Fin d, G.Adj (g1 t.castSucc) (g1 t.succ) := by
      intro t
      have hstep : (⟨(ia.val + t.val) % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) + 1 =
          ⟨(ia.val + (t.val + 1)) % LO, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; simp only [Fin.val_add, h1O, Nat.mod_add_mod, Nat.add_assoc]
      simpa [g1, hstep] using hgadj ⟨(ia.val + t.val) % LO, Nat.mod_lt _ (by omega)⟩
    have hg1_0 : g1 0 = g ia := by
      simp only [g1, Fin.val_zero, Nat.add_zero]; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt ia.isLt
    have hg1_last : g1 (Fin.last d) = g ib := by
      simp only [g1, Fin.val_last]; congr 1; apply Fin.ext
      show (ia.val + (ib.val + LO - ia.val) % LO) % LO = ib.val
      rw [Nat.add_mod_mod]
      have : ia.val + (ib.val + LO - ia.val) = ib.val + LO := by have := ia.isLt; have := ib.isLt; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ib.isLt]
    let w1 := (walkOfFin g1 hg1_adj).copy hg1_0 hg1_last
    let e := LO - d
    let g2 : Fin (e + 1) → V := fun t => g ⟨(ia.val + LO - t.val) % LO, Nat.mod_lt _ (by omega)⟩
    have hg2_inj : Function.Injective g2 := by
      intro s r hsr
      have hmod : (ia.val + LO - s.val) % LO = (ia.val + LO - r.val) % LO := congrArg Fin.val (hginj hsr)
      have hsL : s.val < LO := by have := s.isLt; omega
      have hrL : r.val < LO := by have := r.isLt; omega
      have h1 : ia.val + LO - s.val = LO * ((ia.val + LO - s.val) / LO) + (ia.val + LO - s.val) % LO := (Nat.div_add_mod _ _).symm
      have h2 : ia.val + LO - r.val = LO * ((ia.val + LO - r.val) / LO) + (ia.val + LO - r.val) % LO := (Nat.div_add_mod _ _).symm
      have hd1 : ia.val + LO - s.val < ia.val + LO - r.val + LO := by omega
      have hd2 : ia.val + LO - r.val < ia.val + LO - s.val + LO := by omega
      have hq : (ia.val + LO - s.val) / LO = (ia.val + LO - r.val) / LO := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := Nat.mul_le_mul_left LO hlt; nlinarith
        · have := Nat.mul_le_mul_left LO hlt; nlinarith
      rw [hq, hmod] at h1; exact Fin.ext (by omega)
    have hg2_adj : ∀ t : Fin e, G.Adj (g2 t.castSucc) (g2 t.succ) := by
      intro t
      have htlt : t.val < e := t.isLt
      have hstep : (⟨(ia.val + LO - (t.val + 1)) % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) + 1 =
          ⟨(ia.val + LO - t.val) % LO, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; simp only [Fin.val_add, h1O, Nat.mod_add_mod]; congr 1; omega
      have h := hgadj ⟨(ia.val + LO - (t.val + 1)) % LO, Nat.mod_lt _ (by omega)⟩
      rw [hstep] at h; exact h.symm
    have hg2_0 : g2 0 = g ia := by
      simp only [g2, Fin.val_zero, Nat.sub_zero]; congr 1; apply Fin.ext
      show (ia.val + LO) % LO = ia.val
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt ia.isLt]
    have hg2_last : g2 (Fin.last e) = g ib := by
      simp only [g2, Fin.val_last]; congr 1; apply Fin.ext
      show (ia.val + LO - (LO - d)) % LO = ib.val
      have : ia.val + LO - (LO - d) = ia.val + d := by omega
      rw [this]; show (ia.val + (ib.val + LO - ia.val) % LO) % LO = ib.val
      rw [Nat.add_mod_mod]
      have h2 : ia.val + (ib.val + LO - ia.val) = ib.val + LO := by have := ia.isLt; have := ib.isLt; omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ib.isLt]
    let w2 := (walkOfFin g2 hg2_adj).copy hg2_0 hg2_last
    refine ⟨w1, w2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Walk.isPath_def]; simp only [w1, Walk.support_copy, walkOfFin_support]; exact List.nodup_ofFn.mpr hg1_inj
    · rw [Walk.isPath_def]; simp only [w2, Walk.support_copy, walkOfFin_support]; exact List.nodup_ofFn.mpr hg2_inj
    · intro v hv; simp only [w1, Walk.support_copy, walkOfFin_support, List.mem_ofFn] at hv
      obtain ⟨t, rfl⟩ := hv; exact Finset.mem_image_of_mem g (Finset.mem_univ _)
    · intro v hv; simp only [w2, Walk.support_copy, walkOfFin_support, List.mem_ofFn] at hv
      obtain ⟨t, rfl⟩ := hv; exact Finset.mem_image_of_mem g (Finset.mem_univ _)
    · simp only [w1, w2, Walk.length_copy, walkOfFin_length]; omega
  -- Case split on `|(O ∩ C)|`: `>= 2`, `= 1`, or `= 0`!
  by_cases hhit2 : 2 ≤ (O ∩ C).card
  · -- Case A: `O` hits `C` in >= 2 vertices! Walk along `O` between consecutive hits of `C`.
    have hne : (O ∩ C).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v0, hv0⟩ := hne
    obtain ⟨hv0O, hv0C⟩ := Finset.mem_inter.mp hv0
    obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hv0O
    obtain ⟨a0, _, ha0eq⟩ := Finset.mem_image.mp hv0C
    let idx : ℕ → Fin LO := fun t => ⟨(i0.val + t) % LO, Nat.mod_lt _ (by omega)⟩
    let colC : V → Bool := fun v =>
      if hv : v ∈ C then decide ((Finset.mem_image.mp hv).choose.val % 2 = 1) else false
    have hcolC_f : ∀ a : Fin L, colC (f a) = decide (a.val % 2 = 1) := by
      intro a
      have hmem : f a ∈ C := Finset.mem_image_of_mem f (Finset.mem_univ a)
      simp only [colC, hmem, ↓reduceDIte]
      have hch := (Finset.mem_image.mp hmem).choose_spec.2
      rw [hfinj hch]
    let hval : ℕ → Bool := fun t => xor (decide (a0.val % 2 = 1)) (decide (t % 2 = 1))
    -- Note `idx 0 = i0`, `idx LO = i0`, and `hval LO ≠ colC (g (idx LO))`!
    have hidx0 : g (idx 0) = f a0 := by
      have : idx 0 = i0 := Fin.ext (by simp [idx, Nat.mod_eq_of_lt i0.isLt])
      rw [this, ha0eq]
    have hidxLO : g (idx LO) = f a0 := by
      have : idx LO = i0 := Fin.ext (by simp [idx, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt])
      rw [this, ha0eq]
    -- Set of mismatch hits `t ∈ {1, ..., LO}` where `g (idx t) ∈ C` and `hval t ≠ colC (g (idx t))`
    let Bad := (Finset.range (LO + 1)).filter (fun t => 1 ≤ t ∧ g (idx t) ∈ C ∧ hval t ≠ colC (g (idx t)))
    have hLO_bad : LO ∈ Bad := by
      simp only [Bad, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by omega, hidxLO ▸ Finset.mem_image_of_mem f (Finset.mem_univ a0), ?_⟩
      rw [hidxLO, hcolC_f a0]
      dsimp [hval]; rw [hLOodd]; simp
    let t_next := Bad.min' ⟨LO, hLO_bad⟩
    have ht_next_mem : t_next ∈ Bad := Finset.min'_mem Bad ⟨LO, hLO_bad⟩
    have ht_next_spec := Finset.mem_filter.mp ht_next_mem
    have ht_next_le : t_next ≤ LO := by have := Finset.mem_range.mp ht_next_spec.1; omega
    have ht_next_pos : 1 ≤ t_next := ht_next_spec.2.1
    have ht_next_C : g (idx t_next) ∈ C := ht_next_spec.2.2.1
    have ht_next_mis : hval t_next ≠ colC (g (idx t_next)) := ht_next_spec.2.2.2
    -- Let `t_prev` be the largest hit `< t_next` with `g (idx t) ∈ C`!
    let Prev := (Finset.range t_next).filter (fun t => g (idx t) ∈ C)
    have h0_prev : 0 ∈ Prev := by
      simp only [Prev, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hidx0 ▸ Finset.mem_image_of_mem f (Finset.mem_univ a0)⟩
    let t_prev := Prev.max' ⟨0, h0_prev⟩
    have ht_prev_mem : t_prev ∈ Prev := Finset.max'_mem Prev ⟨0, h0_prev⟩
    have ht_prev_lt : t_prev < t_next := Finset.mem_range.mp (Finset.mem_filter.mp ht_prev_mem).1
    have ht_prev_C : g (idx t_prev) ∈ C := (Finset.mem_filter.mp ht_prev_mem).2
    -- At `t_prev`, `hval t_prev = colC (g (idx t_prev))` (by minimality of `t_next`, or `t_prev = 0`)!
    have ht_prev_ok : hval t_prev = colC (g (idx t_prev)) := by
      by_cases h0 : t_prev = 0
      · rw [h0, hidx0, hcolC_f a0]; simp [hval]
      · by_contra hne
        have hmem : t_prev ∈ Bad := by
          simp only [Bad, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by omega, ht_prev_C, hne⟩
        have hle := Finset.min'_le Bad t_prev hmem
        omega
    -- No intermediate `t` (`t_prev < t < t_next`) hits `C`!
    have hno_mid : ∀ t : ℕ, t_prev < t → t < t_next → g (idx t) ∉ C := by
      intro t h1 h2 hC
      have hmem : t ∈ Prev := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, hC⟩
      have hle := Finset.le_max' Prev t hmem
      omega
    -- Moreover `t_next - t_prev < LO` because `|O ∩ C| >= 2` gives a hit strictly between `0` and `LO`!
    have hlen_lt : t_next - t_prev < LO := by
      by_contra hge
      have hp0 : t_prev = 0 := by omega
      have hnL : t_next = LO := by omega
      -- Then NO `t` with `0 < t < LO` has `g (idx t) ∈ C`, so `O ∩ C ⊆ {g i0}`, contradicting `2 <= (O ∩ C).card`!
      have hsub : O ∩ C ⊆ {g i0} := by
        intro v hv
        obtain ⟨hvO, hvC⟩ := Finset.mem_inter.mp hv
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvO
        let d := (j.val + LO - i0.val) % LO
        have hd_lt : d < LO := Nat.mod_lt _ (by omega)
        have hidx_d : idx d = j := by
          apply Fin.ext
          show (i0.val + (j.val + LO - i0.val) % LO) % LO = j.val
          rw [Nat.add_mod_mod]
          have : i0.val + (j.val + LO - i0.val) = j.val + LO := by have := i0.isLt; have := j.isLt; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        by_cases hd0 : d = 0
        · rw [← hidx_d, hd0]
          have : idx 0 = i0 := Fin.ext (by simp [idx, Nat.mod_eq_of_lt i0.isLt])
          rw [this]; exact Finset.mem_singleton_self _
        · exact False.elim (hno_mid d (by omega) (by omega) (hidx_d.symm ▸ hvC))
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this; omega
    -- Build the sub-path of `O` from `t_prev` to `t_next` of length `len = t_next - t_prev`!
    obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp ht_prev_C
    obtain ⟨b, _, hb_eq⟩ := Finset.mem_image.mp ht_next_C
    let len := t_next - t_prev
    let gp : Fin (len + 1) → V := fun s => g (idx (t_prev + s.val))
    have hgp_inj : Function.Injective gp := by
      intro s r hsr
      have hmod : (i0.val + (t_prev + s.val)) % LO = (i0.val + (t_prev + r.val)) % LO := congrArg Fin.val (hginj hsr)
      have hsL : s.val < LO := by have := s.isLt; omega
      have hrL : r.val < LO := by have := r.isLt; omega
      have h1 : i0.val + (t_prev + s.val) = LO * ((i0.val + (t_prev + s.val)) / LO) + (i0.val + (t_prev + s.val)) % LO := (Nat.div_add_mod _ _).symm
      have h2 : i0.val + (t_prev + r.val) = LO * ((i0.val + (t_prev + r.val)) / LO) + (i0.val + (t_prev + r.val)) % LO := (Nat.div_add_mod _ _).symm
      have hq : (i0.val + (t_prev + s.val)) / LO = (i0.val + (t_prev + r.val)) / LO := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := Nat.mul_le_mul_left LO hlt; nlinarith
        · have := Nat.mul_le_mul_left LO hlt; nlinarith
      rw [hq, hmod] at h1; exact Fin.ext (by omega)
    have hgp_adj : ∀ s : Fin len, G.Adj (gp s.castSucc) (gp s.succ) := by
      intro s
      have hstep : idx (t_prev + s.val) + 1 = idx (t_prev + (s.val + 1)) := by
        apply Fin.ext; simp only [idx, Fin.val_add, h1O, Nat.mod_add_mod, Nat.add_assoc]
      simpa [gp, hstep] using hgadj (idx (t_prev + s.val))
    have hgp0 : gp 0 = f a := by simp only [gp, Fin.val_zero, Nat.add_zero]; exact ha_eq.symm
    have hgpl : gp (Fin.last len) = f b := by
      simp only [gp, Fin.val_last]
      have : t_prev + len = t_next := by omega
      rw [this]; exact hb_eq.symm
    let p := (walkOfFin gp hgp_adj).copy hgp0 hgpl
    have hp_path : p.IsPath := by
      rw [Walk.isPath_def]; simp only [p, Walk.support_copy, walkOfFin_support]; exact List.nodup_ofFn.mpr hgp_inj
    have hab : a ≠ b := by
      intro heq
      have h0l : gp 0 = gp (Fin.last len) := hgp0.trans ((congrArg f heq).trans hgpl.symm)
      have := congrArg Fin.val (hgp_inj h0l)
      simp at this; omega
    have hp_int : ∀ v ∈ p.support, v ∈ C → v = f a ∨ v = f b := by
      intro v hv hvC
      simp only [p, Walk.support_copy, walkOfFin_support, List.mem_ofFn] at hv
      obtain ⟨s, rfl⟩ := hv
      by_cases hs0 : s.val = 0
      · left; have : s = 0 := Fin.ext hs0; rw [this, hgp0]
      · by_cases hsl : s.val = len
        · right; have : s = Fin.last len := Fin.ext hsl; rw [this, hgpl]
        · exact False.elim (hno_mid (t_prev + s.val) (by omega) (by have := s.isLt; omega) hvC)
    have hpar_bad : ((b.val + L - a.val) % L + p.length) % 2 = 1 := by
      rw [← ha_eq, hcolC_f a] at ht_prev_ok
      rw [← hb_eq, hcolC_f b] at ht_next_mis
      have hplen : p.length = len := by simp [p, walkOfFin_length]
      rw [hplen]
      have hmod2 : ((b.val + L - a.val) % L) % 2 = (b.val + L - a.val) % 2 := by
        have hdiv : 2 ∣ L := ⟨L / 2, by omega⟩
        exact Nat.mod_mod_of_dvd (b.val + L - a.val) hdiv
      have ha_lt := a.isLt; have hb_lt := b.isLt
      -- Compute parity directly from `ht_prev_ok` and `ht_next_mis`!
      dsimp [hval] at ht_prev_ok ht_next_mis
      have hdiff_par : (b.val + a.val + len) % 2 = 1 := by
        by_contra hev
        have h1 : decide (t_next % 2 = 1) = xor (decide (t_prev % 2 = 1)) (decide (len % 2 = 1)) := by
          cases htp : decide (t_prev % 2 = 1) <;> cases hl : decide (len % 2 = 1)
          · have : t_prev % 2 = 0 := by have := of_decide_eq_false htp; omega
            have : len % 2 = 0 := by have := of_decide_eq_false hl; omega
            have : t_next % 2 = 0 := by omega
            simp [this]
          · have : t_prev % 2 = 0 := by have := of_decide_eq_false htp; omega
            have : len % 2 = 1 := of_decide_eq_true hl
            have : t_next % 2 = 1 := by omega
            simp [this]
          · have : t_prev % 2 = 1 := of_decide_eq_true htp
            have : len % 2 = 0 := by have := of_decide_eq_false hl; omega
            have : t_next % 2 = 1 := by omega
            simp [this]
          · have : t_prev % 2 = 1 := of_decide_eq_true htp
            have : len % 2 = 1 := of_decide_eq_true hl
            have : t_next % 2 = 0 := by omega
            simp [this]
        have h2 : decide (b.val % 2 = 1) = xor (decide (a.val % 2 = 1)) (decide (len % 2 = 1)) := by
          cases ha' : decide (a.val % 2 = 1) <;> cases hl : decide (len % 2 = 1)
          · have : a.val % 2 = 0 := by have := of_decide_eq_false ha'; omega
            have : len % 2 = 0 := by have := of_decide_eq_false hl; omega
            have : b.val % 2 = 0 := by omega
            simp [this]
          · have : a.val % 2 = 0 := by have := of_decide_eq_false ha'; omega
            have : len % 2 = 1 := of_decide_eq_true hl
            have : b.val % 2 = 1 := by omega
            simp [this]
          · have : a.val % 2 = 1 := of_decide_eq_true ha'
            have : len % 2 = 0 := by have := of_decide_eq_false hl; omega
            have : b.val % 2 = 1 := by omega
            simp [this]
          · have : a.val % 2 = 1 := of_decide_eq_true ha'
            have : len % 2 = 1 := of_decide_eq_true hl
            have : b.val % 2 = 0 := by omega
            simp [this]
        apply ht_next_mis
        rw [h1, h2, ← ht_prev_ok]
        cases decide (a0.val % 2 = 1) <;> cases decide (t_prev % 2 = 1) <;> cases decide (len % 2 = 1) <;> rfl
      omega
    exact ⟨a, b, p, hab, by rw [Walk.length_copy, walkOfFin_length]; omega, hp_path, hp_int, hpar_bad⟩
  · -- `|O ∩ C| <= 1`: either `|O ∩ C| = 1` or `|O ∩ C| = 0`!
    by_cases hhit1 : (O ∩ C).Nonempty
    · -- Case B: `O ∩ C = {z}`!
      obtain ⟨z, hz⟩ := hhit1
      have hinter_eq : O ∩ C = {z} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hz)
          (by rw [Finset.card_singleton]; omega)).symm
      obtain ⟨hzO, hzC⟩ := Finset.mem_inter.mp hz
      obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hzO
      obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp hzC
      have hO'ne : (O.erase (g i0)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hzO, hOcard]; omega
      have hC'ne : (C.erase (g i0)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hzC, hCcard]; omega
      obtain ⟨u, v, q, huO', hvC', hqpath, hz_notq, hqminO', hqminC'⟩ :=
        exists_minimal_between_avoid G h2c (g i0) (O.erase (g i0)) (C.erase (g i0))
          hO'ne hC'ne (Finset.notMem_erase _ O) (Finset.notMem_erase _ C)
      obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase huO')
      obtain ⟨b, _, hb_eq⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hvC')
      have hi01 : i0 ≠ i1 := fun h => (Finset.mem_erase.mp huO').1 (congrArg g h.symm)
      have hab : a ≠ b := fun h => (Finset.mem_erase.mp hvC').1 (hb_eq.symm.trans ((congrArg f h.symm).trans ha_eq))
      obtain ⟨w1, w2, hw1p, hw2p, hw1O, hw2O, hw12par⟩ := harcsO i0 i1 hi01
      -- Glue `w1` (or `w2`) with `q` (copying `g i0 = f a` and `v = f b`)!
      have hmkP : ∀ (w : G.Walk (g i0) (g i1)), w.IsPath → (∀ t ∈ w.support, t ∈ O) →
          ∃ p : G.Walk (f a) (f b), p.length = w.length + q.length ∧ p.IsPath ∧
            (∀ t ∈ p.support, t ∈ C → t = f a ∨ t = f b) := by
        intro w hwp hwO
        have hcat_path : (w.append q).IsPath := by
          apply concat_paths_meeting_at_end w q hwp hqpath
          intro t htw htq
          have htO : t ∈ O := hwO t htw
          have htne : t ≠ g i0 := fun h => hz_notq (h ▸ htq)
          exact hqminO' t htq (Finset.mem_erase.mpr ⟨htne, htO⟩)
        let p := (w.append q).copy ha_eq.symm hb_eq.symm
        refine ⟨p, by simp [p, Walk.length_append], by simpa [p] using hcat_path, ?_⟩
        intro t htp htC
        simp only [p, Walk.support_copy, Walk.support_append, List.mem_append] at htp
        rcases htp with htw | htq
        · have htOC : t ∈ O ∩ C := Finset.mem_inter.mpr ⟨hwO t htw, htC⟩
          rw [hinter_eq, Finset.mem_singleton] at htOC
          exact Or.inl (htOC.trans ha_eq.symm)
        · have htq' : t ∈ q.support := List.tail_subset _ htq
          have htne : t ≠ g i0 := fun h => hz_notq (h ▸ htq')
          have ht_eq := hqminC' t htq' (Finset.mem_erase.mpr ⟨htne, htC⟩)
          exact Or.inr (ht_eq.trans hb_eq.symm)
      obtain ⟨p1, hp1l, hp1p, hp1int⟩ := hmkP w1 hw1p hw1O
      obtain ⟨p2, hp2l, hp2p, hp2int⟩ := hmkP w2 hw2p hw2O
      have h1pos : 1 ≤ p1.length := by by_contra h0; exact hab (hfinj (Walk.eq_of_length_eq_zero (p := p1) (by omega)))
      have h2pos : 1 ≤ p2.length := by by_contra h0; exact hab (hfinj (Walk.eq_of_length_eq_zero (p := p2) (by omega)))
      by_cases h1bad : ((b.val + L - a.val) % L + p1.length) % 2 = 1
      · exact ⟨a, b, p1, hab, h1pos, hp1p, hp1int, h1bad⟩
      · exact ⟨a, b, p2, hab, h2pos, hp2p, hp2int, by omega⟩
    · -- Case C: `O` and `C` are completely disjoint! Apply 2-path Menger `exists_two_disjoint_paths`!
      have hdisj : Disjoint O C := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hhit1)
      have hGconn : G.Connected := connected_of_isTwoConnected h2c
      obtain ⟨w0⟩ := hGconn (g 0) (f 0)
      obtain ⟨u1, u2, v1, v2, q1, q2, hu1O, hu2O, hv1C, hv2C, hu12, hv12,
          hq1p, hq2p, hqdisj, hq1O, hq1C, hq2O, hq2C⟩ :=
        exists_two_disjoint_paths G h2c w0.length O C hdisj (by omega) (by omega)
          ⟨g 0, Finset.mem_image_of_mem g (Finset.mem_univ 0),
           f 0, Finset.mem_image_of_mem f (Finset.mem_univ 0), w0, rfl⟩
      obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp hu1O
      obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp hu2O
      obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp hv1C
      obtain ⟨b, _, hb_eq⟩ := Finset.mem_image.mp hv2C
      have hi12 : i1 ≠ i2 := fun h => hu12 (congrArg g h)
      have hab : a ≠ b := fun h => hv12 (ha_eq.symm.trans ((congrArg f h).trans hb_eq))
      obtain ⟨w1, w2, hw1p, hw2p, hw1O, hw2O, hw12par⟩ := harcsO i1 i2 hi12
      have hmkP : ∀ (w : G.Walk (g i1) (g i2)), w.IsPath → (∀ t ∈ w.support, t ∈ O) →
          ∃ p : G.Walk (f a) (f b), p.length = q1.length + w.length + q2.length ∧ p.IsPath ∧
            (∀ t ∈ p.support, t ∈ C → t = f a ∨ t = f b) := by
        intro w hwp hwO
        have h1_path : (q1.reverse.append w).IsPath := by
          apply concat_paths_meeting_at_end q1.reverse w hq1p.reverse hwp
          intro t ht1 htw
          rw [Walk.support_reverse, List.mem_reverse] at ht1
          exact hq1O t ht1 (hwO t htw)
        have h2_path : ((q1.reverse.append w).append q2).IsPath := by
          apply concat_paths_meeting_at_end (q1.reverse.append w) q2 h1_path hq2p
          intro t ht12 ht2
          rw [Walk.support_append, List.mem_append] at ht12
          rcases ht12 with ht1 | htw
          · rw [Walk.support_reverse, List.mem_reverse] at ht1
            exact False.elim (hqdisj t ht1 ht2)
          · exact hq2O t ht2 (hwO t (List.tail_subset _ htw))
        let p := ((q1.reverse.append w).append q2).copy ha_eq.symm hb_eq.symm
        refine ⟨p, by simp [p, Walk.length_append, Walk.length_reverse], by simpa [p] using h2_path, ?_⟩
        intro t htp htC
        simp only [p, Walk.support_copy, Walk.support_append, Walk.support_reverse, List.mem_append, List.mem_reverse] at htp
        rcases htp with (ht1 | htw) | ht2
        · exact Or.inl ((hq1C t ht1 htC).trans ha_eq.symm)
        · exact False.elim (Finset.disjoint_left.mp hdisj (hwO t (List.tail_subset _ htw)) htC)
        · exact Or.inr ((hq2C t (List.tail_subset _ ht2) htC).trans hb_eq.symm)
      obtain ⟨p1, hp1l, hp1p, hp1int⟩ := hmkP w1 hw1p hw1O
      obtain ⟨p2, hp2l, hp2p, hp2int⟩ := hmkP w2 hw2p hw2O
      have h1pos : 1 ≤ p1.length := by by_contra h0; exact hab (hfinj (Walk.eq_of_length_eq_zero (p := p1) (by omega)))
      have h2pos : 1 ≤ p2.length := by by_contra h0; exact hab (hfinj (Walk.eq_of_length_eq_zero (p := p2) (by omega)))
      by_cases h1bad : ((b.val + L - a.val) % L + p1.length) % 2 = 1
      · exact ⟨a, b, p1, hab, h1pos, hp1p, hp1int, h1bad⟩
      · exact ⟨a, b, p2, hab, h2pos, hp2p, hp2int, by omega⟩


/-
## Section 4: `circle_gap_bound` and Eliminating Every Component `H` of `G - V(C)` with `|V(H)| >= 2`
-/

/-- Helper: on a circle `Fin L`, any subset `S` of size `>= 2` whose distinct elements are at
    pairwise `cycDist L a b >= g` satisfies `S.card * g <= L`. -/
theorem circle_single_gap_bound {L g : ℕ} (hL : 1 ≤ L) (S : Finset (Fin L))
    (hS2 : 2 ≤ S.card) (hdist : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → g ≤ cycDist L a b) :
    S.card * g ≤ L := by
  classical
  let r := S.card
  let e : Fin r ≃o S := S.orderIsoOfFin rfl
  let u : Fin r → Fin L := fun j => (e j).1
  have hu_mem : ∀ j : Fin r, u j ∈ S := fun j => (e j).2
  have hu_strict : StrictMono u := fun i j hij => e.strictMono hij
  have hu_inj : Function.Injective u := hu_strict.injective
  let next : Fin r → Fin r := fun j => ⟨(j.val + 1) % r, Nat.mod_lt _ (by omega)⟩
  let gap : Fin r → ℕ := fun j =>
    if h : j.val + 1 < r then (u ⟨j.val + 1, h⟩).val - (u j).val
    else L + (u ⟨0, by omega⟩).val - (u j).val
  have hsum : ∑ j : Fin r, gap j = L := by
    have htele : ∀ k : ℕ, (hk : k < r) →
        ∑ j ∈ (Finset.univ : Finset (Fin r)).filter (fun j => j.val < k), gap j =
          (u ⟨k, hk⟩).val - (u ⟨0, by omega⟩).val := by
      intro k
      induction k with
      | zero => intro hk; simp
      | succ k ih =>
        intro hk
        have hflt : (Finset.univ : Finset (Fin r)).filter (fun j => j.val < k + 1) =
            insert ⟨k, by omega⟩ ((Finset.univ : Finset (Fin r)).filter (fun j => j.val < k)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : (⟨k, by omega⟩ : Fin r) ∉ (Finset.univ : Finset (Fin r)).filter (fun j => j.val < k) := by
          simp
        rw [hflt, Finset.sum_insert hnot, ih (by omega)]
        have hgapk : gap ⟨k, by omega⟩ = (u ⟨k + 1, hk⟩).val - (u ⟨k, by omega⟩).val := by
          simp only [gap, hk, ↓reduceDIte]
        rw [hgapk]
        have hle1 : (u ⟨0, by omega⟩).val ≤ (u ⟨k, by omega⟩).val := by
          by_cases hk0 : k = 0
          · subst hk0; exact le_refl _
          · exact le_of_lt (hu_strict (show (⟨0, by omega⟩ : Fin r) < ⟨k, by omega⟩ from Nat.pos_of_ne_zero hk0))
        have hle2 : (u ⟨k, by omega⟩).val ≤ (u ⟨k + 1, hk⟩).val :=
          le_of_lt (hu_strict (show (⟨k, by omega⟩ : Fin r) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k))
        omega
    have hsplit : (Finset.univ : Finset (Fin r)) =
        insert ⟨r - 1, by omega⟩ ((Finset.univ : Finset (Fin r)).filter (fun j => j.val < r - 1)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff, true_iff]
      have := j.isLt; omega
    have hnot : (⟨r - 1, by omega⟩ : Fin r) ∉ (Finset.univ : Finset (Fin r)).filter (fun j => j.val < r - 1) := by
      simp
    rw [hsplit, Finset.sum_insert hnot, htele (r - 1) (by omega)]
    have hlast : gap ⟨r - 1, by omega⟩ = L + (u ⟨0, by omega⟩).val - (u ⟨r - 1, by omega⟩).val := by
      simp only [gap, show ¬ (r - 1 + 1 < r) by omega, ↓reduceDIte]
    rw [hlast]
    have hle : (u ⟨0, by omega⟩).val ≤ (u ⟨r - 1, by omega⟩).val :=
      le_of_lt (hu_strict (show (⟨0, by omega⟩ : Fin r) < ⟨r - 1, by omega⟩ by change 0 < r - 1; omega))
    have hltL : (u ⟨r - 1, by omega⟩).val < L := (u ⟨r - 1, by omega⟩).isLt
    omega
  have hgap_ge : ∀ j : Fin r, g ≤ gap j := by
    intro j
    have hjne : j ≠ next j := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [next] at hval
      by_cases h : j.val + 1 < r
      · rw [Nat.mod_eq_of_lt h] at hval; omega
      · have hjr : j.val = r - 1 := by have := j.isLt; omega
        rw [hjr, show r - 1 + 1 = r by omega, Nat.mod_self] at hval; omega
    have hd := hdist (u j) (hu_mem j) (u (next j)) (hu_mem (next j)) (fun h => hjne (hu_inj h))
    have hgap_eq : gap j = ((u (next j)).val + L - (u j).val) % L := by
      by_cases h : j.val + 1 < r
      · have hnx : next j = ⟨j.val + 1, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
        rw [hnx]; simp only [gap, h, ↓reduceDIte]
        have hlt : (u j).val < (u ⟨j.val + 1, h⟩).val := hu_strict (show j < ⟨j.val + 1, h⟩ from Nat.lt_succ_self _)
        have hltL := (u ⟨j.val + 1, h⟩).isLt
        have : (u ⟨j.val + 1, h⟩).val + L - (u j).val = ((u ⟨j.val + 1, h⟩).val - (u j).val) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hjr : j.val = r - 1 := by have := j.isLt; omega
        have hnx : next j = ⟨0, by omega⟩ := Fin.ext (by simp [next, hjr, show r - 1 + 1 = r by omega])
        rw [hnx]; simp only [gap, h, ↓reduceDIte]
        have hlt : (u ⟨0, by omega⟩).val < (u j).val := hu_strict (show (⟨0, by omega⟩ : Fin r) < j by change 0 < j.val; omega)
        have hltL := (u j).isLt
        rw [Nat.add_comm (u ⟨0, by omega⟩).val L]
        exact (Nat.mod_eq_of_lt (by omega)).symm
    unfold cycDist at hd; dsimp only at hd
    omega
  calc S.card * g = ∑ _j : Fin r, g := by simp [r]
    _ ≤ ∑ j : Fin r, gap j := Finset.sum_le_sum (fun j _ => hgap_ge j)
    _ = L := hsum

/-- Universal Circle Gap Lemma (`circle_gap_bound`):
    For `A, B ⊆ Fin L` with `A.Nonempty`, `B.Nonempty`, `2 <= (A ∪ B).card`, `2 <= g`,
    pairwise distance `>= 2` inside `A` and inside `B`, and cross distance `>= g` between
    distinct `a ∈ A, b ∈ B`:
    `2 * (A ∪ B).card + (g - 2) * F <= L`, where
    `F = (A ∩ B).card + (if (A \ B).Nonempty then 1 else 0) + (if (B \ A).Nonempty then 1 else 0) >= 2`. -/
theorem circle_gap_bound {L g : ℕ} (hL : 1 ≤ L) (hg : 2 ≤ g)
    (A B : Finset (Fin L)) (hAne : A.Nonempty) (hBne : B.Nonempty) (hU2 : 2 ≤ (A ∪ B).card)
    (hAA : ∀ a1 ∈ A, ∀ a2 ∈ A, a1 ≠ a2 → 2 ≤ cycDist L a1 a2)
    (hBB : ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 → 2 ≤ cycDist L b1 b2)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → g ≤ cycDist L a b) :
    let F := (A ∩ B).card + (if (A \ B).Nonempty then 1 else 0) + (if (B \ A).Nonempty then 1 else 0)
    2 ≤ F ∧ 2 * (A ∪ B).card + (g - 2) * F ≤ L := by
  classical
  let U := A ∪ B
  let r := U.card
  have hr2 : 2 ≤ r := hU2
  let e : Fin r ≃o U := U.orderIsoOfFin rfl
  let u : Fin r → Fin L := fun j => (e j).1
  have hu_mem : ∀ j : Fin r, u j ∈ U := fun j => (e j).2
  have hu_strict : StrictMono u := fun i j hij => e.strictMono hij
  have hu_inj : Function.Injective u := hu_strict.injective
  let next : Fin r → Fin r := fun j => ⟨(j.val + 1) % r, Nat.mod_lt _ (by omega)⟩
  let gap : Fin r → ℕ := fun j =>
    if h : j.val + 1 < r then (u ⟨j.val + 1, h⟩).val - (u j).val
    else L + (u ⟨0, by omega⟩).val - (u j).val
  have hsum : ∑ j : Fin r, gap j = L := by
    have htele : ∀ k : ℕ, (hk : k < r) →
        ∑ j ∈ (Finset.univ : Finset (Fin r)).filter (fun j => j.val < k), gap j =
          (u ⟨k, hk⟩).val - (u ⟨0, by omega⟩).val := by
      intro k
      induction k with
      | zero => intro hk; simp
      | succ k ih =>
        intro hk
        have hflt : (Finset.univ : Finset (Fin r)).filter (fun j => j.val < k + 1) =
            insert ⟨k, by omega⟩ ((Finset.univ : Finset (Fin r)).filter (fun j => j.val < k)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnot : (⟨k, by omega⟩ : Fin r) ∉ (Finset.univ : Finset (Fin r)).filter (fun j => j.val < k) := by simp
        rw [hflt, Finset.sum_insert hnot, ih (by omega)]
        have hgapk : gap ⟨k, by omega⟩ = (u ⟨k + 1, hk⟩).val - (u ⟨k, by omega⟩).val := by simp only [gap, hk, ↓reduceDIte]
        rw [hgapk]
        have hle1 : (u ⟨0, by omega⟩).val ≤ (u ⟨k, by omega⟩).val := by
          by_cases hk0 : k = 0
          · subst hk0; exact le_refl _
          · exact le_of_lt (hu_strict (show (⟨0, by omega⟩ : Fin r) < ⟨k, by omega⟩ from Nat.pos_of_ne_zero hk0))
        have hle2 : (u ⟨k, by omega⟩).val ≤ (u ⟨k + 1, hk⟩).val :=
          le_of_lt (hu_strict (show (⟨k, by omega⟩ : Fin r) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k))
        omega
    have hsplit : (Finset.univ : Finset (Fin r)) =
        insert ⟨r - 1, by omega⟩ ((Finset.univ : Finset (Fin r)).filter (fun j => j.val < r - 1)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff, true_iff]
      have := j.isLt; omega
    have hnot : (⟨r - 1, by omega⟩ : Fin r) ∉ (Finset.univ : Finset (Fin r)).filter (fun j => j.val < r - 1) := by simp
    rw [hsplit, Finset.sum_insert hnot, htele (r - 1) (by omega)]
    have hlast : gap ⟨r - 1, by omega⟩ = L + (u ⟨0, by omega⟩).val - (u ⟨r - 1, by omega⟩).val := by
      simp only [gap, show ¬ (r - 1 + 1 < r) by omega, ↓reduceDIte]
    rw [hlast]
    have hle : (u ⟨0, by omega⟩).val ≤ (u ⟨r - 1, by omega⟩).val :=
      le_of_lt (hu_strict (show (⟨0, by omega⟩ : Fin r) < ⟨r - 1, by omega⟩ by change 0 < r - 1; omega))
    have hltL : (u ⟨r - 1, by omega⟩).val < L := (u ⟨r - 1, by omega⟩).isLt
    omega
  have hne_next : ∀ j : Fin r, u j ≠ u (next j) := by
    intro j heq
    have hval := congrArg Fin.val (hu_inj heq)
    dsimp [next] at hval
    by_cases h : j.val + 1 < r
    · rw [Nat.mod_eq_of_lt h] at hval; omega
    · have hjr : j.val = r - 1 := by have := j.isLt; omega
      rw [hjr, show r - 1 + 1 = r by omega, Nat.mod_self] at hval; omega
  have hgap_ge_dist : ∀ j : Fin r, cycDist L (u j) (u (next j)) ≤ gap j := by
    intro j
    have hgap_eq : gap j = ((u (next j)).val + L - (u j).val) % L := by
      by_cases h : j.val + 1 < r
      · have hnx : next j = ⟨j.val + 1, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
        rw [hnx]; simp only [gap, h, ↓reduceDIte]
        have hlt : (u j).val < (u ⟨j.val + 1, h⟩).val := hu_strict (show j < ⟨j.val + 1, h⟩ from Nat.lt_succ_self _)
        have hltL := (u ⟨j.val + 1, h⟩).isLt
        have : (u ⟨j.val + 1, h⟩).val + L - (u j).val = ((u ⟨j.val + 1, h⟩).val - (u j).val) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hjr : j.val = r - 1 := by have := j.isLt; omega
        have hnx : next j = ⟨0, by omega⟩ := Fin.ext (by simp [next, hjr, show r - 1 + 1 = r by omega])
        rw [hnx]; simp only [gap, h, ↓reduceDIte]
        have hlt : (u ⟨0, by omega⟩).val < (u j).val := hu_strict (show (⟨0, by omega⟩ : Fin r) < j by change 0 < j.val; omega)
        have hltL := (u j).isLt
        rw [Nat.add_comm (u ⟨0, by omega⟩).val L]
        exact (Nat.mod_eq_of_lt (by omega)).symm
    unfold cycDist; dsimp only; omega
  have hgap_ge2 : ∀ j : Fin r, 2 ≤ gap j := by
    intro j
    have hd := hgap_ge_dist j
    rcases Finset.mem_union.mp (hu_mem j) with hjA | hjB <;>
    rcases Finset.mem_union.mp (hu_mem (next j)) with hnA | hnB
    · have := hAA _ hjA _ hnA (hne_next j); omega
    · have := hAB _ hjA _ hnB (hne_next j); omega
    · have := hAB _ hnA _ hjB (hne_next j).symm; rw [cycDist_symm] at this; omega
    · have := hBB _ hjB _ hnB (hne_next j); omega
  let J0 : Finset (Fin r) := Finset.univ.filter (fun j => u j ∈ A ∩ B)
  let J1 : Finset (Fin r) := Finset.univ.filter (fun j => u j ∈ A \ B ∧ u (next j) ∉ A \ B)
  let J2 : Finset (Fin r) := Finset.univ.filter (fun j => u j ∈ B \ A ∧ u (next j) ∉ B \ A)
  let J := J0 ∪ J1 ∪ J2
  have hlong : ∀ j ∈ J, g ≤ gap j := by
    intro j hj
    have hd := hgap_ge_dist j
    simp only [J, J0, J1, J2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with (h0 | ⟨h1, hn1⟩) | ⟨h2, hn2⟩
    · obtain ⟨hjA, hjB⟩ := Finset.mem_inter.mp h0
      rcases Finset.mem_union.mp (hu_mem (next j)) with hnA | hnB
      · have := hAB _ hnA _ hjB (hne_next j).symm; rw [cycDist_symm] at this; omega
      · have := hAB _ hjA _ hnB (hne_next j); omega
    · have hjA : u j ∈ A := (Finset.mem_sdiff.mp h1).1
      have hnB : u (next j) ∈ B := by
        rcases Finset.mem_union.mp (hu_mem (next j)) with hnA | hnB
        · by_contra hnB'; exact hn1 (Finset.mem_sdiff.mpr ⟨hnA, hnB'⟩)
        · exact hnB
      have := hAB _ hjA _ hnB (hne_next j); omega
    · have hjB : u j ∈ B := (Finset.mem_sdiff.mp h2).1
      have hnA : u (next j) ∈ A := by
        rcases Finset.mem_union.mp (hu_mem (next j)) with hnA | hnB
        · exact hnA
        · by_contra hnA'; exact hn2 (Finset.mem_sdiff.mpr ⟨hnB, hnA'⟩)
      have := hAB _ hnA _ hjB (hne_next j).symm; rw [cycDist_symm] at this; omega
  have hJ0_card : J0.card = (A ∩ B).card := by
    have himg : J0.image u = A ∩ B := by
      ext x
      simp only [Finset.mem_image, J0, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hx
        have hxU : x ∈ U := Finset.mem_union_left B (Finset.mem_inter.mp hx).1
        refine ⟨e.symm ⟨x, hxU⟩, ?_, ?_⟩
        · have : u (e.symm ⟨x, hxU⟩) = x := by simp [u]
          rwa [this]
        · simp [u]
    rw [← himg, Finset.card_image_of_injective J0 hu_inj]
  have hex_trans : ∀ S : Finset (Fin L), S ⊆ U → S.Nonempty → (∃ x ∈ U, x ∉ S) →
      ∃ j : Fin r, u j ∈ S ∧ u (next j) ∉ S := by
    intro S hSU ⟨s0, hs0⟩ ⟨t0, ht0U, ht0S⟩
    let j0 : Fin r := e.symm ⟨s0, hSU hs0⟩
    have hj0 : u j0 ∈ S := by
      have h : u j0 = s0 := by simp [u, j0]
      rw [h]; exact hs0
    let k0 : Fin r := e.symm ⟨t0, ht0U⟩
    have hk0 : u k0 ∉ S := by
      have h : u k0 = t0 := by simp [u, k0]
      rw [h]; exact ht0S
    let step : ℕ → Fin r := fun t => ⟨(j0.val + t) % r, Nat.mod_lt _ (by omega)⟩
    let d0 := (k0.val + r - j0.val) % r
    have hstep_d0 : step d0 = k0 := by
      apply Fin.ext
      show (j0.val + (k0.val + r - j0.val) % r) % r = k0.val
      rw [Nat.add_mod_mod]
      have : j0.val + (k0.val + r - j0.val) = k0.val + r := by have := j0.isLt; have := k0.isLt; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k0.isLt]
    have hex_out : ∃ t : ℕ, u (step t) ∉ S := ⟨d0, hstep_d0.symm ▸ hk0⟩
    let t_min := Nat.find hex_out
    have ht_out : u (step t_min) ∉ S := Nat.find_spec hex_out
    have ht_pos : 1 ≤ t_min := by
      by_contra h0
      have : t_min = 0 := by omega
      rw [this] at ht_out
      have hs0' : step 0 = j0 := Fin.ext (by simp [step, Nat.mod_eq_of_lt j0.isLt])
      exact ht_out (hs0'.symm ▸ hj0)
    have ht_prev : u (step (t_min - 1)) ∈ S := by
      by_contra hnot
      exact Nat.find_min hex_out (by omega : t_min - 1 < t_min) hnot
    have hnx : next (step (t_min - 1)) = step t_min := by
      apply Fin.ext; simp only [next, step, Nat.mod_add_mod]; congr 1; omega
    exact ⟨step (t_min - 1), ht_prev, hnx.symm ▸ ht_out⟩
  have hJ1_ge : (if (A \ B).Nonempty then 1 else 0) ≤ J1.card := by
    split_ifs with hne
    · obtain ⟨b0, hb0⟩ := hBne
      obtain ⟨j, hj1, hj2⟩ := hex_trans (A \ B) (Finset.sdiff_subset.trans Finset.subset_union_left) hne
        ⟨b0, Finset.mem_union_right A hb0, fun h => (Finset.mem_sdiff.mp h).2 hb0⟩
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩⟩
    · omega
  have hJ2_ge : (if (B \ A).Nonempty then 1 else 0) ≤ J2.card := by
    split_ifs with hne
    · obtain ⟨a0, ha0⟩ := hAne
      obtain ⟨j, hj1, hj2⟩ := hex_trans (B \ A) (Finset.sdiff_subset.trans Finset.subset_union_right) hne
        ⟨a0, Finset.mem_union_left B ha0, fun h => (Finset.mem_sdiff.mp h).2 ha0⟩
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩⟩
    · omega
  have hdisj01 : Disjoint J0 J1 := by
    rw [Finset.disjoint_left]; intro j h0 h1
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).2.1).2 (Finset.mem_inter.mp (Finset.mem_filter.mp h0).2).2
  have hdisj02 : Disjoint J0 J2 := by
    rw [Finset.disjoint_left]; intro j h0 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).2.1).2 (Finset.mem_inter.mp (Finset.mem_filter.mp h0).2).1
  have hdisj12 : Disjoint J1 J2 := by
    rw [Finset.disjoint_left]; intro j h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).2.1).2 (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).2.1).1
  have hJ_card : (A ∩ B).card + (if (A \ B).Nonempty then 1 else 0) + (if (B \ A).Nonempty then 1 else 0) ≤ J.card := by
    have hdisj01_2 : Disjoint (J0 ∪ J1) J2 := Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩
    have hc : J.card = J0.card + J1.card + J2.card := by
      dsimp [J]; rw [Finset.card_union_of_disjoint hdisj01_2, Finset.card_union_of_disjoint hdisj01]
    omega
  have hF2 : 2 ≤ (A ∩ B).card + (if (A \ B).Nonempty then 1 else 0) + (if (B \ A).Nonempty then 1 else 0) := by
    by_cases h2 : 2 ≤ (A ∩ B).card
    · omega
    · by_cases h1 : (A ∩ B).card = 1
      · have hlt : (A ∩ B).card < (A ∪ B).card := by omega
        obtain ⟨x, hxU, hxI⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        rcases Finset.mem_union.mp hxU with hxA | hxB
        · have hxB : x ∉ B := fun h => hxI (Finset.mem_inter.mpr ⟨hxA, h⟩)
          have hne : (A \ B).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxB⟩⟩
          simp only [hne, ↓reduceIte]; omega
        · have hxA : x ∉ A := fun h => hxI (Finset.mem_inter.mpr ⟨h, hxB⟩)
          have hne : (B \ A).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨hxB, hxA⟩⟩
          simp only [hne, ↓reduceIte]; omega
      · have h0 : A ∩ B = ∅ := Finset.card_eq_zero.mp (by omega)
        obtain ⟨a0, ha0⟩ := hAne
        obtain ⟨b0, hb0⟩ := hBne
        have hne1 : (A \ B).Nonempty := ⟨a0, Finset.mem_sdiff.mpr ⟨ha0, fun h => by
          have : a0 ∈ A ∩ B := Finset.mem_inter.mpr ⟨ha0, h⟩; rw [h0] at this; exact Finset.notMem_empty _ this⟩⟩
        have hne2 : (B \ A).Nonempty := ⟨b0, Finset.mem_sdiff.mpr ⟨hb0, fun h => by
          have : b0 ∈ A ∩ B := Finset.mem_inter.mpr ⟨h, hb0⟩; rw [h0] at this; exact Finset.notMem_empty _ this⟩⟩
        simp only [hne1, hne2, ↓reduceIte]; omega
  refine ⟨hF2, ?_⟩
  have hsum_ge : 2 * r + (g - 2) * J.card ≤ ∑ j : Fin r, gap j := by
    have hsplit : ∑ j : Fin r, gap j = ∑ j ∈ J, gap j + ∑ j ∈ Finset.univ \ J, gap j := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ J)]
    have h1 : J.card * g ≤ ∑ j ∈ J, gap j := by
      calc J.card * g = ∑ _j ∈ J, g := by simp
        _ ≤ ∑ j ∈ J, gap j := Finset.sum_le_sum (fun j hj => hlong j hj)
    have h2 : (Finset.univ \ J).card * 2 ≤ ∑ j ∈ Finset.univ \ J, gap j := by
      calc (Finset.univ \ J).card * 2 = ∑ _j ∈ Finset.univ \ J, 2 := by simp
        _ ≤ ∑ j ∈ Finset.univ \ J, gap j := Finset.sum_le_sum (fun j _ => hgap_ge2 j)
    have hcard_sdiff : (Finset.univ \ J).card = r - J.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
    have hJle : J.card ≤ r := by
      calc J.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_card (Finset.subset_univ J)
        _ = r := Finset.card_fin r
    rw [hcard_sdiff] at h2
    have hmul : 2 * r + (g - 2) * J.card = J.card * g + (r - J.card) * 2 := by
      zify [hJle, hg]; ring
    omega
  have hmul_le : (g - 2) * ((A ∩ B).card + (if (A \ B).Nonempty then 1 else 0) + (if (B \ A).Nonempty then 1 else 0)) ≤
      (g - 2) * J.card := Nat.mul_le_mul_left (g - 2) hJ_card
  have hr_eq : r = (A ∪ B).card := rfl
  omega

/-- Pure arithmetic helper: kills any two sets `A, B ⊆ Fin L` with `|A| >= d - 1`, `|B| >= d - 1`,
    cross distance `>= 3`, and `A ∩ B` pairwise distance `>= L - 2*d + 5` when `2*d <= L <= 4*d - 8`, `4 <= d`. -/
theorem kill_large_pair_with_parity {L d : ℕ} (hd4 : 4 ≤ d) (hLge : 2 * d ≤ L) (hLle : L ≤ 4 * d - 8)
    (A B : Finset (Fin L)) (hA : d - 1 ≤ A.card) (hB : d - 1 ≤ B.card)
    (hAA : ∀ a1 ∈ A, ∀ a2 ∈ A, a1 ≠ a2 → 2 ≤ cycDist L a1 a2)
    (hBB : ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 → 2 ≤ cycDist L b1 b2)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → 3 ≤ cycDist L a b)
    (hII : ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x ≠ y → L - 2 * d + 5 ≤ cycDist L x y) :
    False := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hU2 : 2 ≤ (A ∪ B).card := by
    have := Finset.card_le_card (Finset.subset_union_left (s₁ := A) (s₂ := B)); omega
  obtain ⟨_, hbound⟩ := circle_gap_bound (by omega) (by omega : 2 ≤ 3) A B hAne hBne hU2 hAA hBB hAB
  have hu : (A ∪ B).card + (A ∩ B).card = A.card + B.card := Finset.card_union_add_card_inter A B
  set c := (A ∩ B).card
  by_cases hc_big : d - 1 ≤ c
  · have hI2 : 2 ≤ (A ∩ B).card := by omega
    have hsingle := circle_single_gap_bound (by omega) (A ∩ B) hI2 hII
    have h5 : 5 ≤ L - 2 * d + 5 := by omega
    have : c * 5 ≤ L := (Nat.mul_le_mul_left c h5).trans hsingle
    omega
  · have hAB_ne : (A \ B).Nonempty := by
      have h1 : (A \ B).card + c = A.card := Finset.card_sdiff_add_card_inter A B
      exact Finset.card_pos.mp (by omega)
    have hBA_ne : (B \ A).Nonempty := by
      have h1 : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
      rw [Finset.inter_comm] at h1
      exact Finset.card_pos.mp (by omega)
    simp only [hAB_ne, hBA_ne, ↓reduceIte] at hbound
    have hL1 : 4 * d ≤ L + 2 + c := by omega
    have hc2 : 2 ≤ c := by omega
    have hc_le : c + 2 ≤ d := by omega
    have hsingle : c * (L - 2 * d + 5) ≤ L := circle_single_gap_bound (by omega) (A ∩ B) hc2 hII
    have hstep : c * (L + 5) ≤ L + c * (2 * d) := by
      have : L - 2 * d + 5 + 2 * d = L + 5 := by omega
      have hmul : c * (L - 2 * d + 5) + c * (2 * d) = c * (L + 5) := by rw [← Nat.mul_add, this]
      omega
    nlinarith

/-- End-block decomposition of any finite connected graph `H` on `>= 3` vertices that is NOT 2-connected:
    extracts TWO disjoint end-blocks `(c1, D1)` and `(c2, D2)` whose complement `univ \ (D1 ∪ D2)` is connected. -/
theorem endblock_decomposition {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hconn : H.Connected) (h3 : 3 ≤ Fintype.card W) (hnot2c : ¬ IsTwoConnected H) :
    ∃ (c1 c2 : W) (D1 D2 : Finset W),
      D1.Nonempty ∧ D2.Nonempty ∧ Disjoint D1 D2 ∧
      c1 ∉ D1 ∧ c1 ∉ D2 ∧ c2 ∉ D1 ∧ c2 ∉ D2 ∧
      (H.induce (D1 : Set W)).Connected ∧
      (H.induce (D2 : Set W)).Connected ∧
      (∀ u ∈ D1, ∀ v : W, H.Adj u v → v ∈ D1 ∨ v = c1) ∧
      (∀ u ∈ D2, ∀ v : W, H.Adj u v → v ∈ D2 ∨ v = c2) ∧
      (D1.card = 1 ∨ IsTwoConnected (H.induce ((insert c1 D1 : Finset W) : Set W))) ∧
      (D2.card = 1 ∨ IsTwoConnected (H.induce ((insert c2 D2 : Finset W) : Set W))) ∧
      (H.induce ((Finset.univ \ (D1 ∪ D2) : Finset W) : Set W)).Connected := by
  classical
  have hmin_is_block : ∀ (Allow : Finset W)
      (hValid_ex : ∃ k : ℕ, ∃ c : W, ∃ D : Finset W,
        D.card = k ∧ D.Nonempty ∧ D ⊆ Allow ∧ c ∉ D ∧ (insert c D).card < Fintype.card W ∧
        (H.induce (D : Set W)).Connected ∧ (∀ u ∈ D, ∀ v : W, H.Adj u v → v ∈ D ∨ v = c)),
      ∃ c : W, ∃ D : Finset W,
        D.Nonempty ∧ D ⊆ Allow ∧ c ∉ D ∧ (insert c D).card < Fintype.card W ∧
        (H.induce (D : Set W)).Connected ∧ (∀ u ∈ D, ∀ v : W, H.Adj u v → v ∈ D ∨ v = c) ∧
        (D.card = 1 ∨ IsTwoConnected (H.induce ((insert c D : Finset W) : Set W))) := by
    intro Allow hex
    let k0 := Nat.find hex
    obtain ⟨c, D, hDcard, hDne, hDAllow, hcD, hDlt, hDconn, hDadj⟩ := Nat.find_spec hex
    have hmin : ∀ k < k0, ¬ ∃ c' : W, ∃ D' : Finset W,
        D'.card = k ∧ D'.Nonempty ∧ D' ⊆ Allow ∧ c' ∉ D' ∧ (insert c' D').card < Fintype.card W ∧
        (H.induce (D' : Set W)).Connected ∧ (∀ u ∈ D', ∀ v : W, H.Adj u v → v ∈ D' ∨ v = c') :=
      fun k hlt => Nat.find_min hex hlt
    refine ⟨c, D, hDne, hDAllow, hcD, hDlt, hDconn, hDadj, ?_⟩
    by_cases hD1 : D.card = 1
    · exact Or.inl hD1
    · right
      have hD2 : 2 ≤ D.card := by have := Finset.card_pos.mpr hDne; omega
      let B : Finset W := insert c D
      have hB3 : 3 ≤ B.card := by rw [Finset.card_insert_of_notMem hcD]; omega
      refine ⟨by simpa [Fintype.card_coe] using hB3, ?_⟩
      intro u
      let Bu := (H.induce (B : Set W)).induce {v | v ≠ u}
      by_cases huc : u.1 = c
      · obtain ⟨u0, hu0D⟩ := hDne
        have hu0_ne : (⟨u0, by simp [B, hu0D]⟩ : (B : Set W)) ≠ u := fun h => hcD ((congrArg Subtype.val h).trans huc ▸ hu0D)
        have hto : ∀ z : {v : (B : Set W) | v ≠ u}, Bu.Reachable z ⟨⟨u0, by simp [hu0D]⟩, hu0_ne⟩ := by
          intro z
          have hzD : z.1.1 ∈ D := by
            have hzB := z.1.2; simp only [B, Finset.mem_coe, Finset.mem_insert] at hzB
            rcases hzB with h1 | h2
            · exact False.elim (z.2 (Subtype.ext (h1.trans huc.symm)))
            · exact h2
          obtain ⟨pw⟩ := hDconn ⟨z.1.1, hzD⟩ ⟨u0, hu0D⟩
          have hlift : ∀ {a0 b0 : (D : Set W)} (r : (H.induce (D : Set W)).Walk a0 b0), b0 = ⟨u0, hu0D⟩ →
              Bu.Reachable ⟨⟨a0.1, by simp [a0.2]⟩, fun h => hcD ((congrArg Subtype.val h).trans huc ▸ a0.2)⟩
                ⟨⟨u0, by simp [hu0D]⟩, hu0_ne⟩ := by
            intro a0 b0 r hb0
            induction r with
            | nil => subst hb0; exact Reachable.refl _
            | @cons a1 b1 _ hab1 r' ih =>
              have hadj : Bu.Adj
                  ⟨⟨a1.1, by simp [a1.2]⟩, fun h => hcD ((congrArg Subtype.val h).trans huc ▸ a1.2)⟩
                  ⟨⟨b1.1, by simp [b1.2]⟩, fun h => hcD ((congrArg Subtype.val h).trans huc ▸ b1.2)⟩ := hab1
              exact (Adj.reachable hadj).trans (ih hb0)
          exact hlift pw rfl
        have : Nonempty {v : (B : Set W) | v ≠ u} := ⟨⟨⟨u0, by simp [B, hu0D]⟩, hu0_ne⟩⟩
        refine Connected.mk ?_
        intro a b; exact (hto a).trans (hto b).symm
      · have huD : u.1 ∈ D := by
          have huB := u.2; simp only [Finset.mem_coe, Finset.mem_insert] at huB
          rcases huB with h1 | h2
          · exact False.elim (huc h1)
          · exact h2
        have hc_ne : (⟨c, by simp [B]⟩ : (B : Set W)) ≠ u := fun h => huc (congrArg Subtype.val h).symm
        have hto_c : ∀ z : {v : (B : Set W) | v ≠ u}, Bu.Reachable z ⟨⟨c, by simp⟩, hc_ne⟩ := by
          intro z
          by_cases hzc : z.1.1 = c
          · have : z = ⟨⟨c, by simp [B]⟩, hc_ne⟩ := Subtype.ext (Subtype.ext hzc); rw [this]
          · by_contra hnot
            have hzD : z.1.1 ∈ D := by
              have hzB := z.1.2; simp only [B, Finset.mem_coe, Finset.mem_insert] at hzB
              rcases hzB with h1 | h2
              · exact False.elim (hzc h1)
              · exact h2
            let HDu := H.induce ((D.erase u.1 : Finset W) : Set W)
            have hz_er : z.1.1 ∈ D.erase u.1 := Finset.mem_erase.mpr ⟨fun h => z.2 (Subtype.ext h), hzD⟩
            let D' : Finset W := Finset.univ.filter (fun v =>
              ∃ hv : v ∈ D.erase u.1, HDu.Reachable ⟨z.1.1, hz_er⟩ ⟨v, hv⟩)
            have hD'sub : D' ⊆ D.erase u.1 := fun v hv => (Finset.mem_filter.mp hv).2.1
            have hD'subD : D' ⊆ D := hD'sub.trans (Finset.erase_subset u.1 D)
            have hD'lt : D'.card < k0 := by
              show D'.card < Nat.find hex; rw [← hDcard]
              exact (Finset.card_le_card hD'sub).trans_lt (Finset.card_erase_lt_of_mem huD)
            have hzD' : z.1.1 ∈ D' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_er, Reachable.refl _⟩
            have hD'adj : ∀ w ∈ D', ∀ v : W, H.Adj w v → v ∈ D' ∨ v = u.1 := by
              intro w hw v hwv
              have hwD : w ∈ D := hD'subD hw
              rcases hDadj w hwD v hwv with hvD | hvc
              · by_cases hvu : v = u.1
                · exact Or.inr hvu
                · left
                  obtain ⟨hw_er, hr⟩ := (Finset.mem_filter.mp hw).2
                  have hv_er : v ∈ D.erase u.1 := Finset.mem_erase.mpr ⟨hvu, hvD⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_er, hr.trans (Adj.reachable (G := HDu) hwv)⟩
              · obtain ⟨hw_er, ⟨pw⟩⟩ := (Finset.mem_filter.mp hw).2
                have hzw : Bu.Reachable z ⟨⟨w, by simp [hwD]⟩,
                    fun h => (Finset.mem_erase.mp hw_er).1 (congrArg Subtype.val h)⟩ := by
                  have hlift : ∀ {a0 b0 : ((D.erase u.1 : Finset W) : Set W)} (r : HDu.Walk a0 b0),
                      Bu.Reachable ⟨⟨a0.1, by simp [Finset.mem_of_mem_erase a0.2]⟩,
                          fun h => (Finset.mem_erase.mp a0.2).1 (congrArg Subtype.val h)⟩
                        ⟨⟨b0.1, by simp [Finset.mem_of_mem_erase b0.2]⟩,
                          fun h => (Finset.mem_erase.mp b0.2).1 (congrArg Subtype.val h)⟩ := by
                    intro a0 b0 r
                    induction r with
                    | nil => exact Reachable.refl _
                    | @cons a1 b1 _ hab1 r' ih =>
                      have hadj : Bu.Adj
                          ⟨⟨a1.1, by simp [Finset.mem_of_mem_erase a1.2]⟩,
                            fun h => (Finset.mem_erase.mp a1.2).1 (congrArg Subtype.val h)⟩
                          ⟨⟨b1.1, by simp [Finset.mem_of_mem_erase b1.2]⟩,
                            fun h => (Finset.mem_erase.mp b1.2).1 (congrArg Subtype.val h)⟩ := hab1
                      exact (Adj.reachable hadj).trans ih
                  exact hlift pw
                have hwc : Bu.Adj ⟨⟨w, by simp [hwD]⟩,
                    fun h => (Finset.mem_erase.mp hw_er).1 (congrArg Subtype.val h)⟩
                    ⟨⟨c, by simp⟩, hc_ne⟩ := hvc ▸ hwv
                exact False.elim (hnot (hzw.trans (Adj.reachable hwc)))
            have hD'conn : (H.induce (D' : Set W)).Connected := by
              have : Nonempty (D' : Set W) := ⟨⟨z.1.1, hzD'⟩⟩
              refine Connected.mk ?_
              intro a b
              have hto : ∀ t : (D' : Set W), (H.induce (D' : Set W)).Reachable ⟨z.1.1, hzD'⟩ t := by
                intro ⟨t, ht⟩
                obtain ⟨_, ⟨pw⟩⟩ := (Finset.mem_filter.mp ht).2
                have hlift : ∀ {a0 b0 : ((D.erase u.1 : Finset W) : Set W)} (r : HDu.Walk a0 b0),
                    HDu.Reachable ⟨z.1.1, hz_er⟩ a0 →
                    ∀ (ha0 : a0.1 ∈ D') (hb0 : b0.1 ∈ D'),
                      (H.induce (D' : Set W)).Reachable ⟨a0.1, ha0⟩ ⟨b0.1, hb0⟩ := by
                  intro a0 b0 r hra0 ha0 hb0
                  induction r with
                  | nil => exact Reachable.refl _
                  | @cons a1 b1 _ hab1 r' ih =>
                    have hrb1 : HDu.Reachable ⟨z.1.1, hz_er⟩ b1 := hra0.trans (Adj.reachable hab1)
                    have hb1D' : b1.1 ∈ D' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b1.2, hrb1⟩
                    exact (Adj.reachable (G := H.induce (D' : Set W)) (u := ⟨a1.1, ha0⟩) (v := ⟨b1.1, hb1D'⟩) hab1).trans
                      (ih hrb1 hb1D' hb0)
                exact hlift pw (Reachable.refl _) hzD' ht
              exact (hto a).symm.trans (hto b)
            have hD'lt_card : (insert u.1 D').card < Fintype.card W := by
              have hc_not : c ∉ insert u.1 D' := by
                simp only [Finset.mem_insert, not_or]
                exact ⟨Ne.symm huc, fun h => hcD (hD'subD h)⟩
              calc (insert u.1 D').card < (insert c (insert u.1 D')).card := by rw [Finset.card_insert_of_notMem hc_not]; omega
                _ ≤ (Finset.univ : Finset W).card := Finset.card_le_card (fun _ _ => Finset.mem_univ _)
                _ = Fintype.card W := Finset.card_univ
            exact hmin D'.card hD'lt ⟨u.1, D', rfl, ⟨z.1.1, hzD'⟩, hD'subD.trans hDAllow,
              fun h => (Finset.mem_erase.mp (hD'sub h)).1 rfl, hD'lt_card, hD'conn, hD'adj⟩
        have : Nonempty {v : (B : Set W) | v ≠ u} := ⟨⟨⟨c, by simp [B]⟩, hc_ne⟩⟩
        refine Connected.mk ?_
        intro a b; exact (hto_c a).trans (hto_c b).symm
  have hcut_ex : ∃ c0 : W, ¬ (H.induce {u : W | u ≠ c0}).Connected := by
    by_contra hall; push Not at hall
    exact hnot2c ⟨h3, hall⟩
  obtain ⟨c0, hc0_disc⟩ := hcut_ex
  let H0 := H.induce {u : W | u ≠ c0}
  have hex_pair0 : ∃ a b : {u : W | u ≠ c0}, ¬ H0.Reachable a b := by
    by_contra hall; push Not at hall
    have hlt : ({c0} : Finset W).card < (Finset.univ : Finset W).card := by rw [Finset.card_univ, Finset.card_singleton]; omega
    obtain ⟨w0, _, hw0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have : Nonempty {u : W | u ≠ c0} := ⟨⟨w0, by simpa using hw0⟩⟩
    exact hc0_disc (Connected.mk hall)
  obtain ⟨a0, b0, hab0⟩ := hex_pair0
  let D0 : Finset W := Finset.univ.filter (fun v => ∃ hv : v ≠ c0, H0.Reachable a0 ⟨v, hv⟩)
  have ha0D0 : a0.1 ∈ D0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a0.2, Reachable.refl _⟩
  have hb0_not : b0.1 ∉ insert c0 D0 := by
    simp only [Finset.mem_insert, D0, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists]
    exact ⟨b0.2, fun _ hr => hab0 hr⟩
  have hD0_adj : ∀ u ∈ D0, ∀ v : W, H.Adj u v → v ∈ D0 ∨ v = c0 := by
    intro u hu v huv
    by_cases hvc : v = c0
    · exact Or.inr hvc
    · left; obtain ⟨_, hr⟩ := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc, hr.trans (Adj.reachable (G := H0) huv)⟩
  have hD0_conn : (H.induce (D0 : Set W)).Connected := by
    have : Nonempty (D0 : Set W) := ⟨⟨a0.1, ha0D0⟩⟩
    refine Connected.mk ?_
    intro x y
    have hto : ∀ t : (D0 : Set W), (H.induce (D0 : Set W)).Reachable ⟨a0.1, ha0D0⟩ t := by
      intro ⟨t, ht⟩
      obtain ⟨_, ⟨pw⟩⟩ := (Finset.mem_filter.mp ht).2
      have hlift : ∀ {u1 u2 : {w : W | w ≠ c0}} (r : H0.Walk u1 u2), H0.Reachable a0 u1 →
          ∀ (h1 : u1.1 ∈ D0) (h2 : u2.1 ∈ D0), (H.induce (D0 : Set W)).Reachable ⟨u1.1, h1⟩ ⟨u2.1, h2⟩ := by
        intro u1 u2 r hr1 h1 h2
        induction r with
        | nil => exact Reachable.refl _
        | @cons x1 y1 _ hxy1 r' ih =>
          have hry1 : H0.Reachable a0 y1 := hr1.trans (Adj.reachable hxy1)
          have hy1 : y1.1 ∈ D0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y1.2, hry1⟩
          exact (Adj.reachable (G := H.induce (D0 : Set W)) (u := ⟨x1.1, h1⟩) (v := ⟨y1.1, hy1⟩) hxy1).trans (ih hry1 hy1 h2)
      exact hlift pw (Reachable.refl _) ha0D0 ht
    exact (hto x).symm.trans (hto y)
  have hD0_lt : (insert c0 D0).card < Fintype.card W := by
    calc (insert c0 D0).card < (insert b0.1 (insert c0 D0)).card := by rw [Finset.card_insert_of_notMem hb0_not]; omega
      _ ≤ (Finset.univ : Finset W).card := Finset.card_le_card (fun _ _ => Finset.mem_univ _)
      _ = Fintype.card W := Finset.card_univ
  obtain ⟨c1, D1, hD1ne, _, hc1D1, hD1lt, hD1conn, hD1adj, hD1blk⟩ :=
    hmin_is_block Finset.univ ⟨D0.card, c0, D0, rfl, ⟨a0.1, ha0D0⟩, Finset.subset_univ _,
      by simp [D0], hD0_lt, hD0_conn, hD0_adj⟩
  let Allow2 : Finset W := Finset.univ \ insert c1 D1
  have hAllow2_ne : Allow2.Nonempty := by
    have hlt : (insert c1 D1).card < (Finset.univ : Finset W).card := by rw [Finset.card_univ]; exact hD1lt
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩⟩
  obtain ⟨w2, hw2⟩ := hAllow2_ne
  have hw2_c1 : w2 ≠ c1 := fun h => (Finset.mem_sdiff.mp hw2).2 (Finset.mem_insert.mpr (Or.inl h))
  have hw2_D1 : w2 ∉ D1 := fun h => (Finset.mem_sdiff.mp hw2).2 (Finset.mem_insert.mpr (Or.inr h))
  let H1 := H.induce {u : W | u ≠ c1}
  let D2_0 : Finset W := Finset.univ.filter (fun v => ∃ hv : v ≠ c1, H1.Reachable ⟨w2, hw2_c1⟩ ⟨v, hv⟩)
  have hw2_D20 : w2 ∈ D2_0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2_c1, Reachable.refl _⟩
  have hD20_sub : D2_0 ⊆ Allow2 := by
    intro v hv
    obtain ⟨hvc1, ⟨pw⟩⟩ := (Finset.mem_filter.mp hv).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, not_or]
    refine ⟨hvc1, ?_⟩
    have hnoD1 : ∀ {u1 u2 : {w : W | w ≠ c1}} (r : H1.Walk u1 u2), u1.1 ∉ D1 → u2.1 ∉ D1 := by
      intro u1 u2 r hu1
      induction r with
      | nil => exact hu1
      | @cons x1 y1 _ hxy1 r' ih =>
        apply ih
        intro hy1D1
        rcases hD1adj y1.1 hy1D1 x1.1 hxy1.symm with hx1D1 | hx1c1
        · exact hu1 hx1D1
        · exact x1.2 hx1c1
    exact hnoD1 pw hw2_D1
  have hD20_adj : ∀ u ∈ D2_0, ∀ v : W, H.Adj u v → v ∈ D2_0 ∨ v = c1 := by
    intro u hu v huv
    by_cases hvc : v = c1
    · exact Or.inr hvc
    · left; obtain ⟨_, hr⟩ := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc, hr.trans (Adj.reachable (G := H1) huv)⟩
  have hD20_conn : (H.induce (D2_0 : Set W)).Connected := by
    have : Nonempty (D2_0 : Set W) := ⟨⟨w2, hw2_D20⟩⟩
    refine Connected.mk ?_
    intro x y
    have hto : ∀ t : (D2_0 : Set W), (H.induce (D2_0 : Set W)).Reachable ⟨w2, hw2_D20⟩ t := by
      intro ⟨t, ht⟩
      obtain ⟨_, ⟨pw⟩⟩ := (Finset.mem_filter.mp ht).2
      have hlift : ∀ {u1 u2 : {w : W | w ≠ c1}} (r : H1.Walk u1 u2), H1.Reachable ⟨w2, hw2_c1⟩ u1 →
          ∀ (h1 : u1.1 ∈ D2_0) (h2 : u2.1 ∈ D2_0), (H.induce (D2_0 : Set W)).Reachable ⟨u1.1, h1⟩ ⟨u2.1, h2⟩ := by
        intro u1 u2 r hr1 h1 h2
        induction r with
        | nil => exact Reachable.refl _
        | @cons x1 y1 _ hxy1 r' ih =>
          have hry1 : H1.Reachable ⟨w2, hw2_c1⟩ y1 := hr1.trans (Adj.reachable hxy1)
          have hy1 : y1.1 ∈ D2_0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y1.2, hry1⟩
          exact (Adj.reachable (G := H.induce (D2_0 : Set W)) (u := ⟨x1.1, h1⟩) (v := ⟨y1.1, hy1⟩) hxy1).trans (ih hry1 hy1 h2)
      exact hlift pw (Reachable.refl _) hw2_D20 ht
    exact (hto x).symm.trans (hto y)
  have hD20_lt : (insert c1 D2_0).card < Fintype.card W := by
    obtain ⟨u1, hu1D1⟩ := hD1ne
    have hu1_not : u1 ∉ insert c1 D2_0 := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨fun h => hc1D1 (h ▸ hu1D1), fun h => ?_⟩
      exact (Finset.mem_sdiff.mp (hD20_sub h)).2 (Finset.mem_insert_of_mem hu1D1)
    calc (insert c1 D2_0).card < (insert u1 (insert c1 D2_0)).card := by rw [Finset.card_insert_of_notMem hu1_not]; omega
      _ ≤ (Finset.univ : Finset W).card := Finset.card_le_card (fun _ _ => Finset.mem_univ _)
      _ = Fintype.card W := Finset.card_univ
  obtain ⟨c2, D2, hD2ne, hD2Allow, hc2D2, _, hD2conn, hD2adj, hD2blk⟩ :=
    hmin_is_block Allow2 ⟨D2_0.card, c1, D2_0, rfl, ⟨w2, hw2_D20⟩, hD20_sub,
      by simp [D2_0], hD20_lt, hD20_conn, hD20_adj⟩
  have hdisj12 : Disjoint D1 D2 := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    exact (Finset.mem_sdiff.mp (hD2Allow hv2)).2 (Finset.mem_insert_of_mem hv1)
  have hc1D2 : c1 ∉ D2 := fun h => (Finset.mem_sdiff.mp (hD2Allow h)).2 (Finset.mem_insert_self c1 D1)
  have hc2D1 : c2 ∉ D1 := by
    intro hc2
    obtain ⟨u0, hu0⟩ := hD2ne
    obtain ⟨p⟩ := hconn u0 c2
    have hexit : ∀ {a b : W} (r : H.Walk a b), b = c2 → a ∈ D2 → ∃ u ∈ D2, H.Adj u c2 := by
      intro a b r hb haD2
      induction r with
      | nil => subst hb; exact False.elim (hc2D2 haD2)
      | @cons a0 b0 _ hab0 r' ih =>
        rcases hD2adj a0 haD2 b0 hab0 with hb0D2 | hb0c2
        · exact ih hb hb0D2
        · exact ⟨a0, haD2, hb0c2 ▸ hab0⟩
    obtain ⟨u, huD2, huc2⟩ := hexit p rfl hu0
    rcases hD1adj c2 hc2 u huc2.symm with huD1 | huc1
    · exact Finset.disjoint_left.mp hdisj12 huD1 huD2
    · exact hc1D2 (huc1 ▸ huD2)
  let R : Finset W := Finset.univ \ (D1 ∪ D2)
  have hc1R : c1 ∈ R := by simp [R, hc1D1, hc1D2]
  have hR_conn : (H.induce (R : Set W)).Connected := by
    have : Nonempty (R : Set W) := ⟨⟨c1, hc1R⟩⟩
    refine Connected.mk ?_
    have hto_c1 : ∀ z : (R : Set W), (H.induce (R : Set W)).Reachable z ⟨c1, hc1R⟩ := by
      intro ⟨z, hz⟩
      obtain ⟨pw⟩ := hconn z c1
      let q := pw.toPath
      have hq_in_R : ∀ v ∈ q.1.support, v ∈ R := by
        intro v hv
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hv12
        obtain ⟨q1, q2, _, _, _, _, hinter, _⟩ := split_path_at q.1 q.2 hv
        have hboth_hit : ∀ (c : W) (D : Finset W), v ∈ D → z ∉ D → c1 ∉ D → c ∉ D →
            (∀ u ∈ D, ∀ w : W, H.Adj u w → w ∈ D ∨ w = c) → False := by
          intro c D hvD hzD hc1D hcD' hDadj'
          have hhit_fwd : ∀ {a b : W} (r : H.Walk a b), a ∈ D → b ∉ D → c ∈ r.support := by
            intro a b r haD hbD
            induction r with
            | nil => exact False.elim (hbD haD)
            | @cons x1 y1 _ hxy1 r' ih =>
              rcases hDadj' x1 haD y1 hxy1 with hy1D | hy1c
              · exact List.mem_cons_of_mem _ (ih hy1D hbD)
              · exact List.mem_cons_of_mem _ (hy1c ▸ Walk.start_mem_support _)
          have hc_q2 : c ∈ q2.support := hhit_fwd q2 hvD hc1D
          have hc_q1 : c ∈ q1.support := by
            have := hhit_fwd q1.reverse hvD hzD
            rwa [Walk.support_reverse, List.mem_reverse] at this
          have hvc : v = c := (hinter c hc_q1 hc_q2).symm
          exact hcD' (hvc ▸ hvD)
        have hz12 : z ∉ D1 ∪ D2 := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hz)).2
        rcases Finset.mem_union.mp hv12 with hv1 | hv2
        · exact hboth_hit c1 D1 hv1 (fun h => hz12 (Finset.mem_union_left _ h)) hc1D1 hc1D1 hD1adj
        · exact hboth_hit c2 D2 hv2 (fun h => hz12 (Finset.mem_union_right _ h)) hc1D2 hc2D2 hD2adj
      have hlift : ∀ {a b : W} (r : H.Walk a b), (∀ v ∈ r.support, v ∈ R) →
          ∀ (haR : a ∈ R) (hbR : b ∈ R), (H.induce (R : Set W)).Reachable ⟨a, haR⟩ ⟨b, hbR⟩ := by
        intro a b r hr haR hbR
        induction r with
        | nil => exact Reachable.refl _
        | @cons x1 y1 _ hxy1 r' ih =>
          have hy1R : y1 ∈ R := hr y1 (List.mem_cons_of_mem _ (Walk.start_mem_support _))
          have hr' : ∀ v ∈ r'.support, v ∈ R := fun v hv => hr v (List.mem_cons_of_mem _ hv)
          exact (Adj.reachable (G := H.induce (R : Set W)) (u := ⟨x1, haR⟩) (v := ⟨y1, hy1R⟩) hxy1).trans (ih hr' hy1R hbR)
      exact hlift q.1 hq_in_R hz hc1R
    intro a b; exact (hto_c1 a).trans (hto_c1 b).symm
  exact ⟨c1, c2, D1, D2, hD1ne, hD2ne, hdisj12, hc1D1, hc1D2, hc2D1, hc2D2,
    hD1conn, hD2conn, hD1adj, hD2adj, hD1blk, hD2blk, hR_conn⟩

set_option maxHeartbeats 800000 in
/-- Eliminating EVERY connected component `H` of `G - V(C)` with `|V(H)| >= 2`. -/
theorem no_component_ge2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h2c : IsTwoConnected G)
    {d L : ℕ} [NeZero L] (hd4 : 4 ≤ d) (hLge : 2 * d ≤ L) (hLle : L ≤ 4 * d - 8) (hLeven : L % 2 = 0)
    (hdeg : ∀ v : V, d ≤ G.degree v)
    (hmax : ∀ L' : ℕ, L < L' → ¬ (cycleGraph L' ⊑ G))
    (hnoodd : ∀ L' : ℕ, 2 * d - 1 ≤ L' → L' % 2 = 1 → ¬ (cycleGraph L' ⊑ G))
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1)))
    (Hset : Finset V) (hH2 : 2 ≤ Hset.card)
    (hHdisj : Disjoint Hset (Finset.univ.image f))
    (hHconn : (G.induce (Hset : Set V)).Connected)
    (hHcomp : ∀ u ∈ Hset, ∀ v : V, G.Adj u v → v ∈ Hset ∨ v ∈ Finset.univ.image f) :
    False := by
  classical
  let C : Finset V := Finset.univ.image f
  let H := G.induce (Hset : Set V)
  let att : V → Finset (Fin L) := fun w => Finset.univ.filter (fun i : Fin L => G.Adj w (f i))
  have hdeg_split : ∀ (w : V) (hw : w ∈ Hset), d ≤ H.degree ⟨w, hw⟩ + (att w).card := by
    intro w hw
    have hdisj_N : Disjoint (G.neighborFinset w ∩ Hset) (G.neighborFinset w ∩ C) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hHdisj
    have hcov : G.neighborFinset w = (G.neighborFinset w ∩ Hset) ∪ (G.neighborFinset w ∩ C) := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      constructor
      · intro huv
        rcases hHcomp w hw v huv with h1 | h2
        · exact Or.inl ⟨huv, h1⟩
        · exact Or.inr ⟨huv, h2⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hcard_H : (G.neighborFinset w ∩ Hset).card = H.degree ⟨w, hw⟩ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_inter.mp hv).2⟩) ?_ ?_ ?_
      · intro v hv
        exact (SimpleGraph.mem_neighborFinset H ⟨w, hw⟩ ⟨v, (Finset.mem_inter.mp hv).2⟩).mpr
          ((SimpleGraph.mem_neighborFinset G w v).mp (Finset.mem_inter.mp hv).1)
      · intro v1 _ v2 _ h; exact congrArg Subtype.val h
      · intro ⟨v, hvH⟩ hv
        refine ⟨v, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w v).mpr ((SimpleGraph.mem_neighborFinset H ⟨w, hw⟩ ⟨v, hvH⟩).mp hv), hvH⟩, rfl⟩
    have hcard_C : (G.neighborFinset w ∩ C).card = (att w).card := by
      have himg : (att w).image f = G.neighborFinset w ∩ C := by
        ext v
        simp only [Finset.mem_image, att, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, SimpleGraph.mem_neighborFinset, C]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨hi, ⟨i, rfl⟩⟩
        · rintro ⟨hwv, i, rfl⟩; exact ⟨i, hwv, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hfinj]
    have hdw := hdeg w
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hcov, Finset.card_union_of_disjoint hdisj_N, hcard_H, hcard_C] at hdw
    exact hdw
  have hCpath : ∀ {w1 w2 : (Hset : Set V)} (p : H.Walk w1 w2), p.IsPath →
      ∀ {a b : Fin L}, a ≠ b → a ∈ att w1.1 → b ∈ att w2.1 →
      ∃ q : G.Walk (f a) (f b), q.length = p.length + 2 ∧ q.IsPath ∧
        (∀ v ∈ q.support, v ∈ C → v = f a ∨ v = f b) := by
    intro w1 w2 p hp a b hab ha hb
    have hfa : G.Adj (f a) w1.1 := ((Finset.mem_filter.mp ha).2).symm
    have hfb : G.Adj w2.1 (f b) := (Finset.mem_filter.mp hb).2
    let pl : G.Walk w1.1 w2.1 := liftWalk p
    have hpl_path : pl.IsPath := liftWalk_isPath hp
    have hpl_notC : ∀ v ∈ pl.support, v ∉ C := fun v hv hvC =>
      Finset.disjoint_left.mp hHdisj (liftWalk_mem_support p hv) hvC
    have h1_path : (Walk.cons hfa pl).IsPath := by
      rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      exact ⟨fun h => hpl_notC (f a) h (Finset.mem_image_of_mem f (Finset.mem_univ a)), hpl_path.support_nodup⟩
    let q : G.Walk (f a) (f b) := (Walk.cons hfa pl).append (Walk.cons hfb Walk.nil)
    have hq_path : q.IsPath := by
      apply concat_paths_meeting_at_end (Walk.cons hfa pl) (Walk.cons hfb Walk.nil) h1_path
        (by rw [Walk.isPath_def]; simp; exact G.ne_of_adj hfb)
      intro v hv1 hv2
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv1 hv2
      rcases hv2 with rfl | rfl
      · rfl
      · rcases hv1 with hba | hvp
        · exact False.elim (hab (hfinj hba.symm))
        · exact False.elim (hpl_notC (f b) hvp (Finset.mem_image_of_mem f (Finset.mem_univ b)))
    refine ⟨q, by simp [q, pl, Walk.length_append, liftWalk_length], hq_path, ?_⟩
    intro v hv hvC
    simp only [q, Walk.support_append, Walk.support_cons, Walk.support_nil, List.mem_append, List.mem_cons,
      List.tail_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (rfl | hvp) | rfl
    · exact Or.inl rfl
    · exact False.elim (hpl_notC v hvp hvC)
    · exact Or.inr rfl
  have hatt_dist2 : ∀ (w : (Hset : Set V)), ∀ a ∈ att w.1, ∀ b ∈ att w.1, a ≠ b → 2 ≤ cycDist L a b := by
    intro w a ha b hb hab
    obtain ⟨q, hql, hqp, hqint⟩ := hCpath (Walk.nil : H.Walk w w) Walk.IsPath.nil hab ha hb
    have := c_path_long_gap (by omega) hmax f hfinj hfadj hab q hqp hqint
    simp at hql; omega
  have hpath_gap : ∀ {w1 w2 : (Hset : Set V)} {l : ℕ}, HasPath H w1 w2 l →
      ∀ {a b : Fin L}, a ≠ b → a ∈ att w1.1 → b ∈ att w2.1 → l + 2 ≤ cycDist L a b := by
    intro w1 w2 l ⟨p, hp, hlen⟩ a b hab ha hb
    obtain ⟨q, hql, hqp, hqint⟩ := hCpath p hp hab ha hb
    have := c_path_long_gap (by omega) hmax f hfinj hfadj hab q hqp hqint
    omega
  have hboth_gap : ∀ {w1 w2 : (Hset : Set V)} {l0 l1 : ℕ},
      l0 % 2 = 0 → l1 % 2 = 1 → HasPath H w1 w2 l0 → HasPath H w1 w2 l1 →
      ∀ {a b : Fin L}, a ≠ b → a ∈ att w1.1 → b ∈ att w2.1 →
      L - 2 * d + 7 + l0 + l1 ≤ 2 * cycDist L a b ∧ L - 2 * d + 5 + min l0 l1 ≤ cycDist L a b := by
    intro w1 w2 l0 l1 hl0 hl1 ⟨p0, hp0, hlen0⟩ ⟨p1, hp1, hlen1⟩ a b hab ha hb
    obtain ⟨q0, hq0l, hq0p, hq0int⟩ := hCpath p0 hp0 hab ha hb
    obtain ⟨q1, hq1l, hq1p, hq1int⟩ := hCpath p1 hp1 hab ha hb
    have hg0 := c_path_long_gap (by omega) hmax f hfinj hfadj hab q0 hq0p hq0int
    have hg1 := c_path_long_gap (by omega) hmax f hfinj hfadj hab q1 hq1p hq1int
    by_cases hpar0 : ((b.val + L - a.val) % L + q0.length) % 2 = 1
    · have hb0 := (bad_C_path_bounds (by omega) hLge hLeven hnoodd f hfinj hfadj hab q0 hq0p hq0int hpar0).2.2.2.2
      omega
    · have hpar1 : ((b.val + L - a.val) % L + q1.length) % 2 = 1 := by omega
      have hb1 := (bad_C_path_bounds (by omega) hLge hLeven hnoodd f hfinj hfadj hab q1 hq1p hq1int hpar1).2.2.2.2
      omega
  have hodd_inter_gap : ∀ {w1 w2 : (Hset : Set V)} {l1 : ℕ},
      1 ≤ l1 → l1 % 2 = 1 → HasPath H w1 w2 l1 →
      ∀ a ∈ att w1.1 ∩ att w2.1, ∀ b ∈ att w1.1 ∩ att w2.1, a ≠ b →
      L - 2 * d + 5 ≤ cycDist L a b := by
    intro w1 w2 l1 hl1pos hl1odd ⟨p1, hp1, hlen1⟩ a ha b hb hab
    have ha1 := (Finset.mem_inter.mp ha).1
    have hb1 := (Finset.mem_inter.mp hb).1
    have hb2 := (Finset.mem_inter.mp hb).2
    obtain ⟨q0, hq0l, hq0p, hq0int⟩ := hCpath (Walk.nil : H.Walk w1 w1) Walk.IsPath.nil hab ha1 hb1
    obtain ⟨q1, hq1l, hq1p, hq1int⟩ := hCpath p1 hp1 hab ha1 hb2
    simp at hq0l
    by_cases hpar0 : ((b.val + L - a.val) % L + q0.length) % 2 = 1
    · have hb0 := (bad_C_path_bounds (by omega) hLge hLeven hnoodd f hfinj hfadj hab q0 hq0p hq0int hpar0).2.2.2.2
      omega
    · have hpar1 : ((b.val + L - a.val) % L + q1.length) % 2 = 1 := by omega
      have hb1' := (bad_C_path_bounds (by omega) hLge hLeven hnoodd f hfinj hfadj hab q1 hq1p hq1int hpar1).2.2.2.2
      omega
  have hC_ne : C.Nonempty := ⟨f 0, Finset.mem_image_of_mem f (Finset.mem_univ 0)⟩
  have hatt_from_sub : ∀ (X : Finset V) (c : V), X ⊆ Hset → X.Nonempty → c ∉ X → c ∉ C →
      (∀ u ∈ X, ∀ v : V, G.Adj u v → v ∈ X ∨ v = c ∨ v ∈ C) →
      ∃ w ∈ X, (att w).Nonempty := by
    intro X c hXH ⟨u0, hu0⟩ hcX hcC hXadj
    obtain ⟨v0, hv0C⟩ := hC_ne
    have hu0c : u0 ≠ c := fun h => hcX (h ▸ hu0)
    have hv0c : v0 ≠ c := fun h => hcC (h ▸ hv0C)
    obtain ⟨pw⟩ := h2c.2 c ⟨u0, hu0c⟩ ⟨v0, hv0c⟩
    have hexit : ∀ {a b : {v : V | v ≠ c}} (r : (G.induce {v : V | v ≠ c}).Walk a b),
        a.1 ∈ X → b.1 ∈ C → ∃ w ∈ X, (att w).Nonempty := by
      intro a b r haX hbC
      induction r with
      | nil => exact False.elim (Finset.disjoint_left.mp hHdisj (hXH haX) hbC)
      | @cons a0 b0 _ hab0 r' ih =>
        rcases hXadj a0.1 haX b0.1 hab0 with hb0X | hb0c | hb0C
        · exact ih hb0X hbC
        · exact False.elim (b0.2 hb0c)
        · obtain ⟨i, _, hieq⟩ := Finset.mem_image.mp hb0C
          exact ⟨a0.1, haX, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hieq ▸ hab0⟩⟩⟩
    exact hexit pw hu0 hv0C
  have hH_att_ne : ∀ a : Fin L, ∃ w ∈ Hset, ∃ b ∈ att w, b ≠ a := by
    intro a
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < Hset.card)
    have hu0a : u0 ≠ f a := fun h => Finset.disjoint_left.mp hHdisj hu0 (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ a))
    have h1a : a + 1 ≠ a := by
      intro heq
      have h1v : (1 : Fin L).val = 1 := by show 1 % L = 1; exact Nat.mod_eq_of_lt (by omega)
      have hv := congrArg Fin.val heq
      rw [Fin.val_add, h1v] at hv
      have := a.isLt; by_cases h : a.val + 1 < L
      · rw [Nat.mod_eq_of_lt h] at hv; omega
      · have haL : a.val = L - 1 := by omega
        rw [haL, show L - 1 + 1 = L by omega, Nat.mod_self] at hv; omega
    have hf1a : f (a + 1) ≠ f a := fun h => h1a (hfinj h)
    obtain ⟨pw⟩ := h2c.2 (f a) ⟨u0, hu0a⟩ ⟨f (a + 1), hf1a⟩
    have hexit : ∀ {x y : {v : V | v ≠ f a}} (r : (G.induce {v : V | v ≠ f a}).Walk x y),
        x.1 ∈ Hset → y.1 ∈ C → ∃ w ∈ Hset, ∃ b ∈ att w, b ≠ a := by
      intro x y r hxH hyC
      induction r with
      | nil => exact False.elim (Finset.disjoint_left.mp hHdisj hxH hyC)
      | @cons x0 y0 _ hxy0 r' ih =>
        rcases hHcomp x0.1 hxH y0.1 hxy0 with hy0H | hy0C
        · exact ih hy0H hyC
        · obtain ⟨b, _, hbeq⟩ := Finset.mem_image.mp hy0C
          refine ⟨x0.1, hxH, b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbeq ▸ hxy0⟩, ?_⟩
          intro hba; exact y0.2 (hbeq.symm.trans (congrArg f hba))
    exact hexit pw hu0 (Finset.mem_image_of_mem f (Finset.mem_univ _))
  -- Universal non-bipartite 2-connected block killer (handles BOTH `B = Hset` and cut-end-blocks!)
  have hkill_nonbip_block : ∀ (B : Finset V) (hBH : B ⊆ Hset)
      (hB2c : IsTwoConnected (G.induce (B : Set V)))
      (hBnb : ¬ (G.induce (B : Set V)).IsBipartite)
      (w1 w2 : (B : Set V)) (hw12 : w1 ≠ w2)
      (A : Finset (Fin L)) (hAne : A.Nonempty) (hB'ne : (att w2.1).Nonempty)
      (hU2 : 2 ≤ (A ∪ att w2.1).card)
      (hAA : ∀ a1 ∈ A, ∀ a2 ∈ A, a1 ≠ a2 → 2 ≤ cycDist L a1 a2)
      (hA_path : ∀ a ∈ A, ∃ (u : (Hset : Set V)) (q : H.Walk u ⟨w1.1, hBH w1.2⟩),
        a ∈ att u.1 ∧ q.IsPath ∧ (∀ v ∈ q.support, v.1 ∈ B → v.1 = w1.1))
      (hBclosed : ∀ w : (B : Set V), w ≠ w1 → w ≠ w2 → ∀ v : V, G.Adj w.1 v → v ∈ B ∨ v ∈ C)
      (m : ℕ) (hm_le_U : m ≤ (A ∪ att w2.1).card)
      (hm_bound : ∀ w : (B : Set V), w ≠ w1 → w ≠ w2 → (att w.1).card ≤ m),
      False := by
    intro B hBH hB2c hBnb w1 w2 hw12 A hAne hB'ne hU2 hAA hA_path hBclosed m hm_le_U hm_bound
    let HB := G.induce (B : Set V)
    have hpair_gap : ∀ {l0 l1 : ℕ}, l0 % 2 = 0 → l1 % 2 = 1 →
        HasPath HB w1 w2 l0 → HasPath HB w1 w2 l1 →
        ∀ a ∈ A, ∀ b ∈ att w2.1, a ≠ b →
        L - 2 * d + 7 + l0 + l1 ≤ 2 * cycDist L a b ∧ L - 2 * d + 5 + min l0 l1 ≤ cycDist L a b := by
      intro l0 l1 hl0 hl1 ⟨p0, hp0, hlen0⟩ ⟨p1, hp1, hlen1⟩ a ha b hb hab
      obtain ⟨u, qu, hau, hqu_path, hqu_int⟩ := hA_path a ha
      have hliftB : ∀ {x y : (B : Set V)} (p : HB.Walk x y), p.IsPath →
          ∃ pH : H.Walk ⟨x.1, hBH x.2⟩ ⟨y.1, hBH y.2⟩,
            pH.length = p.length ∧ pH.IsPath ∧ (∀ v ∈ pH.support, v.1 ∈ B) := by
        intro x y p hp
        let emb : HB ↪g H := ⟨⟨fun t => ⟨t.1, hBH t.2⟩, fun _ _ h => Subtype.ext (congrArg (Subtype.val : ↥(Hset : Set V) → V) h)⟩, by intro _ _; rfl⟩
        refine ⟨p.map emb.toHom, Walk.length_map _ _, ?_, ?_⟩
        · rw [Walk.isPath_def, Walk.support_map]; exact hp.support_nodup.map emb.injective
        · intro v hv; rw [Walk.support_map, List.mem_map] at hv
          obtain ⟨t, _, rfl⟩ := hv; exact t.2
      obtain ⟨p0H, hp0Hl, hp0Hp, hp0HB⟩ := hliftB p0 hp0
      obtain ⟨p1H, hp1Hl, hp1Hp, hp1HB⟩ := hliftB p1 hp1
      have hcat0 : (qu.append p0H).IsPath := by
        apply concat_paths_meeting_at_end qu p0H hqu_path hp0Hp
        intro v hvq hvp; exact Subtype.ext (hqu_int v hvq (hp0HB v hvp))
      have hcat1 : (qu.append p1H).IsPath := by
        apply concat_paths_meeting_at_end qu p1H hqu_path hp1Hp
        intro v hvq hvp; exact Subtype.ext (hqu_int v hvq (hp1HB v hvp))
      have hlen_c0 : (qu.append p0H).length = qu.length + l0 := by rw [Walk.length_append, hp0Hl, hlen0]
      have hlen_c1 : (qu.append p1H).length = qu.length + l1 := by rw [Walk.length_append, hp1Hl, hlen1]
      by_cases hqpar : qu.length % 2 = 0
      · have hg := hboth_gap (by omega : (qu.length + l0) % 2 = 0) (by omega : (qu.length + l1) % 2 = 1)
          ⟨qu.append p0H, hcat0, hlen_c0⟩ ⟨qu.append p1H, hcat1, hlen_c1⟩ hab hau hb
        omega
      · have hg := hboth_gap (by omega : (qu.length + l1) % 2 = 0) (by omega : (qu.length + l0) % 2 = 1)
          ⟨qu.append p1H, hcat1, hlen_c1⟩ ⟨qu.append p0H, hcat0, hlen_c0⟩ hab hau hb
        omega
    have hdeg_HB : ∀ w : (B : Set V), w ≠ w1 → w ≠ w2 → d - m ≤ HB.degree w := by
      intro w hw1 hw2
      have h1 := hdeg_split w.1 (hBH w.2)
      have h2 := hm_bound w hw1 hw2
      have hdeg_eq : HB.degree w = H.degree ⟨w.1, hBH w.2⟩ := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun v hv => ⟨v.1, hBH v.2⟩) ?_ ?_ ?_
        · intro v hv; simp only [SimpleGraph.mem_neighborFinset] at hv ⊢; exact hv
        · intro v1 _ v2 _ h; exact Subtype.ext (congrArg (Subtype.val : ↥(Hset : Set V) → V) h)
        · intro ⟨v, hvH⟩ hv
          have hadj : G.Adj w.1 v := (SimpleGraph.mem_neighborFinset H ⟨w.1, hBH w.2⟩ ⟨v, hvH⟩).mp hv
          have hvB : v ∈ B := (hBclosed w hw1 hw2 v hadj).resolve_right (fun hvC => Finset.disjoint_left.mp hHdisj hvH hvC)
          exact ⟨⟨v, hvB⟩, (SimpleGraph.mem_neighborFinset HB w ⟨v, hvB⟩).mpr hadj, rfl⟩
      omega
    by_cases hm_small : m ≤ d - 2
    · have hres := voss_sum (d - m) (by omega) B.card HB (Fintype.card_coe B)
        (by rw [← Fintype.card_coe]; exact hB2c.1) w1 w2 hw12
        (isTwoConnected_mono (le_addEdge HB w1 w2) hB2c) hdeg_HB
      have hsum_ex : ∃ l0 l1 : ℕ, l0 % 2 = 0 ∧ l1 % 2 = 1 ∧ 2 * (d - m) - 1 ≤ l0 + l1 ∧
          HasPath HB w1 w2 l0 ∧ HasPath HB w1 w2 l1 := by
        rcases hres with hbip | ⟨LO, hLOge, hLOodd, hLOcyc⟩ | hsum
        · exact False.elim (hBnb hbip)
        · have hLO3 : 3 ≤ LO := by omega
          have : NeZero LO := ⟨by omega⟩
          obtain ⟨g, hginj, hgadj⟩ := exists_fin_adj_of_cycleGraph hLO3 hLOcyc
          obtain ⟨l0, l1, hl0, hl1, hsum, hp0, hp1⟩ :=
            exists_both_parity_paths_of_odd_cycle HB hB2c hLO3 hLOodd g hginj hgadj w1 w2 hw12
          exact ⟨l0, l1, hl0, hl1, by omega, hp0, hp1⟩
        · exact hsum
      obtain ⟨l0, l1, hl0, hl1, hsum, hp0, hp1⟩ := hsum_ex
      have hcross : ∀ a ∈ A, ∀ b ∈ att w2.1, a ≠ b → L / 2 - m + 3 ≤ cycDist L a b := by
        intro a ha b hb hab
        have h1 := (hpair_gap hl0 hl1 hp0 hp1 a ha b hb hab).1
        omega
      obtain ⟨hF2, hbound⟩ := circle_gap_bound (by omega) (by omega : 2 ≤ L / 2 - m + 3) A (att w2.1)
        hAne hB'ne hU2 hAA (hatt_dist2 ⟨w2.1, hBH w2.2⟩) hcross
      have hmul : (L / 2 - m + 3 - 2) * 2 ≤ (L / 2 - m + 3 - 2) *
          ((A ∩ att w2.1).card + (if (A \ att w2.1).Nonempty then 1 else 0) + (if (att w2.1 \ A).Nonempty then 1 else 0)) :=
        Nat.mul_le_mul_left _ hF2
      omega
    · obtain ⟨l0, l1, hl0, hl1, hl02, hl11, hp0, hp1⟩ := exists_both_parity_paths HB hB2c hBnb w1 w2 hw12
      have hcross : ∀ a ∈ A, ∀ b ∈ att w2.1, a ≠ b → L - 2 * d + 6 ≤ cycDist L a b := by
        intro a ha b hb hab
        have h1 := (hpair_gap hl0 hl1 hp0 hp1 a ha b hb hab).2
        omega
      obtain ⟨hF2, hbound⟩ := circle_gap_bound (by omega) (by omega : 2 ≤ L - 2 * d + 6) A (att w2.1)
        hAne hB'ne hU2 hAA (hatt_dist2 ⟨w2.1, hBH w2.2⟩) hcross
      have hmul : (L - 2 * d + 6 - 2) * 2 ≤ (L - 2 * d + 6 - 2) *
          ((A ∩ att w2.1).card + (if (A \ att w2.1).Nonempty then 1 else 0) + (if (att w2.1 \ A).Nonempty then 1 else 0)) :=
        Nat.mul_le_mul_left _ hF2
      omega
  -- Split on `|Hset| = 2`, `IsTwoConnected H`, or `¬ IsTwoConnected H`!
  by_cases hH_eq2 : Hset.card = 2
  · -- Case 1: `H = K_2 = {w1, w2}`
    obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by omega : 0 < Hset.card)
    have hlt : ({w1} : Finset V).card < Hset.card := by rw [Finset.card_singleton]; omega
    obtain ⟨w2, hw2, hw2ne⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hw12 : w1 ≠ w2 := fun h => hw2ne (Finset.mem_singleton.mpr h.symm)
    have hHeq : ({w1, w2} : Finset V) = Hset :=
      Finset.eq_of_subset_of_card_le (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption)
        (by rw [Finset.card_pair hw12, hH_eq2])
    have hadj12 : H.Adj ⟨w1, hw1⟩ ⟨w2, hw2⟩ := by
      obtain ⟨p⟩ := hHconn ⟨w1, hw1⟩ ⟨w2, hw2⟩
      cases p with
      | nil => exact False.elim (hw12 rfl)
      | @cons _ u _ hwu _ =>
        have hu : u.1 ∈ ({w1, w2} : Finset V) := hHeq.symm ▸ (Finset.mem_coe.mp u.2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with h1 | h2
        · have hhwu : G.Adj w1 u.1 := hwu
          rw [h1] at hhwu; exact False.elim (G.loopless.irrefl w1 hhwu)
        · change G.Adj w1 w2; rw [← h2]; exact hwu
    have hdeg1_le : H.degree ⟨w1, hw1⟩ ≤ 1 := by
      have hsub : H.neighborFinset ⟨w1, hw1⟩ ⊆ {⟨w2, hw2⟩} := by
        intro u hu
        have hu' : u.1 ∈ ({w1, w2} : Finset V) := hHeq.symm ▸ (Finset.mem_coe.mp u.2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
        rcases hu' with h1 | h2
        · have hadj : G.Adj w1 u.1 := (SimpleGraph.mem_neighborFinset H ⟨w1, hw1⟩ u).mp hu
          rw [h1] at hadj; exact False.elim (G.loopless.irrefl w1 hadj)
        · exact Finset.mem_singleton.mpr (Subtype.ext h2)
      calc H.degree ⟨w1, hw1⟩ = (H.neighborFinset ⟨w1, hw1⟩).card := (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
        _ ≤ ({⟨w2, hw2⟩} : Finset (Hset : Set V)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
    have hdeg2_le : H.degree ⟨w2, hw2⟩ ≤ 1 := by
      have hsub : H.neighborFinset ⟨w2, hw2⟩ ⊆ {⟨w1, hw1⟩} := by
        intro u hu
        have hu' : u.1 ∈ ({w1, w2} : Finset V) := hHeq.symm ▸ (Finset.mem_coe.mp u.2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
        rcases hu' with h1 | h2
        · exact Finset.mem_singleton.mpr (Subtype.ext h1)
        · have hadj : G.Adj w2 u.1 := (SimpleGraph.mem_neighborFinset H ⟨w2, hw2⟩ u).mp hu
          rw [h2] at hadj; exact False.elim (G.loopless.irrefl w2 hadj)
      calc H.degree ⟨w2, hw2⟩ = (H.neighborFinset ⟨w2, hw2⟩).card := (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
        _ ≤ ({⟨w1, hw1⟩} : Finset (Hset : Set V)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
    have hA : d - 1 ≤ (att w1).card := by have := hdeg_split w1 hw1; omega
    have hB : d - 1 ≤ (att w2).card := by have := hdeg_split w2 hw2; omega
    have hp1 : HasPath H ⟨w1, hw1⟩ ⟨w2, hw2⟩ 1 :=
      ⟨Walk.cons hadj12 Walk.nil, by rw [Walk.isPath_def]; simp; exact hw12, rfl⟩
    exact kill_large_pair_with_parity hd4 hLge hLle (att w1) (att w2) hA hB
      (hatt_dist2 ⟨w1, hw1⟩) (hatt_dist2 ⟨w2, hw2⟩)
      (fun a ha b hb hab => hpath_gap hp1 hab ha hb)
      (hodd_inter_gap (by omega) (by omega) hp1)
  · have hH3 : 3 ≤ Hset.card := by omega
    by_cases hH2c : IsTwoConnected H
    · -- Case 2: `H` itself is 2-connected (`|Hset| >= 3`)!
      by_cases hHbip : H.IsBipartite
      · -- Case 2B: `H` is 2-connected BIPARTITE!
        obtain ⟨col, hcol⟩ := (isBipartite_iff_bool_coloring H).mp hHbip
        let XH : Finset (Hset : Set V) := Finset.univ.filter (fun u => col u = false)
        let YH : Finset (Hset : Set V) := Finset.univ.filter (fun u => col u = true)
        have hXH2 : 2 ≤ XH.card := by
          obtain ⟨u0, _⟩ := Finset.card_pos.mp (by simpa [Fintype.card_coe] using (by omega : 0 < Hset.card) : 0 < (Finset.univ : Finset (Hset : Set V)).card)
          have hu_deg := two_le_degree_of_isTwoConnected H hH2c u0
          cases hc0 : col u0
          · obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega : 0 < (H.neighborFinset u0).card)
            have hv0_adj : H.Adj u0 v0 := (SimpleGraph.mem_neighborFinset H u0 v0).mp hv0
            have hv0_col : col v0 = true := by
              have hne := hcol u0 v0 hv0_adj; rw [hc0] at hne
              cases h : col v0
              · exact False.elim (hne h.symm)
              · rfl
            have hsub : H.neighborFinset v0 ⊆ XH := by
              intro t ht; simp only [XH, Finset.mem_filter, Finset.mem_univ, true_and]
              have hne := hcol v0 t ((SimpleGraph.mem_neighborFinset H v0 t).mp ht); rw [hv0_col] at hne
              cases h : col t
              · rfl
              · exact False.elim (hne h.symm)
            have := Finset.card_le_card hsub; rw [SimpleGraph.card_neighborFinset_eq_degree] at this
            exact (two_le_degree_of_isTwoConnected H hH2c v0).trans this
          · have hsub : H.neighborFinset u0 ⊆ XH := by
              intro t ht; simp only [XH, Finset.mem_filter, Finset.mem_univ, true_and]
              have hne := hcol u0 t ((SimpleGraph.mem_neighborFinset H u0 t).mp ht); rw [hc0] at hne
              cases h : col t
              · rfl
              · exact False.elim (hne h.symm)
            have := Finset.card_le_card hsub; rw [SimpleGraph.card_neighborFinset_eq_degree] at this
            exact hu_deg.trans this
        have hYH2 : 2 ≤ YH.card := by
          obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < XH.card)
          have hx0c : col x0 = false := (Finset.mem_filter.mp hx0).2
          have hsub : H.neighborFinset x0 ⊆ YH := by
            intro t ht; simp only [YH, Finset.mem_filter, Finset.mem_univ, true_and]
            have hne := hcol x0 t ((SimpleGraph.mem_neighborFinset H x0 t).mp ht); rw [hx0c] at hne
            cases h : col t
            · exact False.elim (hne h.symm)
            · rfl
          have := Finset.card_le_card hsub; rw [SimpleGraph.card_neighborFinset_eq_degree] at this
          exact (two_le_degree_of_isTwoConnected H hH2c x0).trans this
        have hkill_opp : ∀ (w1 w2 : (Hset : Set V)), col w1 ≠ col w2 →
            (att w1.1).Nonempty → (att w2.1).Nonempty → 2 ≤ (att w1.1 ∪ att w2.1).card →
            ∀ (m : ℕ), m ≤ (att w1.1).card → m ≤ (att w2.1).card →
            (∀ w : (Hset : Set V), w ≠ w1 → w ≠ w2 → (att w.1).card ≤ m) → False := by
          intro w1 w2 hcol12 hA_ne hB_ne hU2 m hmA hmB hm_all
          have hw12 : w1 ≠ w2 := fun h => hcol12 (congrArg col h)
          by_cases hm_big : d - 1 ≤ m
          · obtain ⟨pw⟩ := hHconn w1 w2
            let p := pw.toPath
            have hp_pos : 1 ≤ p.1.length := by
              cases h : p.1 with | nil => exact False.elim (hw12 rfl) | cons _ _ => simp
            have hp_odd : p.1.length % 2 = 1 := by
              by_contra hev
              exact hcol12 ((walk_color_parity col hcol p.1).mpr (by omega))
            have hp1 : HasPath H w1 w2 p.1.length := ⟨p.1, p.2, rfl⟩
            exact kill_large_pair_with_parity hd4 hLge hLle (att w1.1) (att w2.1) (by omega) (by omega)
              (hatt_dist2 w1) (hatt_dist2 w2)
              (fun a ha b hb hab => by have := hpath_gap hp1 hab ha hb; omega)
              (hodd_inter_gap hp_pos hp_odd hp1)
          · obtain ⟨q, hqge, hpq⟩ := bip_xy_path_asym Hset.card H col hcol (Fintype.card_coe Hset) hH3 w1 w2 hw12
              (isTwoConnected_mono (le_addEdge H w1 w2) hH2c) (d - m) (d - m) (by omega) (by omega)
              (fun w hw1 hw2 => by simp only [ite_self]; have h1 := hdeg_split w.1 w.2; change d ≤ H.degree w + (att w.1).card at h1; have h2 := hm_all w hw1 hw2; omega)
            have hq_ge' : 2 * (d - m) - 1 ≤ q := by
              unfold bipTarget at hqge
              cases h1 : col w1 <;> cases h2 : col w2 <;>
                (try exact False.elim (hcol12 (h1.trans h2.symm))) <;>
                (rw [h1, h2] at hqge; simp at hqge; omega)
            have hcross : ∀ a ∈ att w1.1, ∀ b ∈ att w2.1, a ≠ b → 2 * (d - m) + 1 ≤ cycDist L a b := by
              intro a ha b hb hab; have := hpath_gap hpq hab ha hb; omega
            by_cases hm0 : m = 0
            · obtain ⟨a, ha⟩ := hA_ne
              have hex_b : ∃ b ∈ att w2.1, a ≠ b := by
                by_contra hno; push Not at hno
                have hsub : att w2.1 ⊆ {a} := fun b hb => Finset.mem_singleton.mpr (hno b hb).symm
                have hlt : ({a} : Finset (Fin L)).card < (att w1.1 ∪ att w2.1).card := by rw [Finset.card_singleton]; omega
                obtain ⟨c, hcU, hca⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
                have hca' : c ≠ a := fun h => hca (Finset.mem_singleton.mpr h)
                rcases Finset.mem_union.mp hcU with hc1 | hc2
                · obtain ⟨b0, hb0⟩ := hB_ne
                  have hb0a : b0 = a := Finset.mem_singleton.mp (hsub hb0)
                  have hd := hcross c hc1 b0 hb0 (by rw [hb0a]; exact hca')
                  unfold cycDist at hd; dsimp only at hd; omega
                · exact hca (hsub hc2)
              obtain ⟨b, hb, hab⟩ := hex_b
              have hd := hcross a ha b hb hab
              unfold cycDist at hd; dsimp only at hd; omega
            · obtain ⟨hF2, hbound⟩ := circle_gap_bound (by omega) (by omega : 2 ≤ 2 * (d - m) + 1)
                (att w1.1) (att w2.1) hA_ne hB_ne hU2 (hatt_dist2 w1) (hatt_dist2 w2) hcross
              have hu := Finset.card_union_add_card_inter (att w1.1) (att w2.1)
              set c := (att w1.1 ∩ att w2.1).card
              by_cases hc2 : 2 ≤ c
              · have hmul : (2 * (d - m) + 1 - 2) * c ≤ (2 * (d - m) + 1 - 2) *
                    (c + (if (att w1.1 \ att w2.1).Nonempty then 1 else 0) + (if (att w2.1 \ att w1.1).Nonempty then 1 else 0)) :=
                  Nat.mul_le_mul_left _ (by omega)
                have hge2 : (2 * (d - m) - 3) * 2 ≤ (2 * (d - m) - 3) * c := Nat.mul_le_mul_left _ hc2
                have hsplit : 2 * c + (2 * (d - m) - 3) * c = (2 * (d - m) + 1 - 2) * c := by
                  rw [← Nat.add_mul]; congr 1; omega
                omega
              · by_cases hc0 : c = 0
                · have hmul : (2 * (d - m) + 1 - 2) * 2 ≤ (2 * (d - m) + 1 - 2) *
                      (c + (if (att w1.1 \ att w2.1).Nonempty then 1 else 0) + (if (att w2.1 \ att w1.1).Nonempty then 1 else 0)) :=
                    Nat.mul_le_mul_left _ hF2
                  omega
                · by_cases hm1 : m = 1
                  · have hmul : (2 * (d - m) + 1 - 2) * 2 ≤ (2 * (d - m) + 1 - 2) *
                        (c + (if (att w1.1 \ att w2.1).Nonempty then 1 else 0) + (if (att w2.1 \ att w1.1).Nonempty then 1 else 0)) :=
                      Nat.mul_le_mul_left _ hF2
                    omega
                  · have h1 : (att w1.1 \ att w2.1).Nonempty := by
                      have := Finset.card_sdiff_add_card_inter (att w1.1) (att w2.1); exact Finset.card_pos.mp (by omega)
                    have h2 : (att w2.1 \ att w1.1).Nonempty := by
                      have := Finset.card_sdiff_add_card_inter (att w2.1) (att w1.1)
                      rw [Finset.inter_comm] at this; exact Finset.card_pos.mp (by omega)
                    have hc1 : c = 1 := by omega
                    simp only [h1, h2, ↓reduceIte] at hbound
                    change 2 * (att w1.1 ∪ att w2.1).card + (2 * (d - m) + 1 - 2) * (c + 1 + 1) ≤ L at hbound
                    rw [hc1] at hbound; omega
        have hkill_same : ∀ (cside : Bool) (w1 w2 : (Hset : Set V)),
            col w1 = cside → col w2 = cside → w1 ≠ w2 →
            (att w1.1).Nonempty → (att w2.1).Nonempty → 2 ≤ (att w1.1 ∪ att w2.1).card →
            ∀ (m : ℕ), 1 ≤ m → m ≤ (att w1.1).card → m ≤ (att w2.1).card →
            (∀ w : (Hset : Set V), col w = cside → w ≠ w1 → w ≠ w2 → (att w.1).card ≤ m) →
            (∀ w : (Hset : Set V), col w ≠ cside → (att w.1).card ≤ m - 1) → False := by
          intro cside w1 w2 hc1 hc2 hw12 hA_ne hB_ne hU2 m hm1 hmA hmB hm_same hm_opp
          by_cases hm_big : d ≤ m
          · obtain ⟨pw⟩ := hHconn w1 w2
            let p := pw.toPath
            have hp_pos : 1 ≤ p.1.length := by
              cases h : p.1 with | nil => exact False.elim (hw12 rfl) | cons _ _ => simp
            have hp_even : p.1.length % 2 = 0 := (walk_color_parity col hcol p.1).mp (hc1.trans hc2.symm)
            have hcross : ∀ a ∈ att w1.1, ∀ b ∈ att w2.1, a ≠ b → 4 ≤ cycDist L a b := by
              intro a ha b hb hab; have := hpath_gap ⟨p.1, p.2, rfl⟩ hab ha hb; omega
            obtain ⟨hF2, hbound⟩ := circle_gap_bound (by omega) (by omega : 2 ≤ 4)
              (att w1.1) (att w2.1) hA_ne hB_ne hU2 (hatt_dist2 w1) (hatt_dist2 w2) hcross
            have hu := Finset.card_union_add_card_inter (att w1.1) (att w2.1)
            set c := (att w1.1 ∩ att w2.1).card
            have hmul : (4 - 2) * c ≤ (4 - 2) *
                (c + (if (att w1.1 \ att w2.1).Nonempty then 1 else 0) + (if (att w2.1 \ att w1.1).Nonempty then 1 else 0)) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
          · let d0 := if cside = false then d - m else d - m + 1
            let d1 := if cside = false then d - m + 1 else d - m
            have hdeg_s : ∀ w : (Hset : Set V), w ≠ w1 → w ≠ w2 → (if col w then d1 else d0) ≤ H.degree w := by
              intro w h1 h2
              have hd := hdeg_split w.1 w.2
              change d ≤ H.degree w + (att w.1).card at hd
              by_cases hwc : col w = cside
              · have hm' := hm_same w hwc h1 h2
                dsimp [d0, d1]; rw [hwc]; cases cside <;> simp <;> omega
              · have hm' := hm_opp w hwc
                dsimp [d0, d1]
                cases hcs : cside <;> cases hcw : col w <;>
                  (try exact False.elim (hwc (hcw.trans hcs.symm))) <;>
                  (simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]; omega)
            obtain ⟨q, hqge, hpq⟩ := bip_xy_path_asym Hset.card H col hcol (Fintype.card_coe Hset) hH3 w1 w2 hw12
              (isTwoConnected_mono (le_addEdge H w1 w2) hH2c) d0 d1 (by dsimp [d0]; split_ifs <;> omega)
              (by dsimp [d1]; split_ifs <;> omega) hdeg_s
            have hq_ge' : 2 * (d - m) ≤ q := by
              unfold bipTarget at hqge; dsimp [d0, d1] at hqge
              rw [hc1, hc2] at hqge
              cases cside <;> simp at hqge <;> omega
            have hcross : ∀ a ∈ att w1.1, ∀ b ∈ att w2.1, a ≠ b → 2 * (d - m) + 2 ≤ cycDist L a b := by
              intro a ha b hb hab; have := hpath_gap hpq hab ha hb; omega
            obtain ⟨hF2, hbound⟩ := circle_gap_bound (by omega) (by omega : 2 ≤ 2 * (d - m) + 2)
              (att w1.1) (att w2.1) hA_ne hB_ne hU2 (hatt_dist2 w1) (hatt_dist2 w2) hcross
            have hu := Finset.card_union_add_card_inter (att w1.1) (att w2.1)
            set c := (att w1.1 ∩ att w2.1).card
            by_cases hc2' : 2 ≤ c
            · have hmul : (2 * (d - m) + 2 - 2) * c ≤ (2 * (d - m) + 2 - 2) *
                  (c + (if (att w1.1 \ att w2.1).Nonempty then 1 else 0) + (if (att w2.1 \ att w1.1).Nonempty then 1 else 0)) :=
                Nat.mul_le_mul_left _ (by omega)
              have hge2 : (2 * (d - m) - 2) * 2 ≤ (2 * (d - m) - 2) * c := Nat.mul_le_mul_left _ hc2'
              have hsplit : 2 * c + (2 * (d - m) - 2) * c = (2 * (d - m) + 2 - 2) * c := by
                rw [← Nat.add_mul]; congr 1; omega
              omega
            · by_cases hc0 : c = 0
              · have hmul : (2 * (d - m) + 2 - 2) * 2 ≤ (2 * (d - m) + 2 - 2) *
                    (c + (if (att w1.1 \ att w2.1).Nonempty then 1 else 0) + (if (att w2.1 \ att w1.1).Nonempty then 1 else 0)) :=
                  Nat.mul_le_mul_left _ hF2
                omega
              · by_cases hm1' : m = 1
                · have hmul : (2 * (d - m) + 2 - 2) * 2 ≤ (2 * (d - m) + 2 - 2) *
                      (c + (if (att w1.1 \ att w2.1).Nonempty then 1 else 0) + (if (att w2.1 \ att w1.1).Nonempty then 1 else 0)) :=
                    Nat.mul_le_mul_left _ hF2
                  omega
                · have h1 : (att w1.1 \ att w2.1).Nonempty := by
                    have := Finset.card_sdiff_add_card_inter (att w1.1) (att w2.1); exact Finset.card_pos.mp (by omega)
                  have h2 : (att w2.1 \ att w1.1).Nonempty := by
                    have := Finset.card_sdiff_add_card_inter (att w2.1) (att w1.1)
                    rw [Finset.inter_comm] at this; exact Finset.card_pos.mp (by omega)
                  have hc1 : c = 1 := by omega
                  simp only [h1, h2, ↓reduceIte] at hbound
                  change 2 * (att w1.1 ∪ att w2.1).card + (2 * (d - m) + 2 - 2) * (c + 1 + 1) ≤ L at hbound
                  rw [hc1] at hbound; omega
        obtain ⟨x1, hx1X, hx1max⟩ := Finset.exists_max_image XH (fun u => (att u.1).card) (Finset.card_pos.mp (by omega))
        have hXH_er_ne : (XH.erase x1).Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem hx1X]; omega
        obtain ⟨x2, hx2Xe, hx2max⟩ := Finset.exists_max_image (XH.erase x1) (fun u => (att u.1).card) hXH_er_ne
        have hx2X : x2 ∈ XH := Finset.mem_of_mem_erase hx2Xe
        have hx12 : x1 ≠ x2 := (Finset.mem_erase.mp hx2Xe).1.symm
        obtain ⟨y1, hy1Y, hy1max⟩ := Finset.exists_max_image YH (fun u => (att u.1).card) (Finset.card_pos.mp (by omega))
        have hYH_er_ne : (YH.erase y1).Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem hy1Y]; omega
        obtain ⟨y2, hy2Ye, hy2max⟩ := Finset.exists_max_image (YH.erase y1) (fun u => (att u.1).card) hYH_er_ne
        have hy2Y : y2 ∈ YH := Finset.mem_of_mem_erase hy2Ye
        have hy12 : y1 ≠ y2 := (Finset.mem_erase.mp hy2Ye).1.symm
        let MX := (att x1.1).card
        let mX := (att x2.1).card
        let MY := (att y1.1).card
        let mY := (att y2.1).card
        have hmX_le : mX ≤ MX := hx1max x2 hx2X
        have hmY_le : mY ≤ MY := hy1max y2 hy2Y
        by_cases hXdom : MY + 1 ≤ mX
        · by_cases hU2 : 2 ≤ (att x1.1 ∪ att x2.1).card
          · exact hkill_same false x1 x2 (Finset.mem_filter.mp hx1X).2 (Finset.mem_filter.mp hx2X).2 hx12
              (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) hU2 mX (by omega) hmX_le (le_refl _)
              (fun w hwc hw1 _ => hx2max w (Finset.mem_erase.mpr ⟨hw1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwc⟩⟩))
              (fun w hwc => by
                have hwY : w ∈ YH := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases h : col w; exact False.elim (hwc h); rfl⟩
                have := hy1max w hwY; omega)
          · have hmX1 : mX = 1 := by
              have := Finset.card_le_card (Finset.subset_union_right (s₁ := att x1.1) (s₂ := att x2.1)); omega
            have hMX1 : MX = 1 := by
              have := Finset.card_le_card (Finset.subset_union_left (s₁ := att x1.1) (s₂ := att x2.1)); omega
            obtain ⟨a, ha1⟩ := Finset.card_pos.mp (by omega : 0 < (att x1.1).card)
            obtain ⟨w3, hw3H, b, hb3, hba⟩ := hH_att_ne a
            have hw3X : ⟨w3, hw3H⟩ ∈ XH := by
              simp only [XH, Finset.mem_filter, Finset.mem_univ, true_and]
              cases h : col ⟨w3, hw3H⟩
              · rfl
              · have hw3Y : ⟨w3, hw3H⟩ ∈ YH := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                have := hy1max ⟨w3, hw3H⟩ hw3Y; dsimp only at this
                have hpos : 1 ≤ (att w3).card := Finset.card_pos.mpr ⟨b, hb3⟩
                omega
            have hw3_ne_x1 : (⟨w3, hw3H⟩ : (Hset : Set V)) ≠ x1 := by
              intro heq
              have hb1 : b ∈ att x1.1 := by rw [← heq]; exact hb3
              have hsub : ({a, b} : Finset (Fin L)) ⊆ att x1.1 := by
                intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
              have := Finset.card_le_card hsub; rw [Finset.card_pair hba.symm] at this; omega
            have hU2' : 2 ≤ (att x1.1 ∪ att w3).card := by
              have hsub : ({a, b} : Finset (Fin L)) ⊆ att x1.1 ∪ att w3 := by
                intro t ht; simp at ht; rcases ht with rfl | rfl
                · exact Finset.mem_union_left _ ha1
                · exact Finset.mem_union_right _ hb3
              calc 2 = ({a, b} : Finset (Fin L)).card := (Finset.card_pair hba.symm).symm
                _ ≤ (att x1.1 ∪ att w3).card := Finset.card_le_card hsub
            exact hkill_same false x1 ⟨w3, hw3H⟩ (Finset.mem_filter.mp hx1X).2 (Finset.mem_filter.mp hw3X).2 hw3_ne_x1.symm
              (Finset.card_pos.mp (by omega)) ⟨b, hb3⟩ hU2' 1 (le_refl 1) (by omega) (Finset.card_pos.mpr ⟨b, hb3⟩)
              (fun w hwc hw1 _ => by
                have := hx2max w (Finset.mem_erase.mpr ⟨hw1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwc⟩⟩); omega)
              (fun w hwc => by
                have hwY : w ∈ YH := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases h : col w; exact False.elim (hwc h); rfl⟩
                have := hy1max w hwY; omega)
        · by_cases hYdom : MX + 1 ≤ mY
          · by_cases hU2 : 2 ≤ (att y1.1 ∪ att y2.1).card
            · exact hkill_same true y1 y2 (Finset.mem_filter.mp hy1Y).2 (Finset.mem_filter.mp hy2Y).2 hy12
                (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) hU2 mY (by omega) hmY_le (le_refl _)
                (fun w hwc hw1 _ => hy2max w (Finset.mem_erase.mpr ⟨hw1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwc⟩⟩))
                (fun w hwc => by
                  have hwX : w ∈ XH := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases h : col w; rfl; exact False.elim (hwc h)⟩
                  have := hx1max w hwX; omega)
            · have hmY1 : mY = 1 := by
                have := Finset.card_le_card (Finset.subset_union_right (s₁ := att y1.1) (s₂ := att y2.1)); omega
              have hMY1 : MY = 1 := by
                have := Finset.card_le_card (Finset.subset_union_left (s₁ := att y1.1) (s₂ := att y2.1)); omega
              obtain ⟨a, ha1⟩ := Finset.card_pos.mp (by omega : 0 < (att y1.1).card)
              obtain ⟨w3, hw3H, b, hb3, hba⟩ := hH_att_ne a
              have hw3Y : ⟨w3, hw3H⟩ ∈ YH := by
                simp only [YH, Finset.mem_filter, Finset.mem_univ, true_and]
                cases h : col ⟨w3, hw3H⟩
                · have hw3X : ⟨w3, hw3H⟩ ∈ XH := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                  have := hx1max ⟨w3, hw3H⟩ hw3X; dsimp only at this
                  have hpos : 1 ≤ (att w3).card := Finset.card_pos.mpr ⟨b, hb3⟩
                  omega
                · rfl
              have hw3_ne_y1 : (⟨w3, hw3H⟩ : (Hset : Set V)) ≠ y1 := by
                intro heq
                have hb1 : b ∈ att y1.1 := by rw [← heq]; exact hb3
                have hsub : ({a, b} : Finset (Fin L)) ⊆ att y1.1 := by
                  intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
                have := Finset.card_le_card hsub; rw [Finset.card_pair hba.symm] at this; omega
              have hU2' : 2 ≤ (att y1.1 ∪ att w3).card := by
                have hsub : ({a, b} : Finset (Fin L)) ⊆ att y1.1 ∪ att w3 := by
                  intro t ht; simp at ht; rcases ht with rfl | rfl
                  · exact Finset.mem_union_left _ ha1
                  · exact Finset.mem_union_right _ hb3
                calc 2 = ({a, b} : Finset (Fin L)).card := (Finset.card_pair hba.symm).symm
                  _ ≤ (att y1.1 ∪ att w3).card := Finset.card_le_card hsub
              exact hkill_same true y1 ⟨w3, hw3H⟩ (Finset.mem_filter.mp hy1Y).2 (Finset.mem_filter.mp hw3Y).2 hw3_ne_y1.symm
                (Finset.card_pos.mp (by omega)) ⟨b, hb3⟩ hU2' 1 (le_refl 1) (by omega) (Finset.card_pos.mpr ⟨b, hb3⟩)
                (fun w hwc hw1 _ => by
                  have := hy2max w (Finset.mem_erase.mpr ⟨hw1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwc⟩⟩); omega)
                (fun w hwc => by
                  have hwX : w ∈ XH := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases h : col w; rfl; exact False.elim (hwc h)⟩
                  have := hx1max w hwX; omega)
          · let m := max mX mY
            have hmX : m ≤ MX := by omega
            have hmY : m ≤ MY := by omega
            have hcol_xy : col x1 ≠ col y1 := by
              rw [(Finset.mem_filter.mp hx1X).2, (Finset.mem_filter.mp hy1Y).2]; decide
            have hother : ∀ w : (Hset : Set V), w ≠ x1 → w ≠ y1 → (att w.1).card ≤ m := by
              intro w hwx hwy
              cases hc : col w
              · have := hx2max w (Finset.mem_erase.mpr ⟨hwx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩); omega
              · have := hy2max w (Finset.mem_erase.mpr ⟨hwy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩); omega
            by_cases hboth_ne : (att x1.1).Nonempty ∧ (att y1.1).Nonempty ∧ 2 ≤ (att x1.1 ∪ att y1.1).card
            · exact hkill_opp x1 y1 hcol_xy hboth_ne.1 hboth_ne.2.1 hboth_ne.2.2 m hmX hmY hother
            · have hMX_pos : 1 ≤ MX := by
                by_contra h0
                have hne_er : (Hset.erase y1.1).Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem y1.2]; omega
                obtain ⟨w, hw, ⟨i, hi⟩⟩ := hatt_from_sub (Hset.erase y1.1) y1.1 (Finset.erase_subset _ _) hne_er
                  (Finset.notMem_erase _ _) (fun h => Finset.disjoint_left.mp hHdisj y1.2 h)
                  (fun u hu v huv => by
                    rcases hHcomp u (Finset.mem_of_mem_erase hu) v huv with hvH | hvC
                    · by_cases hvy : v = y1.1
                      · exact Or.inr (Or.inl hvy)
                      · exact Or.inl (Finset.mem_erase.mpr ⟨hvy, hvH⟩)
                    · exact Or.inr (Or.inr hvC))
                have hwH : w ∈ Hset := Finset.mem_of_mem_erase hw
                have hwy : (⟨w, hwH⟩ : (Hset : Set V)) ≠ y1 := fun h => (Finset.mem_erase.mp hw).1 (congrArg Subtype.val h)
                have hpos : 1 ≤ (att w).card := Finset.card_pos.mpr ⟨i, hi⟩
                cases hcw : col ⟨w, hwH⟩
                · have := hx1max ⟨w, hwH⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩); dsimp only at this; omega
                · have := hy2max ⟨w, hwH⟩ (Finset.mem_erase.mpr ⟨hwy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩⟩); dsimp only at this; omega
              have hMY_pos : 1 ≤ MY := by
                by_contra h0
                have hne_er : (Hset.erase x1.1).Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem x1.2]; omega
                obtain ⟨w, hw, ⟨i, hi⟩⟩ := hatt_from_sub (Hset.erase x1.1) x1.1 (Finset.erase_subset _ _) hne_er
                  (Finset.notMem_erase _ _) (fun h => Finset.disjoint_left.mp hHdisj x1.2 h)
                  (fun u hu v huv => by
                    rcases hHcomp u (Finset.mem_of_mem_erase hu) v huv with hvH | hvC
                    · by_cases hvx : v = x1.1
                      · exact Or.inr (Or.inl hvx)
                      · exact Or.inl (Finset.mem_erase.mpr ⟨hvx, hvH⟩)
                    · exact Or.inr (Or.inr hvC))
                have hwH : w ∈ Hset := Finset.mem_of_mem_erase hw
                have hwx : (⟨w, hwH⟩ : (Hset : Set V)) ≠ x1 := fun h => (Finset.mem_erase.mp hw).1 (congrArg Subtype.val h)
                have hpos : 1 ≤ (att w).card := Finset.card_pos.mpr ⟨i, hi⟩
                cases hcw : col ⟨w, hwH⟩
                · have := hx2max ⟨w, hwH⟩ (Finset.mem_erase.mpr ⟨hwx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩⟩); dsimp only at this; omega
                · have := hy1max ⟨w, hwH⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩); dsimp only at this; omega
              have hU1 : (att x1.1 ∪ att y1.1).card < 2 := by
                by_contra hge
                exact hboth_ne ⟨Finset.card_pos.mp hMX_pos, Finset.card_pos.mp hMY_pos, by omega⟩
              have hMX1 : MX = 1 := by
                have := Finset.card_le_card (Finset.subset_union_left (s₁ := att x1.1) (s₂ := att y1.1)); omega
              have hMY1 : MY = 1 := by
                have := Finset.card_le_card (Finset.subset_union_right (s₁ := att x1.1) (s₂ := att y1.1)); omega
              obtain ⟨a, ha1⟩ := Finset.card_pos.mp hMX_pos
              obtain ⟨a', ha1'⟩ := Finset.card_pos.mp hMY_pos
              have haeq : a' = a := by
                by_contra hne
                have hsub : ({a, a'} : Finset (Fin L)) ⊆ att x1.1 ∪ att y1.1 := by
                  intro t ht; simp at ht; rcases ht with rfl | rfl
                  · exact Finset.mem_union_left _ ha1
                  · exact Finset.mem_union_right _ ha1'
                have := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm hne)] at this; omega
              subst a'
              obtain ⟨w3, hw3H, b, hb3, hba⟩ := hH_att_ne a
              have hall_le1 : ∀ w : (Hset : Set V), (att w.1).card ≤ 1 := by
                intro w; cases hcw : col w
                · have := hx1max w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩); omega
                · have := hy1max w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩); omega
              cases hcw3 : col ⟨w3, hw3H⟩
              · have hU2' : 2 ≤ (att w3 ∪ att y1.1).card := by
                  have hsub : ({b, a} : Finset (Fin L)) ⊆ att w3 ∪ att y1.1 := by
                    intro t ht; simp at ht; rcases ht with rfl | rfl
                    · exact Finset.mem_union_left _ hb3
                    · exact Finset.mem_union_right _ ha1'
                  calc 2 = ({b, a} : Finset (Fin L)).card := (Finset.card_pair hba).symm
                    _ ≤ (att w3 ∪ att y1.1).card := Finset.card_le_card hsub
                exact hkill_opp ⟨w3, hw3H⟩ y1 (by rw [hcw3, (Finset.mem_filter.mp hy1Y).2]; decide)
                  ⟨b, hb3⟩ ⟨a, ha1'⟩ hU2' 1 (Finset.card_pos.mpr ⟨b, hb3⟩) (by omega) (fun w _ _ => hall_le1 w)
              · have hU2' : 2 ≤ (att x1.1 ∪ att w3).card := by
                  have hsub : ({a, b} : Finset (Fin L)) ⊆ att x1.1 ∪ att w3 := by
                    intro t ht; simp at ht; rcases ht with rfl | rfl
                    · exact Finset.mem_union_left _ ha1
                    · exact Finset.mem_union_right _ hb3
                  calc 2 = ({a, b} : Finset (Fin L)).card := (Finset.card_pair hba.symm).symm
                    _ ≤ (att x1.1 ∪ att w3).card := Finset.card_le_card hsub
                exact hkill_opp x1 ⟨w3, hw3H⟩ (by rw [(Finset.mem_filter.mp hx1X).2, hcw3]; decide)
                  ⟨a, ha1⟩ ⟨b, hb3⟩ hU2' 1 (by omega) (Finset.card_pos.mpr ⟨b, hb3⟩) (fun w _ _ => hall_le1 w)
      · -- Case 2A: `H` is 2-connected NON-BIPARTITE!
        let Pairs : Finset (↥(Hset : Set V) × ↥(Hset : Set V)) :=
          Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ (att p.1.1).Nonempty ∧ (att p.2.1).Nonempty ∧
            2 ≤ (att p.1.1 ∪ att p.2.1).card)
        have hPairs_ne : Pairs.Nonempty := by
          obtain ⟨u1, hu1H, a, ha1, _⟩ := hH_att_ne 0
          have hne_er : (Hset.erase u1).Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem hu1H]; omega
          obtain ⟨u2, hu2er, ⟨b, hb2⟩⟩ := hatt_from_sub (Hset.erase u1) u1 (Finset.erase_subset _ _) hne_er
            (Finset.notMem_erase _ _) (fun h => Finset.disjoint_left.mp hHdisj hu1H h)
            (fun u hu v huv => by
              rcases hHcomp u (Finset.mem_of_mem_erase hu) v huv with hvH | hvC
              · by_cases hv1 : v = u1
                · exact Or.inr (Or.inl hv1)
                · exact Or.inl (Finset.mem_erase.mpr ⟨hv1, hvH⟩)
              · exact Or.inr (Or.inr hvC))
          have hu2H : u2 ∈ Hset := Finset.mem_of_mem_erase hu2er
          have hu12 : (⟨u1, hu1H⟩ : (Hset : Set V)) ≠ ⟨u2, hu2H⟩ :=
            fun h => (Finset.mem_erase.mp hu2er).1 (congrArg Subtype.val h).symm
          by_cases hab : a ≠ b
          · have hU2 : 2 ≤ (att u1 ∪ att u2).card := by
              have hsub : ({a, b} : Finset (Fin L)) ⊆ att u1 ∪ att u2 := by
                intro t ht; simp at ht; rcases ht with rfl | rfl
                · exact Finset.mem_union_left _ ha1
                · exact Finset.mem_union_right _ hb2
              calc 2 = ({a, b} : Finset (Fin L)).card := (Finset.card_pair hab).symm
                _ ≤ (att u1 ∪ att u2).card := Finset.card_le_card hsub
            exact ⟨(⟨u1, hu1H⟩, ⟨u2, hu2H⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu12, ⟨a, ha1⟩, ⟨b, hb2⟩, hU2⟩⟩
          · push Not at hab; subst hab
            obtain ⟨u3, hu3H, c, hc3, hca⟩ := hH_att_ne a
            by_cases hu31 : u3 = u1
            · subst hu31
              have hU2 : 2 ≤ (att u3 ∪ att u2).card := by
                have hsub : ({c, a} : Finset (Fin L)) ⊆ att u3 ∪ att u2 := by
                  intro t ht; simp at ht; rcases ht with rfl | rfl
                  · exact Finset.mem_union_left _ hc3
                  · exact Finset.mem_union_right _ hb2
                calc 2 = ({c, a} : Finset (Fin L)).card := (Finset.card_pair hca).symm
                  _ ≤ (att u3 ∪ att u2).card := Finset.card_le_card hsub
              exact ⟨(⟨u3, hu3H⟩, ⟨u2, hu2H⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu12, ⟨a, ha1⟩, ⟨a, hb2⟩, hU2⟩⟩
            · have hU2 : 2 ≤ (att u1 ∪ att u3).card := by
                have hsub : ({a, c} : Finset (Fin L)) ⊆ att u1 ∪ att u3 := by
                  intro t ht; simp at ht; rcases ht with rfl | rfl
                  · exact Finset.mem_union_left _ ha1
                  · exact Finset.mem_union_right _ hc3
                calc 2 = ({a, c} : Finset (Fin L)).card := (Finset.card_pair hca.symm).symm
                  _ ≤ (att u1 ∪ att u3).card := Finset.card_le_card hsub
              exact ⟨(⟨u1, hu1H⟩, ⟨u3, hu3H⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun h => hu31 (congrArg Subtype.val h).symm, ⟨a, ha1⟩, ⟨c, hc3⟩, hU2⟩⟩
        obtain ⟨⟨w1, w2⟩, hmem, hmaxP⟩ := Finset.exists_max_image Pairs (fun p => (att p.1.1).card + (att p.2.1).card) hPairs_ne
        obtain ⟨hw12, hA_ne, hB_ne, hU2⟩ := (Finset.mem_filter.mp hmem).2
        let m := min (att w1.1).card (att w2.1).card
        have hm_le_U : m ≤ (att w1.1 ∪ att w2.1).card := by
          have := Finset.card_le_card (Finset.subset_union_left (s₁ := att w1.1) (s₂ := att w2.1)); omega
        have hm_bound : ∀ w : (Hset : Set V), w ≠ w1 → w ≠ w2 → (att w.1).card ≤ m := by
          intro w hw1 hw2
          by_contra hgt
          have hw_ge2 : 2 ≤ (att w.1).card := by
            have : 1 ≤ (att w1.1).card := Finset.card_pos.mpr hA_ne
            have : 1 ≤ (att w2.1).card := Finset.card_pos.mpr hB_ne
            omega
          by_cases h1 : (att w1.1).card < (att w.1).card
          · have hU' : 2 ≤ (att w.1 ∪ att w2.1).card :=
              hw_ge2.trans (Finset.card_le_card Finset.subset_union_left)
            have hmem' : (w, w2) ∈ Pairs :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2, Finset.card_pos.mp (by omega : 0 < (att w.1).card), hB_ne, hU'⟩
            have := hmaxP (w, w2) hmem'; dsimp at this; omega
          · have h2 : (att w2.1).card < (att w.1).card := by omega
            have hU' : 2 ≤ (att w1.1 ∪ att w.1).card :=
              hw_ge2.trans (Finset.card_le_card Finset.subset_union_right)
            have hmem' : (w1, w) ∈ Pairs :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1.symm, hA_ne, Finset.card_pos.mp (by omega : 0 < (att w.1).card), hU'⟩
            have := hmaxP (w1, w) hmem'; dsimp at this; omega
        exact hkill_nonbip_block Hset (le_refl _) hH2c hHbip w1 w2 hw12 (att w1.1) hA_ne hB_ne hU2
          (hatt_dist2 w1) (fun a ha => ⟨w1, Walk.nil, ha, Walk.IsPath.nil, fun _ hv _ => by simpa using hv⟩)
          (fun w _ _ v hv => hHcomp w.1 w.2 v hv) m hm_le_U hm_bound
    · -- Case 3: `H` is NOT 2-connected (`|Hset| >= 3`) -> `endblock_decomposition`!
      obtain ⟨c1, c2, D1, D2, hD1ne, hD2ne, hdisj12, hc1D1, hc1D2, hc2D1, hc2D2,
          _, _, hD1adj, hD2adj, hD1blk, hD2blk, hR_conn⟩ :=
        endblock_decomposition H hHconn (by simpa [Fintype.card_coe] using hH3) hH2c
      -- Helper: lift any simple path from `u ∉ D` to `c` in `H` avoids `D`!
      have hpath_avoid_D : ∀ (c : (Hset : Set V)) (D : Finset (Hset : Set V)),
          c ∉ D → (∀ u ∈ D, ∀ v : (Hset : Set V), H.Adj u v → v ∈ D ∨ v = c) →
          ∀ (u : (Hset : Set V)), u ∉ D →
          ∃ q : H.Walk u c, q.IsPath ∧ (∀ v ∈ q.support, v ∈ insert c D → v = c) := by
        intro c D hcD hDadj u huD
        obtain ⟨pw⟩ := hHconn u c
        let q := pw.toPath
        refine ⟨q.1, q.2, ?_⟩
        intro v hv hvB
        rcases Finset.mem_insert.mp hvB with rfl | hvD
        · rfl
        · obtain ⟨q1, q2, _, _, _, _, hinter, _⟩ := split_path_at q.1 q.2 hv
          have hhit_fwd : ∀ {a b : (Hset : Set V)} (r : H.Walk a b), a ∈ D → b ∉ D → c ∈ r.support := by
            intro a b r haD hbD
            induction r with
            | nil => exact False.elim (hbD haD)
            | @cons x1 y1 _ hxy1 r' ih =>
              rcases hDadj x1 haD y1 hxy1 with hy1D | hy1c
              · exact List.mem_cons_of_mem _ (ih hy1D hbD)
              · exact List.mem_cons_of_mem _ (hy1c ▸ Walk.start_mem_support _)
          have hc_q2 : c ∈ q2.support := hhit_fwd q2 hvD hcD
          have hc_q1 : c ∈ q1.support := by
            have := hhit_fwd q1.reverse hvD huD
            rwa [Walk.support_reverse, List.mem_reverse] at this
          have hvc : v = c := (hinter c hc_q1 hc_q2).symm
          exact False.elim (hcD (hvc ▸ hvD))
      -- Helper: kill ANY non-bipartite 2-connected end-block `(cB, D)` with complement nonempty!
      have hkill_nonbip_eb : ∀ (cB : (Hset : Set V)) (D : Finset (Hset : Set V)),
          D.Nonempty → cB ∉ D → (∃ u : (Hset : Set V), u ∉ insert cB D) →
          (∀ u ∈ D, ∀ v : (Hset : Set V), H.Adj u v → v ∈ D ∨ v = cB) →
          IsTwoConnected (H.induce ((insert cB D : Finset (Hset : Set V)) : Set (Hset : Set V))) →
          ¬ (H.induce ((insert cB D : Finset (Hset : Set V)) : Set (Hset : Set V))).IsBipartite →
          False := by
        intro cB D hDne hcBD ⟨u_out, hu_out⟩ hDadj hB2c' hBnb'
        let DV : Finset V := D.image Subtype.val
        let BV : Finset V := insert cB.1 DV
        have hBV_H : BV ⊆ Hset := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hvD
          · exact cB.2
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hvD; exact u.2
        have hmem_D_of_DV : ∀ {v : V} (hvH : v ∈ Hset), v ∈ DV → (⟨v, hvH⟩ : ↥(Hset : Set V)) ∈ D := by
          intro v hvH hvDV
          obtain ⟨t, htD, hteq⟩ := Finset.mem_image.mp hvDV
          have : (⟨v, hvH⟩ : ↥(Hset : Set V)) = t := Subtype.ext hteq.symm
          rw [this]; exact htD
        have hiso : H.induce ((insert cB D : Finset (Hset : Set V)) : Set (Hset : Set V)) ≃g G.induce (BV : Set V) :=
          { toFun := fun x => ⟨x.1.1, by
              rcases Finset.mem_insert.mp (Finset.mem_coe.mp x.2) with h1 | h2
              · exact Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h1)))
              · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h2))⟩
            invFun := fun y => ⟨⟨y.1, hBV_H y.2⟩, by
              rcases Finset.mem_insert.mp (Finset.mem_coe.mp y.2) with h1 | h2
              · exact Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl (Subtype.ext h1)))
              · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hmem_D_of_DV (hBV_H y.2) h2))⟩
            left_inv := fun x => Subtype.ext (Subtype.ext rfl)
            right_inv := fun y => Subtype.ext rfl
            map_rel_iff' := by intro x y; rfl }
        have hB2c : IsTwoConnected (G.induce (BV : Set V)) := by
          refine ⟨by rw [← Fintype.card_congr hiso.toEquiv]; exact hB2c'.1, ?_⟩
          intro u
          have hconn' := hB2c'.2 (hiso.symm u)
          have : Nonempty {v : (BV : Set V) | v ≠ u} := by
            obtain ⟨t⟩ := hconn'.nonempty
            exact ⟨⟨hiso t.1, fun heq => t.2 (hiso.injective (heq.trans (hiso.apply_symm_apply u).symm))⟩⟩
          refine Connected.mk ?_
          intro a b
          have ha : hiso.symm a.1 ≠ hiso.symm u := fun h => a.2 (hiso.symm.injective h)
          have hb : hiso.symm b.1 ≠ hiso.symm u := fun h => b.2 (hiso.symm.injective h)
          obtain ⟨pw⟩ := hconn' ⟨hiso.symm a.1, ha⟩ ⟨hiso.symm b.1, hb⟩
          have hlift : ∀ {x y : {t | t ≠ hiso.symm u}} (r : ((H.induce _).induce _).Walk x y),
              ((G.induce (BV : Set V)).induce {v | v ≠ u}).Reachable
                ⟨hiso x.1, fun h => x.2 (hiso.injective (h.trans (hiso.apply_symm_apply u).symm))⟩
                ⟨hiso y.1, fun h => y.2 (hiso.injective (h.trans (hiso.apply_symm_apply u).symm))⟩ := by
            intro x y r
            induction r with
            | nil => exact Reachable.refl _
            | @cons x1 y1 _ hxy1 r' ih =>
              have hadj : ((G.induce (BV : Set V)).induce {v | v ≠ u}).Adj
                  ⟨hiso x1.1, fun h => x1.2 (hiso.injective (h.trans (hiso.apply_symm_apply u).symm))⟩
                  ⟨hiso y1.1, fun h => y1.2 (hiso.injective (h.trans (hiso.apply_symm_apply u).symm))⟩ :=
                hiso.map_rel_iff.mpr hxy1
              exact (Adj.reachable hadj).trans ih
          have hr := hlift pw
          simpa [hiso.apply_symm_apply] using hr
        have hBnb : ¬ (G.induce (BV : Set V)).IsBipartite := by
          intro hbip; apply hBnb'
          rw [isBipartite_iff_bool_coloring] at hbip ⊢
          obtain ⟨col, hcol⟩ := hbip
          exact ⟨fun x => col (hiso x), fun x y hxy => hcol (hiso x) (hiso y) (hiso.map_rel_iff.mpr hxy)⟩
        have hBclosed : ∀ w : (BV : Set V), w ≠ ⟨cB.1, Finset.mem_insert_self _ _⟩ →
            ∀ v : V, G.Adj w.1 v → v ∈ BV ∨ v ∈ C := by
          intro w hwc v hwv
          rcases hHcomp w.1 (hBV_H w.2) v hwv with hvH | hvC
          · left
            have hwD : (⟨w.1, hBV_H w.2⟩ : ↥(Hset : Set V)) ∈ D := by
              rcases Finset.mem_insert.mp (Finset.mem_coe.mp w.2) with h1 | h2
              · exact False.elim (hwc (Subtype.ext h1))
              · exact hmem_D_of_DV (hBV_H w.2) h2
            rcases hDadj ⟨w.1, hBV_H w.2⟩ hwD ⟨v, hvH⟩ hwv with hvD | hvc
            · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hvD)
            · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val hvc))
          · exact Or.inr hvC
        have hRest_ne : (Hset \ BV).Nonempty := by
          refine ⟨u_out.1, Finset.mem_sdiff.mpr ⟨u_out.2, ?_⟩⟩
          intro hmem
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · exact hu_out (Finset.mem_insert.mpr (Or.inl (Subtype.ext h1)))
          · exact hu_out (Finset.mem_insert_of_mem (hmem_D_of_DV u_out.2 h2))
        obtain ⟨u_a, hu_a_rest, ⟨a, ha_u⟩⟩ := hatt_from_sub (Hset \ BV) cB.1 Finset.sdiff_subset hRest_ne
          (fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _))
          (fun h => Finset.disjoint_left.mp hHdisj cB.2 h)
          (fun u hu v huv => by
            have huH : u ∈ Hset := (Finset.mem_sdiff.mp hu).1
            have huB : u ∉ BV := (Finset.mem_sdiff.mp hu).2
            rcases hHcomp u huH v huv with hvH | hvC
            · by_cases hvc : v = cB.1
              · exact Or.inr (Or.inl hvc)
              · left
                refine Finset.mem_sdiff.mpr ⟨hvH, ?_⟩
                intro hvB
                rcases Finset.mem_insert.mp hvB with h1 | h2
                · exact hvc h1
                · have hvD := hmem_D_of_DV hvH h2
                  rcases hDadj ⟨v, hvH⟩ hvD ⟨u, huH⟩ huv.symm with huD | huc
                  · exact huB (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val huD))
                  · exact huB (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val huc)))
            · exact Or.inr (Or.inr hvC))
        have hu_a_H : u_a ∈ Hset := (Finset.mem_sdiff.mp hu_a_rest).1
        have hu_a_notD : (⟨u_a, hu_a_H⟩ : (Hset : Set V)) ∉ D := fun h =>
          (Finset.mem_sdiff.mp hu_a_rest).2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val h))
        obtain ⟨qa, hqa_path, hqa_int⟩ := hpath_avoid_D cB D hcBD hDadj ⟨u_a, hu_a_H⟩ hu_a_notD
        -- Check if `∃ w ∈ D` with `(att w.1).erase a` nonempty!
        let Dgood := D.filter (fun w => ((att w.1).erase a).Nonempty)
        by_cases hgood : Dgood.Nonempty
        · obtain ⟨w2, hw2g, hw2max⟩ := Finset.exists_max_image Dgood (fun w => (att w.1).card) hgood
          have hw2D : w2 ∈ D := (Finset.mem_filter.mp hw2g).1
          obtain ⟨b, hb_er⟩ := (Finset.mem_filter.mp hw2g).2
          have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
          have hb2 : b ∈ att w2.1 := Finset.mem_of_mem_erase hb_er
          have hw2BV : w2.1 ∈ BV := Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hw2D)
          have hU2 : 2 ≤ ({a} ∪ att w2.1).card := by
            have hsub : ({a, b} : Finset (Fin L)) ⊆ {a} ∪ att w2.1 := by
              intro t ht; simp at ht; rcases ht with rfl | rfl
              · exact Finset.mem_union_left _ (Finset.mem_singleton_self t)
              · exact Finset.mem_union_right _ hb2
            calc 2 = ({a, b} : Finset (Fin L)).card := (Finset.card_pair hba.symm).symm
              _ ≤ ({a} ∪ att w2.1).card := Finset.card_le_card hsub
          exact hkill_nonbip_block BV hBV_H hB2c hBnb ⟨cB.1, Finset.mem_insert_self _ _⟩ ⟨w2.1, hw2BV⟩
            (fun h => hcBD (by have heq : cB = w2 := Subtype.ext (congrArg (Subtype.val : ↥(BV : Set V) → V) h); rw [heq]; exact hw2D))
            {a} (Finset.singleton_nonempty a) ⟨b, hb2⟩ hU2
            (fun x hx y hy hxy => False.elim (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)))
            (fun x hx => by
              rw [Finset.mem_singleton.mp hx]
              refine ⟨⟨u_a, hu_a_H⟩, qa, ha_u, hqa_path, fun v hv hvB => ?_⟩
              have hv_ins : v ∈ insert cB D := by
                rcases Finset.mem_insert.mp hvB with h1 | h2
                · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h1))
                · exact Finset.mem_insert_of_mem (hmem_D_of_DV v.2 h2)
              exact congrArg Subtype.val (hqa_int v hv hv_ins))
            (fun w hwc _ => hBclosed w hwc) (att w2.1).card (Finset.card_le_card Finset.subset_union_right)
            (fun w hwc _ => by
              have hwD : (⟨w.1, hBV_H w.2⟩ : ↥(Hset : Set V)) ∈ D := by
                rcases Finset.mem_insert.mp (Finset.mem_coe.mp w.2) with h1 | h2
                · exact False.elim (hwc (Subtype.ext h1))
                · exact hmem_D_of_DV (hBV_H w.2) h2
              by_cases hwg : ⟨w.1, hBV_H w.2⟩ ∈ Dgood
              · exact hw2max ⟨w.1, hBV_H w.2⟩ hwg
              · have her : (att w.1).erase a = ∅ := by
                  rw [← Finset.not_nonempty_iff_eq_empty]
                  intro hne; exact hwg (Finset.mem_filter.mpr ⟨hwD, hne⟩)
                have hle1 : (att w.1).card ≤ 1 := by
                  by_cases ha_w : a ∈ att w.1
                  · have := Finset.card_erase_of_mem ha_w; rw [her, Finset.card_empty] at this; omega
                  · rw [Finset.erase_eq_of_notMem ha_w] at her; rw [her, Finset.card_empty]; omega
                have hpos2 : 1 ≤ (att w2.1).card := Finset.card_pos.mpr ⟨b, hb2⟩
                omega)
        · -- Every `w ∈ D` has `att w.1 ⊆ {a}`!
          have hall_sub_a : ∀ w ∈ D, att w.1 ⊆ {a} := by
            intro w hwD x hx
            by_contra hxa
            have hne : ((att w.1).erase a).Nonempty := ⟨x, Finset.mem_erase.mpr ⟨by simpa using hxa, hx⟩⟩
            exact hgood ⟨w, Finset.mem_filter.mpr ⟨hwD, hne⟩⟩
          -- `DV` has some attachment `w2 ∈ D` (since `G - cB` is connected), so `a ∈ att w2.1`!
          have hDV_ne : DV.Nonempty := by obtain ⟨u0, hu0⟩ := hDne; exact ⟨u0.1, Finset.mem_image_of_mem _ hu0⟩
          obtain ⟨w2v, hw2DV, ⟨a2, ha2⟩⟩ := hatt_from_sub DV cB.1
            (fun v hv => hBV_H (Finset.mem_insert_of_mem hv)) hDV_ne
            (fun h => by obtain ⟨t, htD, hteq⟩ := Finset.mem_image.mp h; have : cB = t := Subtype.ext hteq.symm; exact hcBD (by rw [this]; exact htD))
            (fun h => Finset.disjoint_left.mp hHdisj cB.2 h)
            (fun u hu v huv => by
              obtain ⟨t, htD, rfl⟩ := Finset.mem_image.mp hu
              rcases hHcomp t.1 t.2 v huv with hvH | hvC
              · rcases hDadj t htD ⟨v, hvH⟩ huv with hvD | hvc
                · exact Or.inl (Finset.mem_image_of_mem Subtype.val hvD)
                · exact Or.inr (Or.inl (congrArg Subtype.val hvc))
              · exact Or.inr (Or.inr hvC))
          obtain ⟨w2, hw2D, rfl⟩ := Finset.mem_image.mp hw2DV
          have ha2_eq : a2 = a := Finset.mem_singleton.mp (hall_sub_a w2 hw2D ha2)
          subst a2
          -- By `hH_att_ne a`, some `u_b ∈ Hset` attaches to `b ≠ a`, so `u_b ∉ D`!
          obtain ⟨u_b, hu_b_H, b, hb_u, hba⟩ := hH_att_ne a
          have hu_b_notD : (⟨u_b, hu_b_H⟩ : (Hset : Set V)) ∉ D := fun h =>
            hba (Finset.mem_singleton.mp (hall_sub_a ⟨u_b, hu_b_H⟩ h hb_u))
          obtain ⟨qb, hqb_path, hqb_int⟩ := hpath_avoid_D cB D hcBD hDadj ⟨u_b, hu_b_H⟩ hu_b_notD
          have hU2 : 2 ≤ ({b} ∪ att w2.1).card := by
            have hsub : ({b, a} : Finset (Fin L)) ⊆ {b} ∪ att w2.1 := by
              intro t ht; simp at ht; rcases ht with rfl | rfl
              · exact Finset.mem_union_left _ (Finset.mem_singleton_self t)
              · exact Finset.mem_union_right _ ha2
            calc 2 = ({b, a} : Finset (Fin L)).card := (Finset.card_pair hba).symm
              _ ≤ ({b} ∪ att w2.1).card := Finset.card_le_card hsub
          exact hkill_nonbip_block BV hBV_H hB2c hBnb ⟨cB.1, Finset.mem_insert_self _ _⟩
            ⟨w2.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hw2D)⟩
            (fun h => hcBD (by have heq : cB = w2 := Subtype.ext (congrArg (Subtype.val : ↥(BV : Set V) → V) h); rw [heq]; exact hw2D))
            {b} (Finset.singleton_nonempty b) ⟨a, ha2⟩ hU2
            (fun x hx y hy hxy => False.elim (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)))
            (fun x hx => by
              rw [Finset.mem_singleton.mp hx]
              refine ⟨⟨u_b, hu_b_H⟩, qb, hb_u, hqb_path, fun v hv hvB => ?_⟩
              have hv_ins : v ∈ insert cB D := by
                rcases Finset.mem_insert.mp hvB with h1 | h2
                · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h1))
                · exact Finset.mem_insert_of_mem (hmem_D_of_DV v.2 h2)
              exact congrArg Subtype.val (hqb_int v hv hv_ins))
            (fun w hwc _ => hBclosed w hwc) 1 (by dsimp only; omega)
            (fun w hwc _ => by
              have hwD : (⟨w.1, hBV_H w.2⟩ : ↥(Hset : Set V)) ∈ D := by
                rcases Finset.mem_insert.mp (Finset.mem_coe.mp w.2) with h1 | h2
                · exact False.elim (hwc (Subtype.ext h1))
                · exact hmem_D_of_DV (hBV_H w.2) h2
              calc (att w.1).card ≤ ({a} : Finset (Fin L)).card := Finset.card_le_card (hall_sub_a _ hwD)
                _ = 1 := Finset.card_singleton a)
      -- Check if either `B1` or `B2` is non-bipartite 2-connected!
      by_cases h1nb : ¬ (H.induce ((insert c1 D1 : Finset (Hset : Set V)) : Set (Hset : Set V))).IsBipartite
      · rcases hD1blk with hD1_1 | hD1_2c
        · -- `|D1| = 1`, so `|insert c1 D1| = 2`, trivially bipartite!
          exfalso; apply h1nb; rw [isBipartite_iff_bool_coloring]
          refine ⟨fun u => decide (u.1 = c1), ?_⟩
          intro u v huv
          obtain ⟨d1, hd1⟩ := Finset.card_eq_one.mp hD1_1
          have hB1eq : insert c1 D1 = {c1, d1} := by rw [hd1]
          have hu : u.1 = c1 ∨ u.1 = d1 := by
            have hm : u.1 ∈ ({c1, d1} : Finset _) := by rw [← hB1eq]; exact Finset.mem_coe.mp u.2
            simpa using hm
          have hv : v.1 = c1 ∨ v.1 = d1 := by
            have hm : v.1 ∈ ({c1, d1} : Finset _) := by rw [← hB1eq]; exact Finset.mem_coe.mp v.2
            simpa using hm
          have hne : u.1 ≠ v.1 := H.ne_of_adj huv
          have hcd : d1 ≠ c1 := fun h => hc1D1 (by rw [hd1, h]; exact Finset.mem_singleton_self _)
          rcases hu with hu | hu <;> rcases hv with hv | hv
          · exact False.elim (hne (hu.trans hv.symm))
          · simp [hu, hv, hcd]
          · simp [hu, hv, hcd]
          · exact False.elim (hne (hu.trans hv.symm))
        · obtain ⟨u2, hu2⟩ := hD2ne
          have hu2_not : u2 ∉ insert c1 D1 := by
            simp only [Finset.mem_insert, not_or]
            exact ⟨fun h => hc1D2 (h ▸ hu2), fun h => Finset.disjoint_left.mp hdisj12 h hu2⟩
          exact hkill_nonbip_eb c1 D1 hD1ne hc1D1 ⟨u2, hu2_not⟩ hD1adj hD1_2c h1nb
      push Not at h1nb
      by_cases h2nb : ¬ (H.induce ((insert c2 D2 : Finset (Hset : Set V)) : Set (Hset : Set V))).IsBipartite
      · rcases hD2blk with hD2_1 | hD2_2c
        · exfalso; apply h2nb; rw [isBipartite_iff_bool_coloring]
          refine ⟨fun u => decide (u.1 = c2), ?_⟩
          intro u v huv
          obtain ⟨d2, hd2⟩ := Finset.card_eq_one.mp hD2_1
          have hB2eq : insert c2 D2 = {c2, d2} := by rw [hd2]
          have hu : u.1 = c2 ∨ u.1 = d2 := by
            have hm : u.1 ∈ ({c2, d2} : Finset _) := by rw [← hB2eq]; exact Finset.mem_coe.mp u.2
            simpa using hm
          have hv : v.1 = c2 ∨ v.1 = d2 := by
            have hm : v.1 ∈ ({c2, d2} : Finset _) := by rw [← hB2eq]; exact Finset.mem_coe.mp v.2
            simpa using hm
          have hne : u.1 ≠ v.1 := H.ne_of_adj huv
          have hcd : d2 ≠ c2 := fun h => hc2D2 (by rw [hd2, h]; exact Finset.mem_singleton_self _)
          rcases hu with hu | hu <;> rcases hv with hv | hv
          · exact False.elim (hne (hu.trans hv.symm))
          · simp [hu, hv, hcd]
          · simp [hu, hv, hcd]
          · exact False.elim (hne (hu.trans hv.symm))
        · obtain ⟨u1, hu1⟩ := hD1ne
          have hu1_not : u1 ∉ insert c2 D2 := by
            simp only [Finset.mem_insert, not_or]
            exact ⟨fun h => hc2D1 (h ▸ hu1), fun h => Finset.disjoint_left.mp hdisj12 hu1 h⟩
          exact hkill_nonbip_eb c2 D2 hD2ne hc2D2 ⟨u1, hu1_not⟩ hD2adj hD2_2c h2nb
      push Not at h2nb
      -- Subcase 3B: BOTH `B1` and `B2` are bipartite! Extract `(wi, qi, pi)` from each end-block!
      have hbip_tail : ∀ (cB : (Hset : Set V)) (D : Finset (Hset : Set V)),
          D.Nonempty → cB ∉ D →
          (∀ u ∈ D, ∀ v : (Hset : Set V), H.Adj u v → v ∈ D ∨ v = cB) →
          (D.card = 1 ∨ IsTwoConnected (H.induce ((insert cB D : Finset (Hset : Set V)) : Set (Hset : Set V)))) →
          (H.induce ((insert cB D : Finset (Hset : Set V)) : Set (Hset : Set V))).IsBipartite →
          ∃ (w : (Hset : Set V)) (q : ℕ), w ∈ D ∧ 1 ≤ (att w.1).card ∧ 1 ≤ q ∧
            ((att w.1).card ≤ d - 2 → 2 * (d - (att w.1).card) - 2 ≤ q) ∧
            ∃ p : H.Walk cB w, p.IsPath ∧ p.length = q ∧ (∀ v ∈ p.support, v ∈ insert cB D) := by
        intro cB D hDne hcBD hDadj hDblk hBbip
        let B := insert cB D
        have hlift_B : ∀ {x y : (B : Set (Hset : Set V))} (p : (H.induce (B : Set (Hset : Set V))).Walk x y),
            p.IsPath → ∃ pH : H.Walk x.1 y.1, pH.IsPath ∧ pH.length = p.length ∧ (∀ v ∈ pH.support, v ∈ B) := by
          intro x y p hp
          refine ⟨liftWalk p, liftWalk_isPath hp, liftWalk_length p, fun v hv => liftWalk_mem_support p hv⟩
        rcases hDblk with hD1 | hB2c
        · obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hD1
          have hwD : w ∈ D := by rw [hw_eq]; exact Finset.mem_singleton_self w
          have hwc : w ≠ cB := fun h => hcBD (h ▸ hwD)
          have hcw_adj : H.Adj cB w := by
            obtain ⟨pw⟩ := hHconn w cB
            cases pw with
            | nil => exact False.elim (hwc rfl)
            | @cons _ u _ hwu _ =>
              rcases hDadj w hwD u hwu with huD | huc
              · rw [hw_eq, Finset.mem_singleton] at huD
                exact False.elim (H.loopless.irrefl _ (huD ▸ hwu))
              · exact (huc ▸ hwu).symm
          have hdeg_le1 : H.degree w ≤ 1 := by
            have hsub : H.neighborFinset w ⊆ {cB} := by
              intro u hu
              have hwu : H.Adj w u := (SimpleGraph.mem_neighborFinset H w u).mp hu
              rcases hDadj w hwD u hwu with huD | huc
              · rw [hw_eq, Finset.mem_singleton] at huD
                exact False.elim (H.loopless.irrefl _ (huD ▸ hwu))
              · exact Finset.mem_singleton.mpr huc
            calc H.degree w = (H.neighborFinset w).card := (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
              _ ≤ ({cB} : Finset (Hset : Set V)).card := Finset.card_le_card hsub
              _ = 1 := Finset.card_singleton _
          have hm_ge : d - 1 ≤ (att w.1).card := by have h1 := hdeg_split w.1 w.2; change d ≤ H.degree w + (att w.1).card at h1; omega
          refine ⟨w, 1, hwD, by omega, le_refl 1, fun h => by omega,
            Walk.cons hcw_adj Walk.nil, by rw [Walk.isPath_def]; simp; exact hwc.symm, rfl, ?_⟩
          intro v hv; simp at hv; rcases hv with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem hwD
        · -- `B` is 2-connected bipartite! Pick `w ∈ D` maximizing `(att w.1).card`!
          obtain ⟨w, hwD, hwmax⟩ := Finset.exists_max_image D (fun u => (att u.1).card) hDne
          have hwc : w ≠ cB := fun h => hcBD (h ▸ hwD)
          -- `1 <= (att w.1).card` since `D` attaches to `C`!
          have hm_pos : 1 ≤ (att w.1).card := by
            let DV : Finset V := D.image Subtype.val
            have hDV_ne : DV.Nonempty := ⟨w.1, Finset.mem_image_of_mem _ hwD⟩
            obtain ⟨u0v, hu0DV, ⟨i0, hi0⟩⟩ := hatt_from_sub DV cB.1
              (fun v hv => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv; exact t.2) hDV_ne
              (fun h => by obtain ⟨t, htD, hteq⟩ := Finset.mem_image.mp h; have : cB = t := Subtype.ext hteq.symm; exact hcBD (by rw [this]; exact htD))
              (fun h => Finset.disjoint_left.mp hHdisj cB.2 h)
              (fun u hu v huv => by
                obtain ⟨t, htD, rfl⟩ := Finset.mem_image.mp hu
                rcases hHcomp t.1 t.2 v huv with hvH | hvC
                · rcases hDadj t htD ⟨v, hvH⟩ huv with hvD | hvc
                  · exact Or.inl (Finset.mem_image_of_mem Subtype.val hvD)
                  · exact Or.inr (Or.inl (congrArg Subtype.val hvc))
                · exact Or.inr (Or.inr hvC))
            obtain ⟨u0, hu0D, rfl⟩ := Finset.mem_image.mp hu0DV
            have := hwmax u0 hu0D
            have h1 : 1 ≤ (att u0.1).card := Finset.card_pos.mpr ⟨i0, hi0⟩
            omega
          by_cases hm_big : d - 1 ≤ (att w.1).card
          · have hBconn : (H.induce (B : Set (Hset : Set V))).Connected := connected_of_isTwoConnected hB2c
            obtain ⟨pw⟩ := hBconn ⟨cB, Finset.mem_insert_self _ _⟩ ⟨w, Finset.mem_insert_of_mem hwD⟩
            let p := pw.toPath
            obtain ⟨pH, hpHp, hpHl, hpHB⟩ := hlift_B p.1 p.2
            have hpos : 1 ≤ p.1.length := by
              cases h : p.1 with
              | nil => exact False.elim (hwc rfl)
              | cons _ _ => simp
            exact ⟨w, p.1.length, hwD, hm_pos, hpos, fun h => by omega, pH, hpHp, hpHl, hpHB⟩
          · obtain ⟨colB, hcolB⟩ := (isBipartite_iff_bool_coloring _).mp hBbip
            let m := (att w.1).card
            have hB3 : 3 ≤ B.card := by rw [← Fintype.card_coe]; exact hB2c.1
            have hdegB : ∀ u : (B : Set (Hset : Set V)),
                u ≠ ⟨cB, Finset.mem_insert_self _ _⟩ → u ≠ ⟨w, Finset.mem_insert_of_mem hwD⟩ →
                (if colB u then d - m else d - m) ≤ (H.induce (B : Set (Hset : Set V))).degree u := by
              intro u huc _
              simp only [ite_self]
              have huD : u.1 ∈ D := by
                rcases Finset.mem_insert.mp (Finset.mem_coe.mp u.2) with h1 | h2
                · exact False.elim (huc (Subtype.ext h1))
                · exact h2
              have hle_m : (att u.1.1).card ≤ m := hwmax u.1 huD
              have hds := hdeg_split u.1.1 u.1.2; change d ≤ H.degree u.1 + (att u.1.1).card at hds
              have hdeq : (H.induce (B : Set (Hset : Set V))).degree u = H.degree u.1 :=
                degree_induce_of_closed H B u.1 u.2 (fun v huv => by
                  rcases hDadj u.1 huD v huv with hvD | hvc
                  · exact Finset.mem_insert_of_mem hvD
                  · exact hvc ▸ Finset.mem_insert_self _ _)
              omega
            obtain ⟨q, hqge, ⟨p, hp, hplen⟩⟩ := bip_xy_path_asym B.card (H.induce (B : Set (Hset : Set V))) colB hcolB
              (Fintype.card_coe B) hB3 ⟨cB, Finset.mem_insert_self _ _⟩ ⟨w, Finset.mem_insert_of_mem hwD⟩
              (fun h => hwc (congrArg Subtype.val h).symm)
              (isTwoConnected_mono (le_addEdge _ _ _) hB2c) (d - m) (d - m) (by omega) (by omega) hdegB
            have hq_ge' : 2 * (d - m) - 2 ≤ q := by
              unfold bipTarget at hqge
              cases hc1' : colB ⟨cB, Finset.mem_insert_self _ _⟩ <;>
              cases hw1' : colB ⟨w, Finset.mem_insert_of_mem hwD⟩ <;>
                (rw [hc1', hw1'] at hqge; simp at hqge; omega)
            obtain ⟨pH, hpHp, hpHl, hpHB⟩ := hlift_B p hp
            exact ⟨w, q, hwD, hm_pos, by omega, fun _ => hq_ge', pH, hpHp, hpHl.trans hplen, hpHB⟩
      obtain ⟨w1, q1, hw1D1, hm1_pos, hq1_pos, hq1_ge, p1, hp1_path, hp1_len, hp1_B1⟩ :=
        hbip_tail c1 D1 hD1ne hc1D1 hD1adj hD1blk h1nb
      obtain ⟨w2, q2, hw2D2, hm2_pos, hq2_pos, hq2_ge, p2, hp2_path, hp2_len, hp2_B2⟩ :=
        hbip_tail c2 D2 hD2ne hc2D2 hD2adj hD2blk h2nb
      set m1 := (att w1.1).card
      set m2 := (att w2.1).card
      by_cases hU2 : 2 ≤ (att w1.1 ∪ att w2.1).card
      · -- Glue `p1.reverse` (`w1 -> c1` in `B1`) + `p_mid` (`c1 -> c2` in `R = univ \ (D1 ∪ D2)`) + `p2` (`c2 -> w2` in `B2`)!
        let R : Finset (Hset : Set V) := Finset.univ \ (D1 ∪ D2)
        have hc1R : c1 ∈ R := by simp [R, hc1D1, hc1D2]
        have hc2R : c2 ∈ R := by simp [R, hc2D1, hc2D2]
        obtain ⟨w_mid⟩ := hR_conn ⟨c1, hc1R⟩ ⟨c2, hc2R⟩
        let pm := w_mid.toPath
        let pmH : H.Walk c1 c2 := liftWalk pm.1
        have hpmH_path : pmH.IsPath := liftWalk_isPath pm.2
        have hpmH_R : ∀ v ∈ pmH.support, v ∈ R := fun v hv => liftWalk_mem_support pm.1 hv
        have h1_path : (p1.reverse.append pmH).IsPath := by
          apply concat_paths_meeting_at_end p1.reverse pmH hp1_path.reverse hpmH_path
          intro v hv1 hvm
          rw [Walk.support_reverse, List.mem_reverse] at hv1
          have hvB1 : v ∈ insert c1 D1 := hp1_B1 v hv1
          have hvR : v ∈ R := hpmH_R v hvm
          rcases Finset.mem_insert.mp hvB1 with rfl | hvD1
          · rfl
          · exact False.elim ((Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_left _ hvD1))
        have hfull_path : ((p1.reverse.append pmH).append p2).IsPath := by
          apply concat_paths_meeting_at_end (p1.reverse.append pmH) p2 h1_path hp2_path
          intro v hv1m hv2
          have hvB2 : v ∈ insert c2 D2 := hp2_B2 v hv2
          rcases Finset.mem_insert.mp hvB2 with rfl | hvD2
          · rfl
          · rw [Walk.support_append, List.mem_append] at hv1m
            rcases hv1m with hv1 | hvm
            · rw [Walk.support_reverse, List.mem_reverse] at hv1
              rcases Finset.mem_insert.mp (hp1_B1 v hv1) with rfl | hvD1
              · exact False.elim (hc1D2 hvD2)
              · exact False.elim (Finset.disjoint_left.mp hdisj12 hvD1 hvD2)
            · exact False.elim ((Finset.mem_sdiff.mp (hpmH_R v (List.tail_subset _ hvm))).2 (Finset.mem_union_right _ hvD2))
        have hfull_len : q1 + q2 ≤ ((p1.reverse.append pmH).append p2).length := by
          simp [Walk.length_append, Walk.length_reverse, hp1_len, hp2_len]
        have hcross : ∀ a ∈ att w1.1, ∀ b ∈ att w2.1, a ≠ b → q1 + q2 + 2 ≤ cycDist L a b := by
          intro a ha b hb hab
          have := hpath_gap ⟨(p1.reverse.append pmH).append p2, hfull_path, rfl⟩ hab ha hb
          omega
        obtain ⟨hF2, hbound⟩ := circle_gap_bound (by omega) (by omega : 2 ≤ q1 + q2 + 2)
          (att w1.1) (att w2.1) (Finset.card_pos.mp hm1_pos) (Finset.card_pos.mp hm2_pos) hU2
          (hatt_dist2 w1) (hatt_dist2 w2) hcross
        simp only [Nat.add_sub_cancel] at hbound
        have hu := Finset.card_union_add_card_inter (att w1.1) (att w2.1)
        set c := (att w1.1 ∩ att w2.1).card
        set F := c + (if (att w1.1 \ att w2.1).Nonempty then 1 else 0) + (if (att w2.1 \ att w1.1).Nonempty then 1 else 0)
        by_cases hm1_big : d - 1 ≤ m1
        · by_cases hm2_big : d - 1 ≤ m2
          · -- Both `m1, m2 >= d - 1`, `g - 2 = q1 + q2 >= 2`!
            by_cases hc_big : d - 1 ≤ c
            · have hmul : 2 * c ≤ (q1 + q2) * F :=
                (Nat.mul_le_mul_right c (by omega : 2 ≤ q1 + q2)).trans (Nat.mul_le_mul_left _ (by omega : c ≤ F))
              omega
            · have h1 : (att w1.1 \ att w2.1).Nonempty := by
                have := Finset.card_sdiff_add_card_inter (att w1.1) (att w2.1); exact Finset.card_pos.mp (by omega)
              have h2 : (att w2.1 \ att w1.1).Nonempty := by
                have := Finset.card_sdiff_add_card_inter (att w2.1) (att w1.1)
                rw [Finset.inter_comm] at this; exact Finset.card_pos.mp (by omega)
              have hF_ge : c + 2 ≤ F := by dsimp [F]; simp only [h1, h2, ↓reduceIte]; omega
              have hmul : 2 * (c + 2) ≤ (q1 + q2) * F :=
                (Nat.mul_le_mul_right (c + 2) (by omega : 2 ≤ q1 + q2)).trans (Nat.mul_le_mul_left _ hF_ge)
              omega
          · -- `m1 >= d - 1`, `m2 <= d - 2`: `q1 + q2 >= 2*(d - m2) - 1 >= 3`!
            have hq2' := hq2_ge (by omega)
            have hc_le : c ≤ m2 := Finset.card_le_card Finset.inter_subset_right
            have h1 : (att w1.1 \ att w2.1).Nonempty := by
              have := Finset.card_sdiff_add_card_inter (att w1.1) (att w2.1); exact Finset.card_pos.mp (by omega)
            have hF_ge : c + 1 ≤ F := by dsimp [F]; simp only [h1, ↓reduceIte]; omega
            by_cases hc0 : c = 0
            · have hmul : (2 * (d - m2) - 1) * 2 ≤ (q1 + q2) * F :=
                (Nat.mul_le_mul_right 2 (by omega)).trans (Nat.mul_le_mul_left _ hF2)
              omega
            · have hmul : (2 * (d - m2) - 1) * (c + 1) ≤ (q1 + q2) * F :=
                (Nat.mul_le_mul_right (c + 1) (by omega)).trans (Nat.mul_le_mul_left _ hF_ge)
              have hge1 : (2 * (d - m2) - 3) * 1 ≤ (2 * (d - m2) - 3) * c := Nat.mul_le_mul_left _ (by omega)
              have hsplit : 2 * c + (2 * (d - m2) - 3) * c + (2 * (d - m2) - 1) = (2 * (d - m2) - 1) * (c + 1) := by
                rw [Nat.mul_add, Nat.mul_one, ← Nat.add_mul]; congr 2; omega
              omega
        · by_cases hm2_big : d - 1 ≤ m2
          · -- Symmetric: `m2 >= d - 1`, `m1 <= d - 2`!
            have hq1' := hq1_ge (by omega)
            have hc_le : c ≤ m1 := Finset.card_le_card Finset.inter_subset_left
            have h2 : (att w2.1 \ att w1.1).Nonempty := by
              have := Finset.card_sdiff_add_card_inter (att w2.1) (att w1.1)
              rw [Finset.inter_comm] at this; exact Finset.card_pos.mp (by omega)
            have hF_ge : c + 1 ≤ F := by dsimp [F]; simp only [h2, ↓reduceIte]; omega
            by_cases hc0 : c = 0
            · have hmul : (2 * (d - m1) - 1) * 2 ≤ (q1 + q2) * F :=
                (Nat.mul_le_mul_right 2 (by omega)).trans (Nat.mul_le_mul_left _ hF2)
              omega
            · have hmul : (2 * (d - m1) - 1) * (c + 1) ≤ (q1 + q2) * F :=
                (Nat.mul_le_mul_right (c + 1) (by omega)).trans (Nat.mul_le_mul_left _ hF_ge)
              have hge1 : (2 * (d - m1) - 3) * 1 ≤ (2 * (d - m1) - 3) * c := Nat.mul_le_mul_left _ (by omega)
              have hsplit : 2 * c + (2 * (d - m1) - 3) * c + (2 * (d - m1) - 1) = (2 * (d - m1) - 1) * (c + 1) := by
                rw [Nat.mul_add, Nat.mul_one, ← Nat.add_mul]; congr 2; omega
              omega
          · -- Both `m1 <= d - 2`, `m2 <= d - 2`: `q1 + q2 >= 2*(d - m1) + 2*(d - m2) - 4 >= 4`!
            have hq1' := hq1_ge (by omega)
            have hq2' := hq2_ge (by omega)
            have hc_le1 : c ≤ m1 := Finset.card_le_card Finset.inter_subset_left
            have hc_le2 : c ≤ m2 := Finset.card_le_card Finset.inter_subset_right
            by_cases hc2' : 2 ≤ c
            · have hmul : (2 * (d - m1) + 2 * (d - m2) - 4) * c ≤ (q1 + q2) * F :=
                (Nat.mul_le_mul_right c (by omega)).trans (Nat.mul_le_mul_left _ (by omega : c ≤ F))
              have hge2 : (2 * (d - m1) + 2 * (d - m2) - 6) * 2 ≤ (2 * (d - m1) + 2 * (d - m2) - 6) * c :=
                Nat.mul_le_mul_left _ hc2'
              have hsplit : 2 * c + (2 * (d - m1) + 2 * (d - m2) - 6) * c = (2 * (d - m1) + 2 * (d - m2) - 4) * c := by
                rw [← Nat.add_mul]; congr 1; omega
              omega
            · have hmul : (2 * (d - m1) + 2 * (d - m2) - 4) * 2 ≤ (q1 + q2) * F :=
                (Nat.mul_le_mul_right 2 (by omega)).trans (Nat.mul_le_mul_left _ hF2)
              omega
      · -- `|att w1 ∪ att w2| = 1`: so `att w1 = att w2 = {a}`, `m1 = m2 = 1`, `q1 >= 2*d - 4`, `q2 >= 2*d - 4`!
        have hm1_eq : m1 = 1 := by
          have := Finset.card_le_card (Finset.subset_union_left (s₁ := att w1.1) (s₂ := att w2.1)); omega
        have hm2_eq : m2 = 1 := by
          have := Finset.card_le_card (Finset.subset_union_right (s₁ := att w1.1) (s₂ := att w2.1)); omega
        obtain ⟨a, ha1⟩ := Finset.card_pos.mp hm1_pos
        obtain ⟨a', ha2⟩ := Finset.card_pos.mp hm2_pos
        have haeq : a' = a := by
          by_contra hne
          have hsub : ({a, a'} : Finset (Fin L)) ⊆ att w1.1 ∪ att w2.1 := by
            intro t ht; simp at ht; rcases ht with rfl | rfl
            · exact Finset.mem_union_left _ ha1
            · exact Finset.mem_union_right _ ha2
          have := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm hne)] at this; omega
        subst a'
        have hq1' : 2 * d - 4 ≤ q1 := by have := hq1_ge (by omega); omega
        have hq2' : 2 * d - 4 ≤ q2 := by have := hq2_ge (by omega); omega
        obtain ⟨u, huH, b, hbu, hba⟩ := hH_att_ne a
        by_cases huD1 : (⟨u, huH⟩ : (Hset : Set V)) ∉ D1
        · obtain ⟨qu, hqu_path, hqu_int⟩ := hpath_avoid_D c1 D1 hc1D1 hD1adj ⟨u, huH⟩ huD1
          have hcat : (qu.append p1).IsPath := by
            apply concat_paths_meeting_at_end qu p1 hqu_path hp1_path
            intro v hvq hv1; exact hqu_int v hvq (hp1_B1 v hv1)
          have hd := hpath_gap ⟨qu.append p1, hcat, rfl⟩ hba hbu ha1
          rw [Walk.length_append, hp1_len] at hd
          unfold cycDist at hd; dsimp only at hd; omega
        · push Not at huD1
          have huD2 : (⟨u, huH⟩ : (Hset : Set V)) ∉ D2 := fun h => Finset.disjoint_left.mp hdisj12 huD1 h
          obtain ⟨qu, hqu_path, hqu_int⟩ := hpath_avoid_D c2 D2 hc2D2 hD2adj ⟨u, huH⟩ huD2
          have hcat : (qu.append p2).IsPath := by
            apply concat_paths_meeting_at_end qu p2 hqu_path hp2_path
            intro v hvq hv2; exact hqu_int v hvq (hp2_B2 v hv2)
          have hd := hpath_gap ⟨qu.append p2, hcat, rfl⟩ hba hbu ha2
          rw [Walk.length_append, hp2_len] at hd
          unfold cycDist at hd; dsimp only at hd; omega

/- ### Section 5: Domino Forbidding Lemmas & Independent Complement (`no_isolated_outside_C`) -/

/-- Standard formula for `(b - a : Fin L).val` matching `cycDist`. -/
private lemma fin_val_sub_eq {L : ℕ} [NeZero L] (a b : Fin L) :
    (b - a).val = (b.val + L - a.val) % L := by
  rw [Fin.val_sub]
  congr 1
  have := a.isLt
  omega

/-- Auxiliary: `Fin.ofNat L a = ⟨a, ha⟩` when `a < L`. -/
private lemma fin_ofNat_eq_mk {L : ℕ} [NeZero L] {a : ℕ} (ha : a < L) :
    Fin.ofNat L a = ⟨a, ha⟩ := by
  ext; simp [Nat.mod_eq_of_lt ha]

/-- Auxiliary: `(i : Fin L) + Fin.ofNat L (j - i).val = j`. -/
private lemma fin_add_ofNat_sub {L : ℕ} [NeZero L] (i j : Fin L) :
    i + Fin.ofNat L (j - i).val = j := by
  have h : Fin.ofNat L (j - i).val = j - i := by ext; simp
  rw [h, add_sub_cancel]

/-- Auxiliary: `(i - j).val = L - (j - i).val` when `i ≠ j`. -/
private lemma fin_val_sub_rev {L : ℕ} [NeZero L] {i j : Fin L} (hij : i ≠ j) :
    (i - j).val = L - (j - i).val := by
  have hpos1 : 0 < (j - i).val := by
    by_contra h0; push Not at h0
    exact hij (sub_eq_zero.mp (Fin.ext (by omega : (j - i).val = 0))).symm
  have hpos2 : 0 < (i - j).val := by
    by_contra h0; push Not at h0
    exact hij (sub_eq_zero.mp (Fin.ext (by omega : (i - j).val = 0)))
  have hsum : (i - j) + (j - i) = 0 := by rw [sub_add_sub_cancel, sub_self]
  have hval := congrArg Fin.val hsum
  simp only [Fin.val_add, Fin.val_zero] at hval
  have hlt1 := (i - j).isLt
  have hlt2 := (j - i).isLt
  have hdvd : L ∣ ((i - j).val + (j - i).val) := Nat.dvd_of_mod_eq_zero hval
  obtain ⟨q, hq⟩ := hdvd
  have hq1 : q = 1 := by nlinarith
  rw [hq1, mul_one] at hq; omega

/-- One-step Domino exclusion: if `f(i) — f(i + x)` is an even-span chord on an even cycle `C`
of length `L ≥ 2*d`, and `1 ≤ r ≤ L/2 - d + 1` with `x + 2*r < L`, then `f(i + 1)` cannot be
adjacent to `f(i + x + 2*r)` (otherwise we get an odd cycle of length `L - (2*r - 1) ≥ 2*d - 1`). -/
theorem domino_step1_forbid {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d L : ℕ} [NeZero L]
    (hd4 : 4 ≤ d) (hLge : 2 * d ≤ L) (hLeven : L % 2 = 0)
    (hnoodd : ∀ L' : ℕ, 2 * d - 1 ≤ L' → L' % 2 = 1 → ¬ (cycleGraph L' ⊑ G))
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1)))
    (i : Fin L) {x r : ℕ}
    (_hx_even : x % 2 = 0) (hx2 : 2 ≤ x) (hx_hi : x + 2 * r < L)
    (hr1 : 1 ≤ r) (hr_hi : r ≤ L / 2 - d + 1)
    (hchord : G.Adj (f i) (f (i + Fin.ofNat L x))) :
    ¬ G.Adj (f (i + 1)) (f (i + Fin.ofNat L (x + 2 * r))) := by
  intro hadj
  set L' := L - (2 * r - 1)
  have hL'ge : 2 * d - 1 ≤ L' := by omega
  have hL'3 : 3 ≤ L' := by omega
  have hL'odd : L' % 2 = 1 := by omega
  have : NeZero L' := ⟨by omega⟩
  let f' : Fin L → V := fun k => f (i + k)
  have hf'inj : Function.Injective f' := fun a b hab => add_left_cancel (hfinj hab)
  have hf'adj : ∀ k : Fin L, G.Adj (f' k) (f' (k + 1)) := fun k => by
    show G.Adj (f (i + k)) (f (i + (k + 1)))
    rw [← add_assoc]; exact hfadj (i + k)
  let idx : ℕ → ℕ := fun n =>
    if n = 0 then 0
    else if n ≤ x then x + 1 - n
    else n + 2 * r - 1
  have hidx_lt : ∀ n : ℕ, n < L' → idx n < L := fun n hn => by
    dsimp only [idx]; split_ifs <;> first | contradiction | omega
  let g : Fin L' → V := fun j => f' ⟨idx j.val, hidx_lt j.val j.isLt⟩
  have hginj : Function.Injective g := by
    intro a b hab
    have hval : idx a.val = idx b.val := congrArg Fin.val (hf'inj hab)
    have ha := a.isLt; have hb := b.isLt
    ext
    dsimp only [idx] at hval
    split_ifs at hval <;> omega
  have hg_eq : ∀ (j : Fin L') (k : ℕ) (hk : k < L), idx j.val = k → g j = f' ⟨k, hk⟩ := by
    intro j k hk h; dsimp only [g]; congr 1; exact Fin.ext h
  have hfin_last : (⟨L - 1, by omega⟩ : Fin L) + 1 = ⟨0, by omega⟩ := by
    ext; simp [Fin.val_add]; rw [show L - 1 + 1 = L by omega, Nat.mod_self]
  have hgadj : ∀ j : Fin L', G.Adj (g j) (g (j + 1)) := by
    intro j
    have hjlt := j.isLt
    by_cases hjL : j.val + 1 = L'
    · have hj1_val : (j + 1 : Fin L').val = 0 := by
        simp [Fin.val_add, hjL]
      have hgj : g j = f' ⟨L - 1, by omega⟩ := hg_eq j (L - 1) (by omega) (by dsimp only [idx]; split_ifs <;> first | contradiction | omega)
      have hgn : g (j + 1) = f' ⟨0, by omega⟩ := hg_eq (j + 1) 0 (by omega) (by rw [hj1_val]; simp [idx])
      rw [hgj, hgn]
      have h := hf'adj ⟨L - 1, by omega⟩
      rwa [hfin_last] at h
    · have hj1_val : (j + 1 : Fin L').val = j.val + 1 := by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : j.val + 1 < L')]
      by_cases hj0 : j.val = 0
      · have hgj : g j = f' ⟨0, by omega⟩ := hg_eq j 0 (by omega) (by rw [hj0]; simp [idx])
        have hgn : g (j + 1) = f' ⟨x, by omega⟩ :=
          hg_eq (j + 1) x (by omega) (by rw [hj1_val]; dsimp only [idx]; split_ifs <;> first | contradiction | omega)
        rw [hgj, hgn]
        have h0 : (⟨0, by omega⟩ : Fin L) = 0 := rfl
        rw [h0, ← fin_ofNat_eq_mk (by omega : x < L)]
        simpa [f'] using hchord
      · by_cases hjx : j.val < x
        · have hgj : g j = f' ⟨x + 1 - j.val, by omega⟩ :=
            hg_eq j (x + 1 - j.val) (by omega) (by dsimp only [idx]; split_ifs <;> first | contradiction | omega)
          have hgn : g (j + 1) = f' ⟨x - j.val, by omega⟩ :=
            hg_eq (j + 1) (x - j.val) (by omega) (by rw [hj1_val]; dsimp only [idx]; split_ifs <;> first | contradiction | omega)
          rw [hgj, hgn]
          have h := (hf'adj ⟨x - j.val, by omega⟩).symm
          have heq : (⟨x - j.val, by omega⟩ : Fin L) + 1 = ⟨x + 1 - j.val, by omega⟩ := by
            ext; simp [Fin.val_add]; rw [show x - j.val + 1 = x + 1 - j.val by omega, Nat.mod_eq_of_lt (by omega)]
          rwa [heq] at h
        · by_cases hjxeq : j.val = x
          · have hgj : g j = f' ⟨1, by omega⟩ :=
              hg_eq j 1 (by omega) (by dsimp only [idx]; split_ifs <;> first | contradiction | omega)
            have hgn : g (j + 1) = f' ⟨x + 2 * r, by omega⟩ :=
              hg_eq (j + 1) (x + 2 * r) (by omega) (by rw [hj1_val]; dsimp only [idx]; split_ifs <;> first | contradiction | omega)
            rw [hgj, hgn]
            have h1 : (⟨1, by omega⟩ : Fin L) = 1 := by ext; simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
            rw [h1, ← fin_ofNat_eq_mk hx_hi]
            exact hadj
          · have hgj : g j = f' ⟨j.val + 2 * r - 1, by omega⟩ :=
              hg_eq j (j.val + 2 * r - 1) (by omega) (by dsimp only [idx]; split_ifs <;> first | contradiction | omega)
            have hgn : g (j + 1) = f' ⟨j.val + 2 * r, by omega⟩ :=
              hg_eq (j + 1) (j.val + 2 * r) (by omega) (by rw [hj1_val]; dsimp only [idx]; split_ifs <;> first | contradiction | omega)
            rw [hgj, hgn]
            have h := hf'adj ⟨j.val + 2 * r - 1, by omega⟩
            have heq : (⟨j.val + 2 * r - 1, by omega⟩ : Fin L) + 1 = ⟨j.val + 2 * r, by omega⟩ := by
              ext; simp [Fin.val_add]; rw [show j.val + 2 * r - 1 + 1 = j.val + 2 * r by omega, Nat.mod_eq_of_lt (by omega)]
            rwa [heq] at h
  exact hnoodd L' hL'ge hL'odd (cycleGraph_le_of_fin hL'3 g hginj hgadj)

/-- Two-step Domino exclusion: if `f(i) — f(i + x)` is an even-span chord on an even cycle `C`
of length `L ≥ 2*d + 2`, and `0 ≤ r ≤ L/2 - d` with `4 ≤ x` and `x + 2*r + 1 < L`, then
`f(i + 2)` cannot be adjacent to `f(i + x + 2*r + 1)` (otherwise we get an odd cycle of length
`L - (2*r + 1) ≥ 2*d - 1`). -/
theorem domino_step2_forbid {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d L : ℕ} [NeZero L]
    (hd4 : 4 ≤ d) (hLge : 2 * d + 2 ≤ L) (hLeven : L % 2 = 0)
    (hnoodd : ∀ L' : ℕ, 2 * d - 1 ≤ L' → L' % 2 = 1 → ¬ (cycleGraph L' ⊑ G))
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1)))
    (i : Fin L) {x r : ℕ}
    (_hx_even : x % 2 = 0) (hx4 : 4 ≤ x) (hx_hi : x + 2 * r + 1 < L)
    (hr_hi : r ≤ L / 2 - d)
    (hchord : G.Adj (f i) (f (i + Fin.ofNat L x))) :
    ¬ G.Adj (f (i + 2)) (f (i + Fin.ofNat L (x + 2 * r + 1))) := by
  intro hadj
  set L' := L - (2 * r + 1)
  have hL'ge : 2 * d - 1 ≤ L' := by omega
  have hL'3 : 3 ≤ L' := by omega
  have hL'odd : L' % 2 = 1 := by omega
  have : NeZero L' := ⟨by omega⟩
  let f' : Fin L → V := fun k => f (i + k)
  have hf'inj : Function.Injective f' := fun a b hab => add_left_cancel (hfinj hab)
  have hf'adj : ∀ k : Fin L, G.Adj (f' k) (f' (k + 1)) := fun k => by
    show G.Adj (f (i + k)) (f (i + (k + 1)))
    rw [← add_assoc]; exact hfadj (i + k)
  let idx : ℕ → ℕ := fun n =>
    if n = 0 then 0
    else if n ≤ x - 1 then x + 1 - n
    else n + 2 * r + 1
  have hidx_lt : ∀ n : ℕ, n < L' → idx n < L := fun n hn => by
    dsimp only [idx]; split_ifs <;> first | contradiction | omega
  let g : Fin L' → V := fun j => f' ⟨idx j.val, hidx_lt j.val j.isLt⟩
  have hginj : Function.Injective g := by
    intro a b hab
    have hval : idx a.val = idx b.val := congrArg Fin.val (hf'inj hab)
    have ha := a.isLt; have hb := b.isLt
    ext
    dsimp only [idx] at hval
    split_ifs at hval <;> omega
  have hg_eq : ∀ (j : Fin L') (k : ℕ) (hk : k < L), idx j.val = k → g j = f' ⟨k, hk⟩ := by
    intro j k hk h; dsimp only [g]; congr 1; exact Fin.ext h
  have hfin_last : (⟨L - 1, by omega⟩ : Fin L) + 1 = ⟨0, by omega⟩ := by
    ext; simp [Fin.val_add]; rw [show L - 1 + 1 = L by omega, Nat.mod_self]
  have hgadj : ∀ j : Fin L', G.Adj (g j) (g (j + 1)) := by
    intro j
    have hjlt := j.isLt
    by_cases hjL : j.val + 1 = L'
    · have hj1_val : (j + 1 : Fin L').val = 0 := by simp [Fin.val_add, hjL]
      have hgj : g j = f' ⟨L - 1, by omega⟩ := hg_eq j (L - 1) (by omega) (by dsimp only [idx]; split_ifs <;> first | contradiction | omega)
      have hgn : g (j + 1) = f' ⟨0, by omega⟩ := hg_eq (j + 1) 0 (by omega) (by rw [hj1_val]; simp [idx])
      rw [hgj, hgn]
      have h := hf'adj ⟨L - 1, by omega⟩
      rwa [hfin_last] at h
    · have hj1_val : (j + 1 : Fin L').val = j.val + 1 := by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : j.val + 1 < L')]
      by_cases hj0 : j.val = 0
      · have hgj : g j = f' ⟨0, by omega⟩ := hg_eq j 0 (by omega) (by rw [hj0]; simp [idx])
        have hgn : g (j + 1) = f' ⟨x, by omega⟩ :=
          hg_eq (j + 1) x (by omega) (by rw [hj1_val]; dsimp only [idx]; split_ifs <;> first | contradiction | omega)
        rw [hgj, hgn]
        have h0 : (⟨0, by omega⟩ : Fin L) = 0 := rfl
        rw [h0, ← fin_ofNat_eq_mk (by omega : x < L)]
        simpa [f'] using hchord
      · by_cases hjx : j.val < x - 1
        · have hgj : g j = f' ⟨x + 1 - j.val, by omega⟩ :=
            hg_eq j (x + 1 - j.val) (by omega) (by dsimp only [idx]; split_ifs <;> first | contradiction | omega)
          have hgn : g (j + 1) = f' ⟨x - j.val, by omega⟩ :=
            hg_eq (j + 1) (x - j.val) (by omega) (by rw [hj1_val]; dsimp only [idx]; split_ifs <;> first | contradiction | omega)
          rw [hgj, hgn]
          have h := (hf'adj ⟨x - j.val, by omega⟩).symm
          have heq : (⟨x - j.val, by omega⟩ : Fin L) + 1 = ⟨x + 1 - j.val, by omega⟩ := by
            ext; simp [Fin.val_add]; rw [show x - j.val + 1 = x + 1 - j.val by omega, Nat.mod_eq_of_lt (by omega)]
          rwa [heq] at h
        · by_cases hjxeq : j.val = x - 1
          · have hgj : g j = f' ⟨2, by omega⟩ :=
              hg_eq j 2 (by omega) (by dsimp only [idx]; split_ifs <;> first | contradiction | omega)
            have hgn : g (j + 1) = f' ⟨x + 2 * r + 1, by omega⟩ :=
              hg_eq (j + 1) (x + 2 * r + 1) (by omega) (by rw [hj1_val]; dsimp only [idx]; split_ifs <;> first | contradiction | omega)
            rw [hgj, hgn]
            have h2 : (⟨2, by omega⟩ : Fin L) = 2 := by ext; simp [Nat.mod_eq_of_lt (by omega : 2 < L)]
            rw [h2, ← fin_ofNat_eq_mk hx_hi]
            exact hadj
          · have hgj : g j = f' ⟨j.val + 2 * r + 1, by omega⟩ :=
              hg_eq j (j.val + 2 * r + 1) (by omega) (by dsimp only [idx]; split_ifs <;> first | contradiction | omega)
            have hgn : g (j + 1) = f' ⟨j.val + 2 * r + 2, by omega⟩ :=
              hg_eq (j + 1) (j.val + 2 * r + 2) (by omega) (by rw [hj1_val]; dsimp only [idx]; split_ifs <;> first | contradiction | omega)
            rw [hgj, hgn]
            have h := hf'adj ⟨j.val + 2 * r + 1, by omega⟩
            have heq : (⟨j.val + 2 * r + 1, by omega⟩ : Fin L) + 1 = ⟨j.val + 2 * r + 2, by omega⟩ := by
              ext; simp [Fin.val_add]; rw [Nat.mod_eq_of_lt (by omega)]
            rwa [heq] at h
  exact hnoodd L' hL'ge hL'odd (cycleGraph_le_of_fin hL'3 g hginj hgadj)

/-- Cardinality of the even/odd halves of `Fin L` when `L` is even. -/
private lemma card_fin_parity {L : ℕ} (hLeven : L % 2 = 0) :
    (Finset.univ.filter (fun i : Fin L => i.val % 2 = 0)).card = L / 2 ∧
    (Finset.univ.filter (fun i : Fin L => i.val % 2 = 1)).card = L / 2 := by
  let E := Finset.univ.filter (fun i : Fin L => i.val % 2 = 0)
  let O := Finset.univ.filter (fun i : Fin L => i.val % 2 = 1)
  have hE : E = (Finset.range (L / 2)).attach.image
      (fun k => (⟨2 * k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin L)) := by
    ext i; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists]
    constructor
    · intro hi; refine ⟨i.val / 2, Finset.mem_range.mpr (by omega), ?_⟩; ext; dsimp; omega
    · rintro ⟨k, hk, rfl⟩; dsimp; omega
  have hO : O = (Finset.range (L / 2)).attach.image
      (fun k => (⟨2 * k.1 + 1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin L)) := by
    ext i; simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists]
    constructor
    · intro hi; refine ⟨i.val / 2, Finset.mem_range.mpr (by omega), ?_⟩; ext; dsimp; omega
    · rintro ⟨k, hk, rfl⟩; dsimp; omega
  constructor
  · change E.card = L / 2
    rw [hE, Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (by have := congrArg Fin.val hab; dsimp at this; omega))]
    simp
  · change O.card = L / 2
    rw [hO, Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (by have := congrArg Fin.val hab; dsimp at this; omega))]
    simp

set_option maxHeartbeats 800000 in
/-- If `C` is a longest cycle of even length `L ∈ [2*d, 4*d - 8]` in a non-bipartite graph `G`
with `δ(G) ≥ d ≥ 4` and no odd cycle `≥ 2*d - 1`, then `V \ V(C)` cannot be a nonempty
independent set. -/
theorem no_isolated_outside_C {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnb : ¬ G.IsBipartite)
    {d L : ℕ} [NeZero L]
    (hd4 : 4 ≤ d) (hLge : 2 * d ≤ L) (hLle : L ≤ 4 * d - 8) (hLeven : L % 2 = 0)
    (hdeg : ∀ v : V, d ≤ G.degree v)
    (hmax : ∀ L' : ℕ, L < L' → ¬ (cycleGraph L' ⊑ G))
    (hnoodd : ∀ L' : ℕ, 2 * d - 1 ≤ L' → L' % 2 = 1 → ¬ (cycleGraph L' ⊑ G))
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1)))
    (hI_ne : (Finset.univ \ Finset.univ.image f).Nonempty)
    (hI_indep : ∀ u ∈ Finset.univ \ Finset.univ.image f,
      ∀ v ∈ Finset.univ \ Finset.univ.image f, ¬ G.Adj u v) :
    False := by
  classical
  let C : Finset V := Finset.univ.image f
  let I : Finset V := Finset.univ \ C
  let att : V → Finset (Fin L) := fun w => Finset.univ.filter (fun i : Fin L => G.Adj w (f i))
  have hatt_card : ∀ w ∈ I, d ≤ (att w).card := by
    intro w hwI
    have hsub : G.neighborFinset w ⊆ (att w).image f := by
      intro v hv
      have huv : G.Adj w v := (G.mem_neighborFinset w v).mp hv
      have hvC : v ∈ C := by
        by_contra hvnot
        exact hI_indep w hwI v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvnot⟩) huv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvC
      exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
    calc d ≤ G.degree w := hdeg w
      _ = (G.neighborFinset w).card := (G.card_neighborFinset_eq_degree (v := w)).symm
      _ ≤ ((att w).image f).card := Finset.card_le_card hsub
      _ = (att w).card := Finset.card_image_of_injective _ hfinj
  have hatt_dist2 : ∀ w ∈ I, ∀ a ∈ att w, ∀ b ∈ att w, a ≠ b → 2 ≤ cycDist L a b := by
    intro w hwI a ha b hb hab
    have hwa : G.Adj w (f a) := (Finset.mem_filter.mp ha).2
    have hwb : G.Adj w (f b) := (Finset.mem_filter.mp hb).2
    have hwC : w ∉ C := (Finset.mem_sdiff.mp hwI).2
    let p : G.Walk (f a) (f b) := Walk.cons hwa.symm (Walk.cons hwb Walk.nil)
    have hp : p.IsPath := by
      rw [Walk.isPath_def]
      change [f a, w, f b].Nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨fun h => hwC (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ a)),
        fun h => hab (hfinj h)⟩, fun (h : w = f b) => hwC (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ b))⟩
    have hint : ∀ v ∈ p.support, v ∈ C → v = f a ∨ v = f b := by
      intro v hv hvC
      change v ∈ [f a, w, f b] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact False.elim (hwC hvC)
      · exact Or.inr rfl
    have hgap := c_path_long_gap (by omega) hmax f hfinj hfadj hab p hp hint
    have hplen : p.length = 2 := rfl
    omega
  -- Claim 5.1: every `w ∈ I` attaches strictly to one parity of `Fin L`
  have hsingle_parity : ∀ w ∈ I, (∀ a ∈ att w, a.val % 2 = 0) ∨ (∀ a ∈ att w, a.val % 2 = 1) := by
    intro w hwI
    let A := (att w).filter (fun i : Fin L => i.val % 2 = 0)
    let B := (att w).filter (fun i : Fin L => i.val % 2 = 1)
    by_cases hAne : A.Nonempty
    · by_cases hBne : B.Nonempty
      · exfalso
        have hAB : A ∪ B = att w := by
          ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases h0 : i.val % 2 = 0
            · exact Or.inl ⟨h, h0⟩
            · exact Or.inr ⟨h, by omega⟩
        have hU2 : 2 ≤ (A ∪ B).card := by rw [hAB]; have := hatt_card w hwI; omega
        have hcross : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → L - 2 * d + 5 ≤ cycDist L a b := by
          intro a ha b hb hab
          have ha_att : a ∈ att w := (Finset.mem_filter.mp ha).1
          have hb_att : b ∈ att w := (Finset.mem_filter.mp hb).1
          have ha0 : a.val % 2 = 0 := (Finset.mem_filter.mp ha).2
          have hb1 : b.val % 2 = 1 := (Finset.mem_filter.mp hb).2
          have hwa : G.Adj w (f a) := (Finset.mem_filter.mp ha_att).2
          have hwb : G.Adj w (f b) := (Finset.mem_filter.mp hb_att).2
          have hwC : w ∉ C := (Finset.mem_sdiff.mp hwI).2
          let p : G.Walk (f a) (f b) := Walk.cons hwa.symm (Walk.cons hwb Walk.nil)
          have hp : p.IsPath := by
            rw [Walk.isPath_def]; change [f a, w, f b].Nodup
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
            exact ⟨⟨fun h => hwC (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ a)),
              fun h => hab (hfinj h)⟩, fun (h : w = f b) => hwC (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ b))⟩
          have hint : ∀ v ∈ p.support, v ∈ C → v = f a ∨ v = f b := by
            intro v hv hvC; change v ∈ [f a, w, f b] at hv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact False.elim (hwC hvC)
            · exact Or.inr rfl
          have hbad : ((b.val + L - a.val) % L + p.length) % 2 = 1 := by
            change ((b.val + L - a.val) % L + 2) % 2 = 1
            have hmod : ((b.val + L - a.val) % L) % 2 = (b.val + L - a.val) % 2 := by
              rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hLeven)]
            have haL := a.isLt; have hbL := b.isLt
            omega
          have hbnd := (bad_C_path_bounds (by omega) hLge hLeven hnoodd f hfinj hfadj hab p hp hint hbad).2.2
          have hplen : p.length = 2 := rfl
          omega
        obtain ⟨hF2, hbound⟩ := circle_gap_bound (by omega) (by omega : 2 ≤ L - 2 * d + 5)
          A B hAne hBne hU2
          (fun a1 ha1 a2 ha2 hne => hatt_dist2 w hwI a1 (Finset.mem_filter.mp ha1).1 a2 (Finset.mem_filter.mp ha2).1 hne)
          (fun b1 hb1 b2 hb2 hne => hatt_dist2 w hwI b1 (Finset.mem_filter.mp hb1).1 b2 (Finset.mem_filter.mp hb2).1 hne)
          hcross
        have hmul : (L - 2 * d + 5 - 2) * 2 ≤ (L - 2 * d + 5 - 2) *
            ((A ∩ B).card + (if (A \ B).Nonempty then 1 else 0) + (if (B \ A).Nonempty then 1 else 0)) :=
          Nat.mul_le_mul_left _ hF2
        rw [hAB] at hbound
        have hd_le := hatt_card w hwI
        omega
      · left
        intro a ha
        by_contra hnot
        exact hBne ⟨a, Finset.mem_filter.mpr ⟨ha, by omega⟩⟩
    · right
      intro a ha
      by_contra hnot
      exact hAne ⟨a, Finset.mem_filter.mpr ⟨ha, by omega⟩⟩
  -- Claim 5.2: all `w ∈ I` attach to the SAME parity
  have hsame_parity : (∀ w ∈ I, ∀ a ∈ att w, a.val % 2 = 0) ∨ (∀ w ∈ I, ∀ a ∈ att w, a.val % 2 = 1) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨w1, hw1I, a0, ha0, ha0_odd⟩, ⟨w2, hw2I, b0, hb0, hb0_even⟩⟩ := hboth
    have hw1_odd : ∀ a ∈ att w1, a.val % 2 = 1 :=
      (hsingle_parity w1 hw1I).resolve_left (fun h => ha0_odd (h a0 ha0))
    have hw2_even : ∀ a ∈ att w2, a.val % 2 = 0 :=
      (hsingle_parity w2 hw2I).resolve_right (fun h => hb0_even (h b0 hb0))
    have hw12 : w1 ≠ w2 := by
      intro heq; subst heq; have h1 := hw1_odd a0 ha0; have h2 := hw2_even a0 ha0; omega
    let A := att w2
    let B := att w1
    let A1 : Finset (Fin L) := A.image (· + 1)
    have hA1_odd : ∀ x ∈ A1, x.val % 2 = 1 := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      have hae := hw2_even a ha
      have haL := a.isLt
      have : (a + 1 : Fin L).val = a.val + 1 := by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : a.val + 1 < L)]
      omega
    have hinter_le1 : (A1 ∩ B).card ≤ 1 := by
      by_contra hgt1
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (A1 ∩ B).card)
      obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1
      obtain ⟨a', ha'A, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).1
      have ha1B : a + 1 ∈ B := (Finset.mem_inter.mp hx).2
      have ha'1B : a' + 1 ∈ B := (Finset.mem_inter.mp hy).2
      have haa' : a ≠ a' := fun h => hxy (by rw [h])
      let f' : Fin L → V := fun j => f (a + j)
      have hf'inj : Function.Injective f' := fun u v huv => add_left_cancel (hfinj huv)
      have hf'adj : ∀ j : Fin L, G.Adj (f' j) (f' (j + 1)) := fun j => by
        show G.Adj (f (a + j)) (f (a + (j + 1)))
        rw [← add_assoc]; exact hfadj (a + j)
      set k := (a' - a).val
      have hk_even : k % 2 = 0 := by
        have hae := hw2_even a haA; have ha'e := hw2_even a' ha'A
        have haL := a.isLt; have ha'L := a'.isLt
        have hkval : k = (a'.val + L - a.val) % L := fin_val_sub_eq a a'
        have hmod : ((a'.val + L - a.val) % L) % 2 = (a'.val + L - a.val) % 2 := by
          rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hLeven)]
        omega
      have hk_pos : 0 < k := by
        by_contra h0; push Not at h0
        exact haa' (sub_eq_zero.mp (Fin.ext (by omega : (a' - a).val = 0))).symm
      have hk2 : 2 ≤ k := by omega
      have hk_le : k ≤ L - 2 := by have := (a' - a).isLt; omega
      have hfk : f' ⟨k, by omega⟩ = f a' := by
        show f (a + (a' - a)) = f a'; rw [add_sub_cancel]
      have hfk1 : f' ⟨k + 1, by omega⟩ = f (a' + 1) := by
        have h1 : (⟨k + 1, by omega⟩ : Fin L) = (a' - a) + 1 := by
          ext; simp [Fin.val_add, k, Nat.mod_eq_of_lt (by omega : k + 1 < L)]
        show f (a + ⟨k + 1, by omega⟩) = f (a' + 1)
        rw [h1, ← add_assoc, add_sub_cancel]
      have : NeZero (L + 2) := ⟨by omega⟩
      let gNat : ℕ → V := fun n =>
        if n = 0 then w2
        else if n ≤ k then f' ⟨k + 1 - n, by omega⟩
        else if n = k + 1 then w1
        else f' ⟨(n - 1) % L, Nat.mod_lt _ (by omega)⟩
      let g : Fin (L + 2) → V := fun j => gNat j.val
      have hw1C : w1 ∉ C := (Finset.mem_sdiff.mp hw1I).2
      have hw2C : w2 ∉ C := (Finset.mem_sdiff.mp hw2I).2
      have hf'C : ∀ t : Fin L, f' t ∈ C := fun t => Finset.mem_image_of_mem f (Finset.mem_univ (a + t))
      have hginj : Function.Injective g := by
        intro u v huv
        have huL := u.isLt; have hvL := v.isLt
        ext
        dsimp only [g, gNat] at huv
        split_ifs at huv with hu0 hv0 huk hvk hu1 hv1 hvk' hu1' hv1'
        · omega
        · exact False.elim (hw2C (huv ▸ hf'C _))
        · exact False.elim (hw12 huv.symm)
        · exact False.elim (hw2C (huv ▸ hf'C _))
        · exact False.elim (hw2C (huv.symm ▸ hf'C _))
        · have := congrArg Fin.val (hf'inj huv); dsimp at this; omega
        · exact False.elim (hw1C (huv.symm ▸ hf'C _))
        · have := congrArg Fin.val (hf'inj huv); dsimp at this
          by_cases hvE : v.val = L + 1
          · rw [hvE, show L + 1 - 1 = L by omega, Nat.mod_self] at this; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        · exact False.elim (hw12 huv)
        · exact False.elim (hw1C (huv ▸ hf'C _))
        · omega
        · exact False.elim (hw1C (huv ▸ hf'C _))
        · exact False.elim (hw2C (huv.symm ▸ hf'C _))
        · have := congrArg Fin.val (hf'inj huv); dsimp at this
          by_cases huE : u.val = L + 1
          · rw [huE, show L + 1 - 1 = L by omega, Nat.mod_self] at this; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        · exact False.elim (hw1C (huv.symm ▸ hf'C _))
        · have := congrArg Fin.val (hf'inj huv); dsimp at this
          by_cases huE : u.val = L + 1 <;> by_cases hvE : v.val = L + 1
          · omega
          · rw [huE, show L + 1 - 1 = L by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at this; omega
          · rw [hvE, show L + 1 - 1 = L by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at this; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
      have hfin_last : (⟨L - 1, by omega⟩ : Fin L) + 1 = ⟨0, by omega⟩ := by
        ext; simp [Fin.val_add]; rw [show L - 1 + 1 = L by omega, Nat.mod_self]
      have hgadj : ∀ j : Fin (L + 2), G.Adj (g j) (g (j + 1)) := by
        intro j
        have hjlt := j.isLt
        by_cases hjL : j.val = L + 1
        · have hj1_val : (j + 1 : Fin (L + 2)).val = 0 := by simp [Fin.val_add, hjL]
          have hgj : g j = f' ⟨0, by omega⟩ := by
            show gNat j.val = _; dsimp only [gNat]; split_ifs <;> first | contradiction | omega | skip
            apply congrArg f'; ext; dsimp; rw [hjL, show L + 1 - 1 = L by omega, Nat.mod_self]
          have hgn : g (j + 1) = w2 := by show gNat (j + 1).val = _; rw [hj1_val]; simp [gNat]
          rw [hgj, hgn]
          have : f' ⟨0, by omega⟩ = f a := by show f (a + 0) = f a; rw [add_zero]
          rw [this]; exact ((Finset.mem_filter.mp haA).2).symm
        · have hj1_val : (j + 1 : Fin (L + 2)).val = j.val + 1 := by
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : j.val + 1 < L + 2)]
          by_cases hj0 : j.val = 0
          · have hgj : g j = w2 := by show gNat j.val = _; rw [hj0]; simp [gNat]
            have hgn : g (j + 1) = f' ⟨k, by omega⟩ := by
              show gNat (j + 1).val = _; rw [hj1_val]; dsimp only [gNat]; split_ifs <;> first | contradiction | omega | skip
              apply congrArg f'; ext; dsimp; omega
            rw [hgj, hgn, hfk]; exact (Finset.mem_filter.mp ha'A).2
          · by_cases hjk : j.val < k
            · have hgj : g j = f' ⟨k + 1 - j.val, by omega⟩ := by
                show gNat j.val = _; dsimp only [gNat]; split_ifs <;> first | contradiction | rfl | omega
              have hgn : g (j + 1) = f' ⟨k - j.val, by omega⟩ := by
                show gNat (j + 1).val = _; rw [hj1_val]; dsimp only [gNat]; split_ifs <;> first | contradiction | omega | skip
                apply congrArg f'; ext; dsimp; omega
              rw [hgj, hgn]
              have h := (hf'adj ⟨k - j.val, by omega⟩).symm
              have heq : (⟨k - j.val, by omega⟩ : Fin L) + 1 = ⟨k + 1 - j.val, by omega⟩ := by
                ext; simp [Fin.val_add]; rw [show k - j.val + 1 = k + 1 - j.val by omega, Nat.mod_eq_of_lt (by omega)]
              rwa [heq] at h
            · by_cases hjkeq : j.val = k
              · have hgj : g j = f' ⟨1, by omega⟩ := by
                  show gNat j.val = _; dsimp only [gNat]; split_ifs <;> first | contradiction | omega | skip
                  apply congrArg f'; ext; dsimp; omega
                have hgn : g (j + 1) = w1 := by
                  show gNat (j + 1).val = _; rw [hj1_val]; dsimp only [gNat]; split_ifs <;> first | contradiction | rfl | omega
                rw [hgj, hgn]
                have h1 : f' ⟨1, by omega⟩ = f (a + 1) := by
                  show f (a + ⟨1, by omega⟩) = f (a + 1)
                  congr 2; ext; simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
                rw [h1]; exact ((Finset.mem_filter.mp ha1B).2).symm
              · by_cases hjk1 : j.val = k + 1
                · have hgj : g j = w1 := by show gNat j.val = _; dsimp only [gNat]; split_ifs <;> first | contradiction | rfl | omega
                  have hgn : g (j + 1) = f' ⟨k + 1, by omega⟩ := by
                    show gNat (j + 1).val = _; rw [hj1_val]; dsimp only [gNat]; split_ifs <;> first | contradiction | omega | skip
                    apply congrArg f'; ext; dsimp; rw [hjk1, Nat.mod_eq_of_lt (by omega)]
                  rw [hgj, hgn, hfk1]; exact (Finset.mem_filter.mp ha'1B).2
                · by_cases hjL0 : j.val = L
                  · have hgj : g j = f' ⟨L - 1, by omega⟩ := by
                      show gNat j.val = _; dsimp only [gNat]; split_ifs <;> first | contradiction | omega | skip
                      apply congrArg f'; ext; dsimp; rw [hjL0, Nat.mod_eq_of_lt (by omega)]
                    have hgn : g (j + 1) = f' ⟨0, by omega⟩ := by
                      show gNat (j + 1).val = _; rw [hj1_val]; dsimp only [gNat]; split_ifs <;> first | contradiction | omega | skip
                      apply congrArg f'; ext; dsimp; rw [hjL0]; exact Nat.mod_self L
                    rw [hgj, hgn]
                    have h := hf'adj ⟨L - 1, by omega⟩
                    rwa [hfin_last] at h
                  · have hgj : g j = f' ⟨j.val - 1, by omega⟩ := by
                      show gNat j.val = _; dsimp only [gNat]; split_ifs <;> first | contradiction | omega | skip
                      apply congrArg f'; ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
                    have hgn : g (j + 1) = f' ⟨j.val, by omega⟩ := by
                      show gNat (j + 1).val = _; rw [hj1_val]; dsimp only [gNat]; split_ifs <;> first | contradiction | omega | skip
                      apply congrArg f'; ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
                    rw [hgj, hgn]
                    have h := hf'adj ⟨j.val - 1, by omega⟩
                    have heq : (⟨j.val - 1, by omega⟩ : Fin L) + 1 = ⟨j.val, by omega⟩ := by
                      ext; simp [Fin.val_add]; rw [show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt (by omega)]
                    rwa [heq] at h
      exact hmax (L + 2) (by omega) (cycleGraph_le_of_fin (by omega) g hginj hgadj)
    have hA1_card : A1.card = A.card :=
      Finset.card_image_of_injective _ (fun x y hxy => add_right_cancel hxy)
    have hsub_odd : A1 ∪ B ⊆ Finset.univ.filter (fun i : Fin L => i.val % 2 = 1) := by
      intro i hi
      rcases Finset.mem_union.mp hi with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA1_odd i h1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1_odd i h2⟩
    have hU_le : (A1 ∪ B).card ≤ L / 2 := by
      calc (A1 ∪ B).card ≤ (Finset.univ.filter (fun i : Fin L => i.val % 2 = 1)).card := Finset.card_le_card hsub_odd
        _ = L / 2 := (card_fin_parity hLeven).2
    have hu := Finset.card_union_add_card_inter A1 B
    have hd1 : d ≤ B.card := hatt_card w1 hw1I
    have hd2 : d ≤ A.card := hatt_card w2 hw2I
    omega
  -- Claim 5.3: WLOG shift `f` by 0 or 1 so ALL `w ∈ I` attach ONLY to EVEN indices of `f0`
  have hshift : ∃ f0 : Fin L → V, Function.Injective f0 ∧
      (∀ i : Fin L, G.Adj (f0 i) (f0 (i + 1))) ∧
      Finset.univ.image f0 = C ∧
      (∀ w ∈ I, ∀ i : Fin L, G.Adj w (f0 i) → i.val % 2 = 0) := by
    rcases hsame_parity with heven | hodd
    · exact ⟨f, hfinj, hfadj, rfl, fun w hwI i hi => heven w hwI i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩
    · refine ⟨fun i => f (i + 1), fun a b hab => add_right_cancel (hfinj hab), fun i => hfadj (i + 1), ?_, ?_⟩
      · ext v; simp only [C, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => ⟨i + 1, hi⟩, fun ⟨i, hi⟩ => ⟨i - 1, by rwa [sub_add_cancel]⟩⟩
      · intro w hwI i hi
        have h1 := hodd w hwI (i + 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        have hiL := i.isLt
        by_cases hiL1 : i.val + 1 < L
        · have : (i + 1 : Fin L).val = i.val + 1 := by simp [Fin.val_add, Nat.mod_eq_of_lt hiL1]
          omega
        · have : (i + 1 : Fin L).val = 0 := by
            simp [Fin.val_add]; rw [show i.val + 1 = L by omega, Nat.mod_self]
          omega
  obtain ⟨f0, hf0inj, hf0adj, hf0img, hI_even⟩ := hshift
  obtain ⟨w0, hw0I⟩ := hI_ne
  -- Claim 5.4: no odd-chord between two Odd vertices on `f0`
  have hno_odd_chord : ∀ i j : Fin L, i.val % 2 = 1 → j.val % 2 = 1 → ¬ G.Adj (f0 i) (f0 j) := by
    intro i j hi1 hj1 hadj_ij
    have hij : i ≠ j := fun h => G.ne_of_adj hadj_ij (congrArg f0 h)
    have hiL := i.isLt; have hjL := j.isLt
    let s : Fin L := ⟨i.val - 1, by omega⟩
    have hs_even : s.val % 2 = 0 := by dsimp [s]; omega
    let f1 : Fin L → V := fun k => f0 (s + k)
    have hf1inj : Function.Injective f1 := fun a b hab => add_left_cancel (hf0inj hab)
    have hf1adj : ∀ k : Fin L, G.Adj (f1 k) (f1 (k + 1)) := fun k => by
      show G.Adj (f0 (s + k)) (f0 (s + (k + 1))); rw [← add_assoc]; exact hf0adj (s + k)
    have hf1img : Finset.univ.image f1 = C := by
      rw [← hf0img]; ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨k, hk⟩ => ⟨s + k, hk⟩, fun ⟨k, hk⟩ => ⟨k - s, by show f0 (s + (k - s)) = v; rw [add_comm, sub_add_cancel]; exact hk⟩⟩
    have hf1_even : ∀ k : Fin L, G.Adj w0 (f1 k) → k.val % 2 = 0 := by
      intro k hk
      have hsk := hI_even w0 hw0I (s + k) hk
      have hmod : ((s.val + k.val) % L) % 2 = (s.val + k.val) % 2 := by
        rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hLeven)]
      change (s.val + k.val) % L % 2 = 0 at hsk
      omega
    have hf1_1 : f1 ⟨1, by omega⟩ = f0 i := by
      show f0 (s + ⟨1, by omega⟩) = f0 i
      congr 1; ext; simp [Fin.val_add, s, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hiL]
    set t := (j - i).val
    have ht_even : t % 2 = 0 := by
      have hval : t = (j.val + L - i.val) % L := fin_val_sub_eq i j
      have hmod : ((j.val + L - i.val) % L) % 2 = (j.val + L - i.val) % 2 := by
        rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hLeven)]
      omega
    have ht_pos : 0 < t := by
      by_contra h0; push Not at h0
      exact hij (sub_eq_zero.mp (Fin.ext (by omega : (j - i).val = 0))).symm
    have ht2 : 2 ≤ t := by omega
    have ht_le : t ≤ L - 2 := by have := (j - i).isLt; omega
    have hf1_1t : f1 ⟨t + 1, by omega⟩ = f0 j := by
      show f0 (s + ⟨t + 1, by omega⟩) = f0 j
      congr 1
      have h1 : s + ⟨1, by omega⟩ = i := by
        ext; simp [Fin.val_add, s, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hiL]
      have h2 : (⟨t + 1, by omega⟩ : Fin L) = ⟨1, by omega⟩ + (j - i) := by
        ext; simp [Fin.val_add, t, show 1 + t = t + 1 by omega, Nat.mod_eq_of_lt (by omega : t + 1 < L)]
      rw [h2, ← add_assoc, h1, add_sub_cancel]
    have hchord1 : G.Adj (f1 ⟨1, by omega⟩) (f1 ⟨t + 1, by omega⟩) := by rwa [hf1_1, hf1_1t]
    have ht_bounds : L - 2 * d + 4 ≤ t ∧ t ≤ 2 * d - 4 := by
      let p : G.Walk (f1 ⟨1, by omega⟩) (f1 ⟨t + 1, by omega⟩) := Walk.cons hchord1 Walk.nil
      have hp : p.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hchord1])
      have hint : ∀ v ∈ p.support, v ∈ Finset.univ.image f1 → v = f1 ⟨1, by omega⟩ ∨ v = f1 ⟨t + 1, by omega⟩ := by
        intro v hv _; change v ∈ [f1 ⟨1, by omega⟩, f1 ⟨t + 1, by omega⟩] at hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; exact hv
      have hne1 : (⟨1, by omega⟩ : Fin L) ≠ ⟨t + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hmod_t : (t + 1 + L - 1) % L = t := by
        rw [show t + 1 + L - 1 = t + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t < L)]
      have hbad : (((⟨t + 1, by omega⟩ : Fin L).val + L - (⟨1, by omega⟩ : Fin L).val) % L + p.length) % 2 = 1 := by
        change ((t + 1 + L - 1) % L + 1) % 2 = 1
        rw [hmod_t]; omega
      have hbnd := (bad_C_path_bounds (by omega) hLge hLeven hnoodd f1 hf1inj hf1adj hne1 p hp hint hbad).2.2
      have hcd : cycDist L ⟨1, by omega⟩ ⟨t + 1, by omega⟩ = min t (L - t) := by
        unfold cycDist; dsimp only; rw [hmod_t]
      have hplen : p.length = 1 := rfl
      rw [hcd, hplen] at hbnd
      omega
    let A0 : Finset (Fin L) := Finset.univ.filter (fun k : Fin L => G.Adj w0 (f1 k))
    have hA0_card : d ≤ A0.card := by
      have hsub : G.neighborFinset w0 ⊆ A0.image f1 := by
        intro v hv
        have huv : G.Adj w0 v := (G.mem_neighborFinset w0 v).mp hv
        have hvC : v ∈ Finset.univ.image f1 := by
          rw [hf1img]; by_contra hvnot
          exact hI_indep w0 hw0I v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvnot⟩) huv
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hvC
        exact Finset.mem_image_of_mem f1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
      calc d ≤ G.degree w0 := hdeg w0
        _ = (G.neighborFinset w0).card := (G.card_neighborFinset_eq_degree (v := w0)).symm
        _ ≤ (A0.image f1).card := Finset.card_le_card hsub
        _ = A0.card := Finset.card_image_of_injective _ hf1inj
    let pos : Fin L → ℕ := fun k => if k.val = 0 then L else k.val
    have hpos_inj : Function.Injective pos := by
      intro a b hab; have := a.isLt; have := b.isLt; ext; dsimp only [pos] at hab; split_ifs at hab <;> omega
    let P : Finset ℕ := A0.image pos
    have hP_card : d ≤ P.card := by rw [Finset.card_image_of_injective _ hpos_inj]; exact hA0_card
    have hP_prop : ∀ e ∈ P, e % 2 = 0 ∧ 2 ≤ e ∧ e ≤ L ∧ G.Adj w0 (f1 ⟨e % L, Nat.mod_lt _ (by omega)⟩) := by
      intro e he
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
      have hadj_k : G.Adj w0 (f1 k) := (Finset.mem_filter.mp hk).2
      have hk_even : k.val % 2 = 0 := hf1_even k hadj_k
      have hkL := k.isLt
      dsimp only [pos]
      split_ifs with hk0
      · refine ⟨hLeven, by omega, le_refl L, ?_⟩
        have : (⟨L % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = k := by ext; simp [hk0]
        rwa [this]
      · refine ⟨hk_even, by omega, by omega, ?_⟩
        have : (⟨k.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = k := by ext; simp [Nat.mod_eq_of_lt hkL]
        rwa [this]
    let P1 := P.filter (· ≤ t)
    let P2 := P.filter (t < ·)
    have hP_split : P1.card + P2.card = P.card := by
      have hdisj : Disjoint P1 P2 := Finset.disjoint_left.mpr (fun x h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
      have hu : P1 ∪ P2 = P := by
        ext x; simp only [P1, P2, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hx : x ≤ t
          · exact Or.inl ⟨h, hx⟩
          · exact Or.inr ⟨h, by omega⟩
      rw [← Finset.card_union_of_disjoint hdisj, hu]
    have hP1_le : P1.card ≤ t / 2 := by
      have hsub : P1 ⊆ (Finset.Icc 1 (t / 2)).image (2 * ·) := by
        intro e he
        have heP := (Finset.mem_filter.mp he).1
        have het := (Finset.mem_filter.mp he).2
        have ⟨he0, he2, _, _⟩ := hP_prop e heP
        exact Finset.mem_image.mpr ⟨e / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      calc P1.card ≤ ((Finset.Icc 1 (t / 2)).image (2 * ·)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (t / 2)).card := Finset.card_image_le
        _ = t / 2 := by simp
    have hP2_le : P2.card ≤ (L - t) / 2 := by
      have hsub : P2 ⊆ (Finset.Icc (t / 2 + 1) (L / 2)).image (2 * ·) := by
        intro e he
        have heP := (Finset.mem_filter.mp he).1
        have het := (Finset.mem_filter.mp he).2
        have ⟨he0, _, heL, _⟩ := hP_prop e heP
        exact Finset.mem_image.mpr ⟨e / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      calc P2.card ≤ ((Finset.Icc (t / 2 + 1) (L / 2)).image (2 * ·)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc (t / 2 + 1) (L / 2)).card := Finset.card_image_le
        _ = (L - t) / 2 := by rw [Nat.card_Icc]; omega
    have hP1_ne : P1.Nonempty := Finset.card_pos.mp (by omega)
    have hP2_ne : P2.Nonempty := Finset.card_pos.mp (by omega)
    have hw0C : w0 ∉ Finset.univ.image f1 := by rw [hf1img]; exact (Finset.mem_sdiff.mp hw0I).2
    -- Odd Cycle 1: `e + (g - t) + 1 ≤ 2*d - 3`
    have hcyc1 : ∀ e ∈ P1, ∀ g ∈ P2, e + (g - t) + 1 ≤ 2 * d - 3 := by
      intro e he1 g hg2
      have heP := (Finset.mem_filter.mp he1).1
      have het := (Finset.mem_filter.mp he1).2
      have hgP := (Finset.mem_filter.mp hg2).1
      have hgt := (Finset.mem_filter.mp hg2).2
      have ⟨he_ev, he2, _, hwe⟩ := hP_prop e heP
      have ⟨hg_ev, _, hgL, hwg⟩ := hP_prop g hgP
      set L1 := e + (g - t) + 1
      have hL1_odd : L1 % 2 = 1 := by omega
      have hL1_3 : 3 ≤ L1 := by omega
      have : NeZero L1 := ⟨by omega⟩
      let h1Nat : ℕ → V := fun n =>
        if n = 0 then w0
        else if n ≤ e then f1 ⟨e + 1 - n, by omega⟩
        else f1 ⟨(t + n - e) % L, Nat.mod_lt _ (by omega)⟩
      let h1 : Fin L1 → V := fun j => h1Nat j.val
      have hh1_inj : Function.Injective h1 := by
        intro a b hab
        have haL := a.isLt; have hbL := b.isLt
        ext; dsimp only [h1, h1Nat] at hab
        split_ifs at hab with ha0 hb0 hae hbe hbe'
        · omega
        · exact False.elim (hw0C (hab ▸ Finset.mem_image_of_mem f1 (Finset.mem_univ _)))
        · exact False.elim (hw0C (hab ▸ Finset.mem_image_of_mem f1 (Finset.mem_univ _)))
        · exact False.elim (hw0C (hab.symm ▸ Finset.mem_image_of_mem f1 (Finset.mem_univ _)))
        · have := congrArg Fin.val (hf1inj hab); dsimp at this; omega
        · have := congrArg Fin.val (hf1inj hab); dsimp at this
          by_cases hbE : t + b.val - e = L
          · rw [hbE, Nat.mod_self] at this; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        · exact False.elim (hw0C (hab.symm ▸ Finset.mem_image_of_mem f1 (Finset.mem_univ _)))
        · have := congrArg Fin.val (hf1inj hab); dsimp at this
          by_cases haE : t + a.val - e = L
          · rw [haE, Nat.mod_self] at this; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        · have := congrArg Fin.val (hf1inj hab); dsimp at this
          by_cases haE : t + a.val - e = L <;> by_cases hbE : t + b.val - e = L
          · omega
          · rw [haE, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at this; omega
          · rw [hbE, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at this; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
      have hh1_adj : ∀ j : Fin L1, G.Adj (h1 j) (h1 (j + 1)) := by
        intro j
        have hjlt := j.isLt
        by_cases hjL : j.val + 1 = L1
        · have hj1_val : (j + 1 : Fin L1).val = 0 := by simp [Fin.val_add, hjL]
          have hhj : h1 j = f1 ⟨g % L, Nat.mod_lt _ (by omega)⟩ := by
            show h1Nat j.val = _; dsimp only [h1Nat]
            rw [if_neg (by omega), if_neg (by omega)]
            apply congrArg f1; ext; dsimp; rw [show t + j.val - e = g by omega]
          have hhn : h1 (j + 1) = w0 := by show h1Nat (j + 1).val = _; rw [hj1_val]; simp [h1Nat]
          rw [hhj, hhn]; exact hwg.symm
        · have hj1_val : (j + 1 : Fin L1).val = j.val + 1 := by
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : j.val + 1 < L1)]
          by_cases hj0 : j.val = 0
          · have hhj : h1 j = w0 := by show h1Nat j.val = _; rw [hj0]; simp [h1Nat]
            have hhn : h1 (j + 1) = f1 ⟨e % L, Nat.mod_lt _ (by omega)⟩ := by
              show h1Nat (j + 1).val = _; rw [hj1_val]; dsimp only [h1Nat]
              rw [if_neg (by omega), if_pos (by omega)]
              apply congrArg f1; ext; dsimp; rw [Nat.mod_eq_of_lt (by omega : e < L)]; omega
            rw [hhj, hhn]; exact hwe
          · by_cases hje : j.val < e
            · have hhj : h1 j = f1 ⟨e + 1 - j.val, by omega⟩ := by
                show h1Nat j.val = _; dsimp only [h1Nat]
                rw [if_neg (by omega), if_pos (by omega)]
              have hhn : h1 (j + 1) = f1 ⟨e - j.val, by omega⟩ := by
                show h1Nat (j + 1).val = _; rw [hj1_val]; dsimp only [h1Nat]
                rw [if_neg (by omega), if_pos (by omega)]
                apply congrArg f1; ext; dsimp; omega
              rw [hhj, hhn]
              have h := (hf1adj ⟨e - j.val, by omega⟩).symm
              have heq : (⟨e - j.val, by omega⟩ : Fin L) + 1 = ⟨e + 1 - j.val, by omega⟩ := by
                ext; simp [Fin.val_add]; rw [show e - j.val + 1 = e + 1 - j.val by omega, Nat.mod_eq_of_lt (by omega)]
              rwa [heq] at h
            · by_cases hjeeq : j.val = e
              · have hhj : h1 j = f1 ⟨1, by omega⟩ := by
                  show h1Nat j.val = _; dsimp only [h1Nat]
                  rw [if_neg (by omega), if_pos (by omega)]
                  apply congrArg f1; ext; dsimp; omega
                have hhn : h1 (j + 1) = f1 ⟨t + 1, by omega⟩ := by
                  show h1Nat (j + 1).val = _; rw [hj1_val]; dsimp only [h1Nat]
                  rw [if_neg (by omega), if_neg (by omega)]
                  apply congrArg f1; ext; dsimp; rw [show t + (j.val + 1) - e = t + 1 by omega, Nat.mod_eq_of_lt (by omega)]
                rw [hhj, hhn]; exact hchord1
              · have hhj : h1 j = f1 ⟨t + j.val - e, by omega⟩ := by
                  show h1Nat j.val = _; dsimp only [h1Nat]
                  rw [if_neg (by omega), if_neg (by omega)]
                  apply congrArg f1; ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
                have hhn : h1 (j + 1) = f1 ⟨(t + j.val - e + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
                  show h1Nat (j + 1).val = _; rw [hj1_val]; dsimp only [h1Nat]
                  rw [if_neg (by omega), if_neg (by omega)]
                  apply congrArg f1; ext; dsimp; rw [show t + (j.val + 1) - e = t + j.val - e + 1 by omega]
                rw [hhj, hhn]
                have h := hf1adj ⟨t + j.val - e, by omega⟩
                have heq : (⟨t + j.val - e, by omega⟩ : Fin L) + 1 = ⟨(t + j.val - e + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
                  ext; simp [Fin.val_add]
                rwa [heq] at h
      by_contra hbig
      exact hnoodd L1 (by omega) hL1_odd (cycleGraph_le_of_fin hL1_3 h1 hh1_inj hh1_adj)
    -- Odd Cycle 2: `(t + 2 - e) + (L + 2 - g) + 1 ≤ 2*d - 3`
    have hcyc2 : ∀ e ∈ P1, ∀ g ∈ P2, (t + 2 - e) + (L + 2 - g) + 1 ≤ 2 * d - 3 := by
      intro e he1 g hg2
      have heP := (Finset.mem_filter.mp he1).1
      have het := (Finset.mem_filter.mp he1).2
      have hgP := (Finset.mem_filter.mp hg2).1
      have hgt := (Finset.mem_filter.mp hg2).2
      have ⟨he_ev, he2, _, hwe⟩ := hP_prop e heP
      have ⟨hg_ev, _, hgL, hwg⟩ := hP_prop g hgP
      set S := t + 2 - e
      set L2 := S + (L + 2 - g) + 1
      have hL2_odd : L2 % 2 = 1 := by omega
      have hL2_3 : 3 ≤ L2 := by omega
      have : NeZero L2 := ⟨by omega⟩
      let h2Nat : ℕ → V := fun n =>
        if n = 0 then w0
        else if hnS : n ≤ S then f1 ⟨e + n - 1, by omega⟩
        else f1 ⟨(L + 2 - (n - S)) % L, Nat.mod_lt _ (by omega)⟩
      let h2 : Fin L2 → V := fun j => h2Nat j.val
      have hmod2 : ∀ r : ℕ, 1 ≤ r → r ≤ L + 2 - g →
          (L + 2 - r) % L = if r = 1 then 1 else if r = 2 then 0 else L + 2 - r := by
        intro r hr1 hr2
        split_ifs with h1 h2
        · subst h1; rw [show L + 2 - 1 = 1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · subst h2; rw [show L + 2 - 2 = L by omega, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      have hh2_inj : Function.Injective h2 := by
        intro a b hab
        have haL := a.isLt; have hbL := b.isLt
        ext; dsimp only [h2, h2Nat] at hab
        split_ifs at hab with ha0 hb0 haS hbS hbS'
        · omega
        · exact False.elim (hw0C (hab ▸ Finset.mem_image_of_mem f1 (Finset.mem_univ _)))
        · exact False.elim (hw0C (hab ▸ Finset.mem_image_of_mem f1 (Finset.mem_univ _)))
        · exact False.elim (hw0C (hab.symm ▸ Finset.mem_image_of_mem f1 (Finset.mem_univ _)))
        · have := congrArg Fin.val (hf1inj hab); dsimp at this; omega
        · have := congrArg Fin.val (hf1inj hab); dsimp at this
          rw [hmod2 (b.val - S) (by omega) (by omega)] at this; split_ifs at this <;> omega
        · exact False.elim (hw0C (hab.symm ▸ Finset.mem_image_of_mem f1 (Finset.mem_univ _)))
        · have := congrArg Fin.val (hf1inj hab); dsimp at this
          rw [hmod2 (a.val - S) (by omega) (by omega)] at this; split_ifs at this <;> omega
        · have := congrArg Fin.val (hf1inj hab); dsimp at this
          rw [hmod2 (a.val - S) (by omega) (by omega), hmod2 (b.val - S) (by omega) (by omega)] at this
          split_ifs at this <;> omega
      have hh2_adj : ∀ j : Fin L2, G.Adj (h2 j) (h2 (j + 1)) := by
        intro j
        have hjlt := j.isLt
        by_cases hjL : j.val + 1 = L2
        · have hj1_val : (j + 1 : Fin L2).val = 0 := by simp [Fin.val_add, hjL]
          have hhj : h2 j = f1 ⟨g % L, Nat.mod_lt _ (by omega)⟩ := by
            show h2Nat j.val = _; dsimp only [h2Nat]
            rw [if_neg (by omega), dif_neg (by omega)]
            apply congrArg f1; ext; dsimp; rw [show L + 2 - (j.val - S) = g by omega]
          have hhn : h2 (j + 1) = w0 := by show h2Nat (j + 1).val = _; rw [hj1_val]; simp [h2Nat]
          rw [hhj, hhn]; exact hwg.symm
        · have hj1_val : (j + 1 : Fin L2).val = j.val + 1 := by
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : j.val + 1 < L2)]
          by_cases hj0 : j.val = 0
          · have hhj : h2 j = w0 := by show h2Nat j.val = _; rw [hj0]; simp [h2Nat]
            have hhn : h2 (j + 1) = f1 ⟨e % L, Nat.mod_lt _ (by omega)⟩ := by
              show h2Nat (j + 1).val = _; rw [hj1_val]; dsimp only [h2Nat]
              rw [if_neg (by omega), dif_pos (by omega)]
              apply congrArg f1; ext; dsimp; rw [Nat.mod_eq_of_lt (by omega : e < L)]; omega
            rw [hhj, hhn]; exact hwe
          · by_cases hjS : j.val < S
            · have hhj : h2 j = f1 ⟨e + j.val - 1, by omega⟩ := by
                show h2Nat j.val = _; dsimp only [h2Nat]
                rw [if_neg (by omega), dif_pos (by omega)]
              have hhn : h2 (j + 1) = f1 ⟨e + j.val, by omega⟩ := by
                show h2Nat (j + 1).val = _; rw [hj1_val]; dsimp only [h2Nat]
                rw [if_neg (by omega), dif_pos (by omega)]
                apply congrArg f1; ext; dsimp
              rw [hhj, hhn]
              have h := hf1adj ⟨e + j.val - 1, by omega⟩
              have heq : (⟨e + j.val - 1, by omega⟩ : Fin L) + 1 = ⟨e + j.val, by omega⟩ := by
                ext; simp [Fin.val_add]; rw [show e + j.val - 1 + 1 = e + j.val by omega, Nat.mod_eq_of_lt (by omega)]
              rwa [heq] at h
            · by_cases hjSeq : j.val = S
              · have hhj : h2 j = f1 ⟨t + 1, by omega⟩ := by
                  show h2Nat j.val = _; dsimp only [h2Nat]
                  rw [if_neg (by omega), dif_pos (by omega)]
                  apply congrArg f1; ext; dsimp; omega
                have hhn : h2 (j + 1) = f1 ⟨1, by omega⟩ := by
                  show h2Nat (j + 1).val = _; rw [hj1_val]; dsimp only [h2Nat]
                  rw [if_neg (by omega), dif_neg (by omega)]
                  apply congrArg f1; ext; dsimp
                  rw [show j.val + 1 - S = 1 by omega, show L + 2 - 1 = 1 + L by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hhj, hhn]; exact hchord1.symm
              · have hhj : h2 j = f1 ⟨(L + 2 - (j.val - S)) % L, Nat.mod_lt _ (by omega)⟩ := by
                  show h2Nat j.val = _; dsimp only [h2Nat]
                  rw [if_neg (by omega), dif_neg (by omega)]
                have hhn : h2 (j + 1) = f1 ⟨(L + 2 - (j.val + 1 - S)) % L, Nat.mod_lt _ (by omega)⟩ := by
                  show h2Nat (j + 1).val = _; rw [hj1_val]; dsimp only [h2Nat]
                  rw [if_neg (by omega), dif_neg (by omega)]
                rw [hhj, hhn]
                have h := (hf1adj ⟨(L + 2 - (j.val + 1 - S)) % L, Nat.mod_lt _ (by omega)⟩).symm
                have heq : (⟨(L + 2 - (j.val + 1 - S)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) + 1 =
                    ⟨(L + 2 - (j.val - S)) % L, Nat.mod_lt _ (by omega)⟩ := by
                  ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L)]
                  rw [Nat.mod_add_mod, show L + 2 - (j.val + 1 - S) + 1 = L + 2 - (j.val - S) by omega]
                rwa [heq] at h
      by_contra hbig
      exact hnoodd L2 (by omega) hL2_odd (cycleGraph_le_of_fin hL2_3 h2 hh2_inj hh2_adj)
    -- Combine Cycle 1 at `(e_max, g_max)` and Cycle 2 at `(e_min, g_min)`
    let emin := P1.min' hP1_ne
    let emax := P1.max' hP1_ne
    let gmin := P2.min' hP2_ne
    let gmax := P2.max' hP2_ne
    have h1 := hcyc1 emax (Finset.max'_mem P1 hP1_ne) gmax (Finset.max'_mem P2 hP2_ne)
    have h2 := hcyc2 emin (Finset.min'_mem P1 hP1_ne) gmin (Finset.min'_mem P2 hP2_ne)
    have hP1_span : 2 * P1.card ≤ emax - emin + 2 := by
      have hsub : P1 ⊆ (Finset.Icc (emin / 2) (emax / 2)).image (2 * ·) := by
        intro e he
        have ⟨he0, _, _, _⟩ := hP_prop e (Finset.mem_filter.mp he).1
        exact Finset.mem_image.mpr ⟨e / 2, Finset.mem_Icc.mpr
          ⟨Nat.div_le_div_right (Finset.min'_le P1 e he), Nat.div_le_div_right (Finset.le_max' P1 e he)⟩, by omega⟩
      have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Nat.card_Icc] at hcard
      have ⟨h0a, _, _, _⟩ := hP_prop emin (Finset.mem_filter.mp (Finset.min'_mem P1 hP1_ne)).1
      have ⟨h0b, _, _, _⟩ := hP_prop emax (Finset.mem_filter.mp (Finset.max'_mem P1 hP1_ne)).1
      have hle : emin ≤ emax := Finset.min'_le P1 emax (Finset.max'_mem P1 hP1_ne)
      omega
    have hP2_span : 2 * P2.card ≤ gmax - gmin + 2 := by
      have hsub : P2 ⊆ (Finset.Icc (gmin / 2) (gmax / 2)).image (2 * ·) := by
        intro e he
        have ⟨he0, _, _, _⟩ := hP_prop e (Finset.mem_filter.mp he).1
        exact Finset.mem_image.mpr ⟨e / 2, Finset.mem_Icc.mpr
          ⟨Nat.div_le_div_right (Finset.min'_le P2 e he), Nat.div_le_div_right (Finset.le_max' P2 e he)⟩, by omega⟩
      have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Nat.card_Icc] at hcard
      have ⟨h0a, _, _, _⟩ := hP_prop gmin (Finset.mem_filter.mp (Finset.min'_mem P2 hP2_ne)).1
      have ⟨h0b, _, _, _⟩ := hP_prop gmax (Finset.mem_filter.mp (Finset.max'_mem P2 hP2_ne)).1
      have hle : gmin ≤ gmax := Finset.min'_le P2 gmax (Finset.max'_mem P2 hP2_ne)
      omega
    have he_le_t : emax ≤ t := (Finset.mem_filter.mp (Finset.max'_mem P1 hP1_ne)).2
    have hgt_min : t < gmin := (Finset.mem_filter.mp (Finset.min'_mem P2 hP2_ne)).2
    have hgle : gmin ≤ gmax := Finset.min'_le P2 gmax (Finset.max'_mem P2 hP2_ne)
    have hele : emin ≤ emax := Finset.min'_le P1 emax (Finset.max'_mem P1 hP1_ne)
    have hgmaxL : gmax ≤ L := (hP_prop gmax (Finset.mem_filter.mp (Finset.max'_mem P2 hP2_ne)).1).2.2.1
    omega
  -- Claim 5.5: Since `G` is non-bipartite and there is no odd-chord on `Odd`, there is an odd-chord on `Even`
  have hex_even_chord : ∃ i j : Fin L, i.val % 2 = 0 ∧ j.val % 2 = 0 ∧ G.Adj (f0 i) (f0 j) := by
    by_contra hno
    push Not at hno
    apply hnb
    rw [isBipartite_iff_bool_coloring]
    refine ⟨fun v => if hv : v ∈ C then decide ((Classical.choose (Finset.mem_image.mp (hf0img ▸ hv))).val % 2 = 0) else false, ?_⟩
    intro u v huv
    by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C
    · have hu_eq : f0 (Classical.choose (Finset.mem_image.mp (hf0img ▸ huC))) = u :=
        (Classical.choose_spec (Finset.mem_image.mp (hf0img ▸ huC))).2
      have hv_eq : f0 (Classical.choose (Finset.mem_image.mp (hf0img ▸ hvC))) = v :=
        (Classical.choose_spec (Finset.mem_image.mp (hf0img ▸ hvC))).2
      set iu := Classical.choose (Finset.mem_image.mp (hf0img ▸ huC))
      set iv := Classical.choose (Finset.mem_image.mp (hf0img ▸ hvC))
      have hadj_iv : G.Adj (f0 iu) (f0 iv) := by rwa [hu_eq, hv_eq]
      simp only [huC, hvC, ↓reduceDIte]
      intro hcol
      by_cases hiu0 : iu.val % 2 = 0
      · have hiv0 : iv.val % 2 = 0 := by
          have : decide (iv.val % 2 = 0) = true := by rw [← hcol, decide_eq_true hiu0]
          exact of_decide_eq_true this
        exact hno iu iv hiu0 hiv0 hadj_iv
      · have hiv1 : iv.val % 2 = 1 := by
          have : decide (iv.val % 2 = 0) = false := by rw [← hcol, decide_eq_false hiu0]
          have := of_decide_eq_false this; omega
        exact hno_odd_chord iu iv (by omega) hiv1 hadj_iv
    · have hu_eq : f0 (Classical.choose (Finset.mem_image.mp (hf0img ▸ huC))) = u :=
        (Classical.choose_spec (Finset.mem_image.mp (hf0img ▸ huC))).2
      set iu := Classical.choose (Finset.mem_image.mp (hf0img ▸ huC))
      have hiu0 : iu.val % 2 = 0 :=
        hI_even v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvC⟩) iu (by rw [hu_eq]; exact huv.symm)
      simp only [huC, hvC, ↓reduceDIte]
      change decide (iu.val % 2 = 0) ≠ false
      simp [hiu0]
    · have hv_eq : f0 (Classical.choose (Finset.mem_image.mp (hf0img ▸ hvC))) = v :=
        (Classical.choose_spec (Finset.mem_image.mp (hf0img ▸ hvC))).2
      set iv := Classical.choose (Finset.mem_image.mp (hf0img ▸ hvC))
      have hiv0 : iv.val % 2 = 0 :=
        hI_even u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huC⟩) iv (by rw [hv_eq]; exact huv)
      simp only [huC, hvC, ↓reduceDIte]
      change false ≠ decide (iv.val % 2 = 0)
      simp [hiv0]
    · exact False.elim (hI_indep u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huC⟩)
        v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvC⟩) huv)
  -- Apply 1-step Domino exclusion at `f0 (i + 1) ∈ Odd`!
  obtain ⟨i, j, hi0, hj0, hchord⟩ := hex_even_chord
  have hij : i ≠ j := fun h => G.ne_of_adj hchord (congrArg f0 h)
  have hiL := i.isLt; have hjL := j.isLt
  set x := (j - i).val
  have hx_even : x % 2 = 0 := by
    have hval : x = (j.val + L - i.val) % L := fin_val_sub_eq i j
    have hmod : ((j.val + L - i.val) % L) % 2 = (j.val + L - i.val) % 2 := by
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hLeven)]
    omega
  have hx_pos : 0 < x := by
    by_contra h0; push Not at h0
    exact hij (sub_eq_zero.mp (Fin.ext (by omega : (j - i).val = 0))).symm
  have hx2 : 2 ≤ x := by omega
  have hx_lt : x < L := (j - i).isLt
  have hj_eq : i + Fin.ofNat L x = j := fin_add_ofNat_sub i j
  have hx_ub : x ≤ 2 * d - 4 := by
    let p : G.Walk (f0 i) (f0 j) := Walk.cons hchord Walk.nil
    have hp : p.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hchord])
    have hint : ∀ v ∈ p.support, v ∈ Finset.univ.image f0 → v = f0 i ∨ v = f0 j := by
      intro v hv _; change v ∈ [f0 i, f0 j] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; exact hv
    have hbad : ((j.val + L - i.val) % L + p.length) % 2 = 1 := by
      change ((j.val + L - i.val) % L + 1) % 2 = 1
      have hmod : ((j.val + L - i.val) % L) % 2 = (j.val + L - i.val) % 2 := by
        rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hLeven)]
      omega
    have hbnd := (bad_C_path_bounds (by omega) hLge hLeven hnoodd f0 hf0inj hf0adj hij p hp hint hbad).2.2
    have hcd : cycDist L i j ≤ L - x := by
      unfold cycDist; dsimp only
      rw [← fin_val_sub_eq i j]
      exact min_le_right _ _
    have hplen : p.length = 1 := rfl
    omega
  set t := L / 2 - d + 1
  have ht1 : 1 ≤ t := by omega
  let EvenSet : Finset (Fin L) := Finset.univ.filter (fun k : Fin L => k.val % 2 = 0)
  let N : Finset (Fin L) := EvenSet.filter (fun k : Fin L => G.Adj (f0 (i + 1)) (f0 k))
  let Forb : Finset (Fin L) := (Finset.Icc 1 t).image (fun r => i + Fin.ofNat L (x + 2 * r))
  have hN_card : d ≤ N.card := by
    have hsub : G.neighborFinset (f0 (i + 1)) ⊆ N.image f0 := by
      intro v hv
      have huv : G.Adj (f0 (i + 1)) v := (G.mem_neighborFinset _ _).mp hv
      have hi1_odd : (i + 1 : Fin L).val % 2 = 1 := by
        have : (i + 1 : Fin L).val = i.val + 1 := by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : i.val + 1 < L)]
        omega
      have hvC : v ∈ Finset.univ.image f0 := by
        rw [hf0img]; by_contra hvnot
        have := hI_even v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvnot⟩) (i + 1) huv.symm
        omega
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hvC
      have hk_even : k.val % 2 = 0 := by
        by_contra hodd
        exact hno_odd_chord (i + 1) k hi1_odd (by omega) huv
      exact Finset.mem_image_of_mem f0 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_even⟩, huv⟩)
    calc d ≤ G.degree (f0 (i + 1)) := hdeg (f0 (i + 1))
      _ = (G.neighborFinset (f0 (i + 1))).card := (G.card_neighborFinset_eq_degree (v := f0 (i + 1))).symm
      _ ≤ (N.image f0).card := Finset.card_le_card hsub
      _ = N.card := Finset.card_image_of_injective _ hf0inj
  have hForb_sub : Forb ⊆ EvenSet := by
    intro k hk
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
    have ⟨hr1, hrt⟩ := Finset.mem_Icc.mp hr
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
    have hxr_lt : x + 2 * r < L := by omega
    have hval : (i + Fin.ofNat L (x + 2 * r)).val = (i.val + (x + 2 * r)) % L := by
      simp [Fin.val_add, Nat.mod_eq_of_lt hxr_lt]
    have hmod : ((i.val + (x + 2 * r)) % L) % 2 = (i.val + (x + 2 * r)) % 2 := by
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hLeven)]
    rw [hval]; omega
  have hForb_card : Forb.card = t := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro r1 hr1 r2 hr2 heq
      have ⟨_, hr1t⟩ := Finset.mem_Icc.mp hr1
      have ⟨_, hr2t⟩ := Finset.mem_Icc.mp hr2
      have hsub := add_left_cancel heq
      have hval := congrArg Fin.val hsub
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : x + 2 * r1 < L),
        Nat.mod_eq_of_lt (by omega : x + 2 * r2 < L)] at hval
      omega
  have hdisj : Disjoint N Forb := by
    refine Finset.disjoint_left.mpr (fun k hkN hkF => ?_)
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hkF
    have ⟨hr1, hrt⟩ := Finset.mem_Icc.mp hr
    exact domino_step1_forbid hd4 hLge hLeven hnoodd f0 hf0inj hf0adj i hx_even hx2
      (by omega) hr1 hrt (by rwa [hj_eq]) (Finset.mem_filter.mp hkN).2
  have hU_le : (N ∪ Forb).card ≤ L / 2 := by
    calc (N ∪ Forb).card ≤ EvenSet.card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hForb_sub)
      _ = L / 2 := (card_fin_parity hLeven).1
  rw [Finset.card_union_of_disjoint hdisj, hForb_card] at hU_le
  omega

/- ### Section 6: Hamiltonian Even-Cycle Domino Kill & Main Voss–Zuluaga Theorems -/

set_option maxHeartbeats 800000 in
/-- Domino Proof for Hamiltonian even cycles: a non-bipartite Hamiltonian graph on an even number
`L ∈ [2*d + 2, 4*d - 8]` of vertices with `δ(G) ≥ d ≥ 4` contains an odd cycle of length
`≥ 2*d - 1`. -/
theorem hamiltonian_even_odd_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnb : ¬ G.IsBipartite)
    {d L : ℕ} [NeZero L]
    (hd4 : 4 ≤ d) (hLge : 2 * d + 2 ≤ L) (_hLle : L ≤ 4 * d - 8) (hLeven : L % 2 = 0)
    (hcard : Fintype.card V = L)
    (hdeg : ∀ v : V, d ≤ G.degree v)
    (hnoodd : ∀ L' : ℕ, 2 * d - 1 ≤ L' → L' % 2 = 1 → ¬ (cycleGraph L' ⊑ G))
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    False := by
  classical
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [hcard]⟩
  set t := L / 2 - d + 1
  have ht2 : 2 ≤ t := by omega
  let OddNat : Finset ℕ := (Finset.range L).filter (fun y => y % 2 = 1)
  have hOddNat_card : OddNat.card = L / 2 := by
    have heq : OddNat = (Finset.range (L / 2)).image (fun k => 2 * k + 1) := by
      ext y; simp only [OddNat, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨hyL, hy1⟩; exact ⟨y / 2, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [heq, Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]
  let R : Fin L → Finset ℕ := fun i =>
    (Finset.range L).filter (fun x => x % 2 = 0 ∧ 2 ≤ x ∧ G.Adj (f i) (f (i + Fin.ofNat L x)))
  let B : Fin L → Finset ℕ := fun i =>
    (Finset.range L).filter (fun y => y % 2 = 1 ∧ G.Adj (f i) (f (i + Fin.ofNat L y)))
  have hB_sub : ∀ i : Fin L, B i ⊆ OddNat := fun i y hy => by
    have ⟨h1, h2, _⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨h1, h2⟩
  have hRB_sum : ∀ i : Fin L, d ≤ (R i).card + (B i).card := by
    intro i
    have hdisj : Disjoint (R i) (B i) := Finset.disjoint_left.mpr (fun x h1 h2 => by
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega)
    have hsub : G.neighborFinset (f i) ⊆ (R i ∪ B i).image (fun z => f (i + Fin.ofNat L z)) := by
      intro v hv
      have huv : G.Adj (f i) v := (G.mem_neighborFinset _ _).mp hv
      obtain ⟨j, rfl⟩ := hf_bij.2 v
      have hij : i ≠ j := fun h => G.ne_of_adj huv (congrArg f h)
      set z := (j - i).val
      have hz_lt : z < L := (j - i).isLt
      have hz_pos : 0 < z := by
        by_contra h0; push Not at h0
        exact hij (sub_eq_zero.mp (Fin.ext (by omega : (j - i).val = 0))).symm
      have hj_eq : i + Fin.ofNat L z = j := fin_add_ofNat_sub i j
      refine Finset.mem_image.mpr ⟨z, ?_, by rw [hj_eq]⟩
      by_cases hz0 : z % 2 = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz_lt, hz0, by omega, by rwa [hj_eq]⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz_lt, by omega, by rwa [hj_eq]⟩)
    calc d ≤ G.degree (f i) := hdeg (f i)
      _ = (G.neighborFinset (f i)).card := (G.card_neighborFinset_eq_degree (v := f i)).symm
      _ ≤ ((R i ∪ B i).image (fun z => f (i + Fin.ofNat L z))).card := Finset.card_le_card hsub
      _ ≤ (R i ∪ B i).card := Finset.card_image_le
      _ = (R i).card + (B i).card := Finset.card_union_of_disjoint hdisj
  -- Bounds on every `x ∈ R i`: `2*t + 2 ≤ x ≤ L - 2*t - 2`
  have hR_bounds : ∀ i : Fin L, ∀ x ∈ R i, 2 * t + 2 ≤ x ∧ x ≤ L - 2 * t - 2 := by
    intro i x hx
    have ⟨hxL, hx_ev, hx2, hchord⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_range] at hxL
    set j : Fin L := i + Fin.ofNat L x
    have hij : i ≠ j := fun h => G.ne_of_adj hchord (congrArg f h)
    let p : G.Walk (f i) (f j) := Walk.cons hchord Walk.nil
    have hp : p.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hchord])
    have hint : ∀ v ∈ p.support, v ∈ Finset.univ.image f → v = f i ∨ v = f j := by
      intro v hv _; change v ∈ [f i, f j] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; exact hv
    have hji_val : (j - i).val = x := by
      have : j - i = Fin.ofNat L x := add_sub_cancel_left i (Fin.ofNat L x)
      rw [this, Fin.val_ofNat, Nat.mod_eq_of_lt hxL]
    have hj_sub : (j.val + L - i.val) % L = x := by
      rw [← fin_val_sub_eq i j, hji_val]
    have hbad : ((j.val + L - i.val) % L + p.length) % 2 = 1 := by
      rw [hj_sub]; change (x + 1) % 2 = 1; omega
    have hbnd := (bad_C_path_bounds (by omega) (by omega) hLeven hnoodd f hfinj hfadj hij p hp hint hbad).2.2
    have hcd : cycDist L i j = min x (L - x) := by
      unfold cycDist; dsimp only
      rw [← fin_val_sub_eq i j, hji_val]
    have hplen : p.length = 1 := rfl
    rw [hcd, hplen] at hbnd
    omega
  -- Define `F i` (1-step forbidden set in `OddNat`) and `F' i` (2-step forbidden set in `OddNat`)
  let F : Fin L → Finset ℕ := fun i =>
    (R i).biUnion (fun x => (Finset.Icc 1 t).image (fun r => x + 2 * r - 1))
  have hF_sub : ∀ i : Fin L, F i ⊆ OddNat := by
    intro i y hy
    obtain ⟨x, hxR, hy'⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy'
    have ⟨_, hx_ev, hx2, _⟩ := Finset.mem_filter.mp hxR
    have ⟨_, hx_ub⟩ := hR_bounds i x hxR
    have ⟨hr1, hrt⟩ := Finset.mem_Icc.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  have hF_disj : ∀ i : Fin L, Disjoint (F i) (B (i + 1)) := by
    intro i
    refine Finset.disjoint_left.mpr (fun y hyF hyB => ?_)
    obtain ⟨x, hxR, hy'⟩ := Finset.mem_biUnion.mp hyF
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy'
    have ⟨_, hx_ev, hx2, hchord⟩ := Finset.mem_filter.mp hxR
    have ⟨_, hx_ub⟩ := hR_bounds i x hxR
    have ⟨hr1, hrt⟩ := Finset.mem_Icc.mp hr
    have hadj := (Finset.mem_filter.mp hyB).2.2
    have heq : (i + 1) + Fin.ofNat L (x + 2 * r - 1) = i + Fin.ofNat L (x + 2 * r) := by
      rw [add_assoc]; congr 1
      ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L),
        Nat.mod_eq_of_lt (by omega : x + 2 * r - 1 < L),
        Nat.mod_eq_of_lt (by omega : x + 2 * r < L),
        show 1 + (x + 2 * r - 1) = x + 2 * r by omega]
    rw [heq] at hadj
    exact domino_step1_forbid hd4 (by omega) hLeven hnoodd f hfinj hfadj i hx_ev hx2
      (by omega) hr1 hrt hchord hadj
  have hF_card_ge : ∀ i : Fin L, (R i).Nonempty → (R i).card + t - 1 ≤ (F i).card := by
    intro i hne
    let xm := (R i).max' hne
    have hxm : xm ∈ R i := Finset.max'_mem (R i) hne
    let S1 := (R i).image (· + 1)
    let S2 := (Finset.Icc 2 t).image (fun r => xm + 2 * r - 1)
    have hS1_sub : S1 ⊆ F i := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩, by omega⟩⟩
    have hS2_sub : S2 ⊆ F i := by
      intro y hy
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
      have ⟨hr2, hrt⟩ := Finset.mem_Icc.mp hr
      exact Finset.mem_biUnion.mpr ⟨xm, hxm, Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨by omega, hrt⟩, rfl⟩⟩
    have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr (fun y h1 h2 => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp h2
      have hle : x ≤ xm := Finset.le_max' (R i) x hx
      have ⟨hr2, _⟩ := Finset.mem_Icc.mp hr
      omega)
    have hS1_c : S1.card = (R i).card := Finset.card_image_of_injective _ (fun a b h => by omega)
    have hS2_c : S2.card = t - 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by omega), Nat.card_Icc]; omega
    calc (R i).card + t - 1 = S1.card + S2.card := by omega
      _ = (S1 ∪ S2).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (F i).card := Finset.card_le_card (Finset.union_subset hS1_sub hS2_sub)
  have hR_mono : ∀ i : Fin L, (R i).card ≤ (R (i + 1)).card := by
    intro i
    by_cases hne : (R i).Nonempty
    · have hFge := hF_card_ge i hne
      have hU_le : (F i).card + (B (i + 1)).card ≤ L / 2 := by
        rw [← Finset.card_union_of_disjoint (hF_disj i), ← hOddNat_card]
        exact Finset.card_le_card (Finset.union_subset (hF_sub i) (hB_sub (i + 1)))
      have hRB := hRB_sum (i + 1)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hR_mono_n : ∀ (n : ℕ) (i : Fin L), (R i).card ≤ (R (i + Fin.ofNat L n)).card := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      have h1 := ih i
      have h2 := hR_mono (i + Fin.ofNat L n)
      have heq : i + Fin.ofNat L n + 1 = i + Fin.ofNat L (n + 1) := by
        rw [add_assoc]; congr 1
        ext; simp [Fin.val_add, Nat.add_mod]
      rw [heq] at h2
      exact h1.trans h2
  -- Since `G` is non-bipartite and `L` is even, some `i0` has `(R i0).Nonempty`
  have hex_i0 : ∃ i0 : Fin L, (R i0).Nonempty := by
    by_contra hno; push Not at hno
    apply hnb
    rw [isBipartite_iff_bool_coloring]
    refine ⟨fun v => decide ((Classical.choose (hf_bij.2 v)).val % 2 = 0), ?_⟩
    intro u v huv hcol
    dsimp only at hcol
    set iu := Classical.choose (hf_bij.2 u)
    set iv := Classical.choose (hf_bij.2 v)
    have hu_eq : f iu = u := Classical.choose_spec (hf_bij.2 u)
    have hv_eq : f iv = v := Classical.choose_spec (hf_bij.2 v)
    have hadj : G.Adj (f iu) (f iv) := by rwa [hu_eq, hv_eq]
    have hne : iu ≠ iv := fun h => G.ne_of_adj hadj (congrArg f h)
    set x := (iv - iu).val
    have hx_lt : x < L := (iv - iu).isLt
    have hiuL := iu.isLt; have hivL := iv.isLt
    have hx_pos : 0 < x := by
      by_contra h0; push Not at h0
      exact hne (sub_eq_zero.mp (Fin.ext (by omega : (iv - iu).val = 0))).symm
    have hx_ev : x % 2 = 0 := by
      have hp : iu.val % 2 = iv.val % 2 := by
        by_cases h0 : iu.val % 2 = 0
        · have : decide (iv.val % 2 = 0) = true := by rw [← hcol, decide_eq_true h0]
          have := of_decide_eq_true this; omega
        · have : decide (iv.val % 2 = 0) = false := by rw [← hcol, decide_eq_false h0]
          have := of_decide_eq_false this; omega
      have hval : x = (iv.val + L - iu.val) % L := fin_val_sub_eq iu iv
      have hmod : ((iv.val + L - iu.val) % L) % 2 = (iv.val + L - iu.val) % 2 := by
        rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hLeven)]
      omega
    have hiv_eq : iu + Fin.ofNat L x = iv := fin_add_ofNat_sub iu iv
    have hxR : x ∈ R iu := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt, hx_ev, by omega, by rwa [hiv_eq]⟩
    rw [hno iu] at hxR; exact Finset.notMem_empty x hxR
  obtain ⟨i0, hi0_ne⟩ := hex_i0
  have hR_const : ∀ i : Fin L, (R i).card = (R i0).card := by
    intro i
    have h1 : (R i0).card ≤ (R i).card := by
      have h := hR_mono_n (i - i0).val i0
      rwa [fin_add_ofNat_sub i0 i] at h
    have h2 : (R i).card ≤ (R i0).card := by
      have h := hR_mono_n (i0 - i).val i
      rwa [fin_add_ofNat_sub i i0] at h
    omega
  have hR_ne : ∀ i : Fin L, (R i).Nonempty := fun i =>
    Finset.card_pos.mp (by rw [hR_const i]; exact Finset.card_pos.mpr hi0_ne)
  have hF_exact : ∀ i : Fin L, (F i).card = (R i0).card + t - 1 ∧ F i ∪ B (i + 1) = OddNat := by
    intro i
    have hFge := hF_card_ge i (hR_ne i)
    have hU_sub : F i ∪ B (i + 1) ⊆ OddNat := Finset.union_subset (hF_sub i) (hB_sub (i + 1))
    have hU_le : (F i).card + (B (i + 1)).card ≤ L / 2 := by
      rw [← Finset.card_union_of_disjoint (hF_disj i), ← hOddNat_card]
      exact Finset.card_le_card hU_sub
    have hRB := hRB_sum (i + 1)
    rw [hR_const i] at hFge
    rw [hR_const (i + 1)] at hRB
    have hFc : (F i).card = (R i0).card + t - 1 := by omega
    have hUc : (F i ∪ B (i + 1)).card = OddNat.card := by
      rw [Finset.card_union_of_disjoint (hF_disj i), hOddNat_card]; omega
    exact ⟨hFc, Finset.eq_of_subset_of_card_le hU_sub (by omega)⟩
  -- Step 4: 2-step exclusion `F' i = (F i).image (· - 2) = F (i + 1)`!
  have hF_ge2 : ∀ i : Fin L, ∀ y ∈ F i, 2 ≤ y := by
    intro i y hy
    obtain ⟨x, hxR, hy'⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy'
    have ⟨hx_lb, _⟩ := hR_bounds i x hxR
    have ⟨hr1, _⟩ := Finset.mem_Icc.mp hr
    omega
  let F' : Fin L → Finset ℕ := fun i => (F i).image (· - 2)
  have hF'_eq : ∀ i : Fin L, F' i = F (i + 1) := by
    intro i
    have hF'_sub_Odd : F' i ⊆ OddNat := by
      intro z hz
      obtain ⟨y, hyF, rfl⟩ := Finset.mem_image.mp hz
      have hy2 := hF_ge2 i y hyF
      have ⟨hyL, hy1⟩ := Finset.mem_filter.mp (hF_sub i hyF)
      rw [Finset.mem_range] at hyL
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    have hF'_disj : Disjoint (F' i) (B (i + 2)) := by
      refine Finset.disjoint_left.mpr (fun z hzF' hzB => ?_)
      obtain ⟨y, hyF, rfl⟩ := Finset.mem_image.mp hzF'
      obtain ⟨x, hxR, hy'⟩ := Finset.mem_biUnion.mp hyF
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy'
      have ⟨_, hx_ev, _, hchord⟩ := Finset.mem_filter.mp hxR
      have ⟨hx_lb, hx_ub⟩ := hR_bounds i x hxR
      have ⟨hr1, hrt⟩ := Finset.mem_Icc.mp hr
      have hadj := (Finset.mem_filter.mp hzB).2.2
      have heq : (i + 2) + Fin.ofNat L (x + 2 * r - 1 - 2) = i + Fin.ofNat L (x + 2 * (r - 1) + 1) := by
        rw [add_assoc]; congr 1
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < L),
          Nat.mod_eq_of_lt (by omega : x + 2 * r - 1 - 2 < L),
          Nat.mod_eq_of_lt (by omega : x + 2 * (r - 1) + 1 < L),
          show 2 + (x + 2 * r - 1 - 2) = x + 2 * (r - 1) + 1 by omega]
      rw [heq] at hadj
      exact domino_step2_forbid hd4 hLge hLeven hnoodd f hfinj hfadj i hx_ev (by omega)
        (by omega) (by omega) hchord hadj
    have hF'_sub : F' i ⊆ F (i + 1) := by
      intro z hz
      have hzOdd := hF'_sub_Odd hz
      rw [← (hF_exact (i + 1)).2] at hzOdd
      have h2eq : i + 1 + 1 = i + 2 := by rw [add_assoc]; congr 1; ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega : 2 < L)]
      rw [h2eq] at hzOdd
      rcases Finset.mem_union.mp hzOdd with h1 | h2
      · exact h1
      · exact False.elim (Finset.disjoint_left.mp hF'_disj hz h2)
    have hF'_card : (F' i).card = (F i).card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      have ha2 := hF_ge2 i a ha
      have hb2 := hF_ge2 i b hb
      dsimp only at hab; omega
    exact Finset.eq_of_subset_of_card_le hF'_sub (by rw [hF'_card, (hF_exact i).1, (hF_exact (i + 1)).1])
  -- Take `i_min` minimizing `(F i).min'`, then `m(i_min + 1) ≤ m(i_min) - 2 < m(i_min)`!
  have hF_ne : ∀ i : Fin L, (F i).Nonempty := fun i =>
    Finset.card_pos.mp (by rw [(hF_exact i).1]; have := Finset.card_pos.mpr hi0_ne; omega)
  let m : Fin L → ℕ := fun i => (F i).min' (hF_ne i)
  obtain ⟨imin, _, hmin⟩ := Finset.exists_min_image Finset.univ m ⟨0, Finset.mem_univ 0⟩
  have hmem1 : m imin ∈ F imin := Finset.min'_mem (F imin) (hF_ne imin)
  have hge2 : 2 ≤ m imin := hF_ge2 imin (m imin) hmem1
  have hmem2 : m imin - 2 ∈ F (imin + 1) := by
    rw [← hF'_eq imin]
    exact Finset.mem_image_of_mem _ hmem1
  have hle1 : m (imin + 1) ≤ m imin - 2 := Finset.min'_le (F (imin + 1)) _ hmem2
  have hle2 : m imin ≤ m (imin + 1) := hmin (imin + 1) (Finset.mem_univ _)
  omega

/-- **Voss–Zuluaga (1977) Longest Odd Cycle Theorem**:
Every 2-connected, non-bipartite graph `G` on `m ≥ 2*k + 1` vertices (`k ≥ 2`) with minimum degree
`δ(G) ≥ k + 1` contains an odd cycle of length at least `2*k + 1`. -/
theorem voss_zuluaga_odd_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2c : IsTwoConnected G)
    (hnb : ¬ G.IsBipartite)
    {k : ℕ} (hk : 2 ≤ k)
    (hcard : 2 * k + 1 ≤ Fintype.card V)
    (hdeg : ∀ v : V, k + 1 ≤ G.degree v)
    (hdirac : (3 ≤ Fintype.card V) → (∀ v : V, Fintype.card V ≤ 2 * G.degree v) → cycleGraph (Fintype.card V) ⊑ G)
    (hbondy : (4 ≤ Fintype.card V) → ¬ G.IsBipartite → cycleGraph (Fintype.card V) ⊑ G →
      ¬ (cycleGraph (Fintype.card V - 1) ⊑ G) → 4 * G.edgeFinset.card < Fintype.card V * Fintype.card V)
    (hlong : ∀ d : ℕ, 2 ≤ d → (∀ v : V, d ≤ G.degree v) →
      ∃ c : ℕ, min (Fintype.card V) (2 * d) ≤ c ∧ cycleGraph c ⊑ G) :
    ∃ L : ℕ, 2 * k + 1 ≤ L ∧ L % 2 = 1 ∧ cycleGraph L ⊑ G := by
  classical
  set d := k + 1
  have hd3 : 3 ≤ d := by omega
  by_cases hm1 : Fintype.card V = 2 * k + 1
  · refine ⟨Fintype.card V, by omega, by omega, ?_⟩
    exact hdirac (by omega) (fun v => by have := hdeg v; omega)
  · by_cases hm2 : Fintype.card V = 2 * k + 2
    · have hham : cycleGraph (2 * k + 2) ⊑ G := by
        have := hdirac (by omega) (fun v => by have := hdeg v; omega)
        rwa [hm2] at this
      by_contra hno
      push Not at hno
      have hno_pred : ¬ (cycleGraph (2 * k + 2 - 1) ⊑ G) := by
        simpa [show 2 * k + 2 - 1 = 2 * k + 1 by omega] using hno (2 * k + 1) (le_refl _) (by omega)
      have hlt : 4 * G.edgeFinset.card < (2 * k + 2) * (2 * k + 2) := by
        have htmp := hbondy (by omega) hnb (by rwa [hm2]) (by rwa [hm2])
        rwa [hm2] at htmp
      have hsum : (2 * k + 2) * (k + 1) ≤ 2 * G.edgeFinset.card := by
        rw [← G.sum_degrees_eq_twice_card_edges]
        calc (2 * k + 2) * (k + 1) = ∑ _v : V, (k + 1) := by simp [hm2]
          _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum (fun v _ => hdeg v)
      nlinarith
    · -- `2*d + 1 ≤ Fintype.card V`
      have hm_ge : 2 * d + 1 ≤ Fintype.card V := by omega
      by_contra hnoodd_raw
      have hnoodd : ∀ L' : ℕ, 2 * d - 1 ≤ L' → L' % 2 = 1 → ¬ (cycleGraph L' ⊑ G) :=
        fun L' h1 h2 hsub => hnoodd_raw ⟨L', by omega, h2, hsub⟩
      obtain ⟨c0, hc0_ge, hc0_sub⟩ := hlong d (by omega) hdeg
      have hc0_le : c0 ≤ Fintype.card V := by
        obtain ⟨emb⟩ := hc0_sub
        simpa [Fintype.card_fin] using Fintype.card_le_of_injective emb.toEmbedding emb.injective
      let CycLens := (Finset.Icc (2 * d) (Fintype.card V)).filter (fun L' => cycleGraph L' ⊑ G)
      have hCyc_ne : CycLens.Nonempty :=
        ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hc0_le⟩, hc0_sub⟩⟩
      let L := CycLens.max' hCyc_ne
      have hL_mem := Finset.max'_mem CycLens hCyc_ne
      have hLge : 2 * d ≤ L := (Finset.mem_Icc.mp (Finset.mem_filter.mp hL_mem).1).1
      have hLle_m : L ≤ Fintype.card V := (Finset.mem_Icc.mp (Finset.mem_filter.mp hL_mem).1).2
      have hLsub : cycleGraph L ⊑ G := (Finset.mem_filter.mp hL_mem).2
      have hmax : ∀ L' : ℕ, L < L' → ¬ (cycleGraph L' ⊑ G) := by
        intro L' hgt hsub'
        have hL'le : L' ≤ Fintype.card V := by
          obtain ⟨emb⟩ := hsub'
          simpa [Fintype.card_fin] using Fintype.card_le_of_injective emb.toEmbedding emb.injective
        have hmem' : L' ∈ CycLens := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hL'le⟩, hsub'⟩
        have := Finset.le_max' CycLens L' hmem'
        omega
      have hLeven : L % 2 = 0 := by
        by_contra hodd
        exact hnoodd L (by omega) (by omega) hLsub
      have : NeZero L := ⟨by omega⟩
      obtain ⟨emb⟩ := hLsub
      let f : Fin L → V := emb
      have hfinj : Function.Injective f := emb.injective
      have hfadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1)) := fun i =>
        emb.toHom.map_rel ((cycleGraph_adj_iff_ge3 (by omega) i (i + 1)).mpr (Or.inr (add_sub_cancel_left i 1)))
      obtain ⟨a0, b0, p0, hab0, hp0_pos, hp0_path, hp0_int, hp0_bad⟩ :=
        exists_bad_C_path G h2c hnb (by omega) hLeven f hfinj hfadj
      have hLle : L ≤ 4 * d - 8 :=
        (bad_C_path_bounds hd3 hLge hLeven hnoodd f hfinj hfadj hab0 p0 hp0_path hp0_int hp0_bad).2.1
      have hd4 : 4 ≤ d := by omega
      by_cases hLm : L = Fintype.card V
      · exact hamiltonian_even_odd_cycle G hnb hd4 (by omega) hLle hLeven hLm.symm hdeg hnoodd f hfinj hfadj
      · let C : Finset V := Finset.univ.image f
        let U : Finset V := Finset.univ \ C
        have hU_ne : U.Nonempty := by
          have hC_card : C.card = L := by rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
          have hU_card : U.card = Fintype.card V - L := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, hC_card]
          exact Finset.card_pos.mp (by omega)
        by_cases hU_edge : ∃ u ∈ U, ∃ v ∈ U, G.Adj u v
        · obtain ⟨u0, hu0U, v0, hv0U, huv0⟩ := hU_edge
          let GU := G.induce (U : Set V)
          let Hsub : Finset (U : Set V) := Finset.univ.filter (fun x => GU.Reachable ⟨u0, hu0U⟩ x)
          let Hset : Finset V := Hsub.image Subtype.val
          have hu0_in : (⟨u0, hu0U⟩ : (U : Set V)) ∈ Hsub :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl _⟩
          have hv0_in : (⟨v0, hv0U⟩ : (U : Set V)) ∈ Hsub :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Adj.reachable huv0⟩
          have hH2 : 2 ≤ Hset.card := by
            rw [Finset.card_image_of_injective _ Subtype.val_injective]
            have hsub : ({⟨u0, hu0U⟩, ⟨v0, hv0U⟩} : Finset (U : Set V)) ⊆ Hsub := by
              intro x hx; simp at hx; rcases hx with rfl | rfl
              · exact hu0_in
              · exact hv0_in
            have hne : (⟨u0, hu0U⟩ : (U : Set V)) ≠ ⟨v0, hv0U⟩ :=
              fun h => G.ne_of_adj huv0 (congrArg Subtype.val h)
            calc 2 = ({⟨u0, hu0U⟩, ⟨v0, hv0U⟩} : Finset (U : Set V)).card := (Finset.card_pair hne).symm
              _ ≤ Hsub.card := Finset.card_le_card hsub
          have hHdisj : Disjoint Hset C := by
            refine Finset.disjoint_left.mpr (fun x hxH hxC => ?_)
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxH
            exact (Finset.mem_sdiff.mp y.2).2 hxC
          have hHconn : (G.induce (Hset : Set V)).Connected := by
            let GH := G.induce (Hset : Set V)
            have hmemH : ∀ (x : (U : Set V)), GU.Reachable ⟨u0, hu0U⟩ x → x.1 ∈ (Hset : Set V) :=
              fun x hx => Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
            have hlift : ∀ {a b : (U : Set V)} (p : GU.Walk a b) (ha : GU.Reachable ⟨u0, hu0U⟩ a),
                GH.Reachable ⟨a.1, hmemH a ha⟩ ⟨b.1, hmemH b (ha.trans ⟨p⟩)⟩ := by
              intro a b p ha
              induction p with
              | nil => exact Reachable.refl _
              | @cons a1 b1 _ hab1 p' ih =>
                have hb1 : GU.Reachable ⟨u0, hu0U⟩ b1 := ha.trans (Adj.reachable hab1)
                have hadjH : GH.Adj ⟨a1.1, hmemH a1 ha⟩ ⟨b1.1, hmemH b1 hb1⟩ := hab1
                exact (Adj.reachable hadjH).trans (ih hb1)
            have hto : ∀ z : (Hset : Set V), GH.Reachable ⟨u0, hmemH ⟨u0, hu0U⟩ (Reachable.refl _)⟩ z := by
              intro z
              obtain ⟨zU, hzU, hzeq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp z.2)
              obtain ⟨w⟩ := (Finset.mem_filter.mp hzU).2
              have hr := hlift w (Reachable.refl _)
              have heq_z : (⟨zU.1, hmemH zU ((Reachable.refl _).trans ⟨w⟩)⟩ : (Hset : Set V)) = z := Subtype.ext hzeq
              rwa [heq_z] at hr
            have : Nonempty (Hset : Set V) := ⟨⟨u0, hmemH ⟨u0, hu0U⟩ (Reachable.refl _)⟩⟩
            exact Connected.mk (fun a b => (hto a).symm.trans (hto b))
          have hHcomp : ∀ u ∈ Hset, ∀ v : V, G.Adj u v → v ∈ Hset ∨ v ∈ C := by
            intro u huH v huv
            by_cases hvC : v ∈ C
            · exact Or.inr hvC
            · left
              obtain ⟨uU, huU, rfl⟩ := Finset.mem_image.mp huH
              have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvC⟩
              have hr : GU.Reachable ⟨u0, hu0U⟩ ⟨v, hvU⟩ :=
                (Finset.mem_filter.mp huU).2.trans (Adj.reachable (huv : GU.Adj uU ⟨v, hvU⟩))
              exact Finset.mem_image_of_mem Subtype.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
          exact no_component_ge2 G h2c hd4 hLge hLle hLeven hdeg hmax hnoodd f hfinj hfadj
            Hset hH2 hHdisj hHconn hHcomp
        · push Not at hU_edge
          exact no_isolated_outside_C G hnb hd4 hLge hLle hLeven hdeg hmax hnoodd f hfinj hfadj
            hU_ne hU_edge

/-- **Voss–Zuluaga Peeling Corollary**:
If `G` is 2-connected and non-bipartite on `m ≥ 2*k + 1` vertices (`k ≥ 2`) and contains NO odd
cycle of length `≥ 2*k + 1`, then `G` has a vertex of degree at most `k`. -/
theorem voss_zuluaga_peel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2c : IsTwoConnected G)
    (hnb : ¬ G.IsBipartite)
    {k : ℕ} (hk : 2 ≤ k)
    (hcard : 2 * k + 1 ≤ Fintype.card V)
    (hnoodd : ∀ L : ℕ, 2 * k + 1 ≤ L → L % 2 = 1 → ¬ (cycleGraph L ⊑ G))
    (hdirac : (3 ≤ Fintype.card V) → (∀ v : V, Fintype.card V ≤ 2 * G.degree v) → cycleGraph (Fintype.card V) ⊑ G)
    (hbondy : (4 ≤ Fintype.card V) → ¬ G.IsBipartite → cycleGraph (Fintype.card V) ⊑ G →
      ¬ (cycleGraph (Fintype.card V - 1) ⊑ G) → 4 * G.edgeFinset.card < Fintype.card V * Fintype.card V)
    (hlong : ∀ d : ℕ, 2 ≤ d → (∀ v : V, d ≤ G.degree v) →
      ∃ c : ℕ, min (Fintype.card V) (2 * d) ≤ c ∧ cycleGraph c ⊑ G) :
    ∃ v : V, G.degree v ≤ k := by
  by_contra hno
  push Not at hno
  obtain ⟨L, hLge, hLodd, hsub⟩ :=
    voss_zuluaga_odd_cycle G h2c hnb hk hcard (fun v => Nat.succ_le_of_lt (hno v)) hdirac hbondy hlong
  exact hnoodd L hLge hLodd hsub

end GraphLib

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro ⟨hdir, hbon, hlng⟩ n m hn hodd hm G _ hconn hnb hno
  rcases hodd with ⟨k, rfl⟩
  have h2c : GraphLib.IsTwoConnected G := ⟨by simpa [Fintype.card_fin] using (by omega : 3 ≤ m), hconn⟩
  have hno' : ∀ L : ℕ, 2 * k + 1 ≤ L → L % 2 = 1 → ¬ ((SimpleGraph.cycleGraph L).IsContained G) :=
    fun L hL hmod => hno L hL (Nat.odd_iff.mpr hmod)
  have hres := GraphLib.voss_zuluaga_peel G h2c hnb (by omega : 2 ≤ k)
    (by simpa [Fintype.card_fin] using hm) hno'
    (fun h3 hdeg => by
      have h := hdir m (by simpa [Fintype.card_fin] using h3) G (by simpa [Fintype.card_fin] using hdeg)
      rwa [Fintype.card_fin])
    (fun h4 hnb' hc hnp => by
      rw [Fintype.card_fin] at h4 hc hnp ⊢
      exact hbon m h4 G hnb' hc hnp)
    (fun d hd hdeg => by
      have h := hlng m d hd (by omega) G hconn hdeg
      rwa [Fintype.card_fin])
  simpa [show (2 * k + 1 - 1) / 2 = k by omega] using hres
