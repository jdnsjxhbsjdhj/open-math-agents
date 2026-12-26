import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @shtorin
-- Credit: @pankajarm
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/165526
/-
# An alternating path between odd circuits

For the no-crossing case in @MBimrose #293995. The cycle partner construction follows
@shtorin's joined case #165526, building on #118897 and @LordMike #16798.

Choose one vertex on each odd circuit of G minus N (the representative of its component).
Pair all remaining vertices along their circuits. Pair the two chosen vertices with an
auxiliary edge in the complete graph, giving a perfect matching M.
The symmetric difference of M and N consists of alternating cycles.
Deleting the auxiliary edge leaves its two ends connected inside G.
Both end edges of a simple path between them must belong to N.
-/

section

open SimpleGraph OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1
open scoped symmDiff

variable {V : Type} [Fintype V]

/-- A cycle based at `r` carries an involution pairing each vertex with a neighbour on the
cycle; when the length is odd, `r` is left out. Positions `i` and `i ± 1` are paired. -/
lemma FanRaspaudOddPath.cyc {G : SimpleGraph V} {r : V} {p : G.Walk r r} (hp : p.IsCycle) :
    ∃ g : V → V, ∀ v ∈ p.support, (Odd p.length → v ≠ r) →
      (Odd p.length → g v ≠ r) ∧ g (g v) = v ∧ G.Adj v (g v) := by
  have h3 := hp.three_le_length
  have hinj : Set.InjOn p.getVert (Set.Ico (p.length % 2) p.length) :=
    hp.getVert_injOn'.mono fun i hi => Nat.le_sub_one_of_lt hi.2
  let f := Function.invFunOn p.getVert (Set.Ico (p.length % 2) p.length)
  refine ⟨fun v => p.getVert (f v + 1 - (f v + p.length) % 2 * 2), fun v hv hvr => ?_⟩
  obtain ⟨i, ⟨h1, h2⟩, rfl⟩ : ∃ i ∈ Set.Ico (p.length % 2) p.length, p.getVert i = v := by
    obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have h := fun h => (hp.getVert_endpoint_iff hn).not.mp (hvr (Nat.odd_iff.mpr h))
    by_cases e : n = p.length
    · exact ⟨0, ⟨by omega, by omega⟩, by simp [e]⟩
    · exact ⟨n, ⟨by omega, by omega⟩, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = i + 1 - (i + p.length) % 2 * 2 := ⟨_, rfl⟩
  have e1 : f (p.getVert i) = i := hinj.leftInvOn_invFunOn ⟨h1, h2⟩
  have e2 : f (p.getVert k) = k := hinj.leftInvOn_invFunOn ⟨by omega, by omega⟩
  simp only [e1, ← hk, e2]
  refine ⟨fun h e => ?_, by rw [show k + 1 - (k + p.length) % 2 * 2 = i by omega], ?_⟩
  · have := (hp.getVert_endpoint_iff (by omega)).mp e
    have := Nat.odd_iff.mp h
    omega
  · rcases (by omega : k = i + 1 ∨ i = k + 1) with rfl | rfl
    · exact p.adj_getVert_succ h2
    · exact (p.adj_getVert_succ (by omega)).symm

/-- The symmetric difference with a perfect matching `M` of the complete graph containing the
non-edge `xy` of `N`, minus `xy`, is an alternating graph inside `G` joining `x` to `y`. -/
theorem FanRaspaudOddPath.aux {G : SimpleGraph V} {N : G.Subgraph} (hN : N.IsPerfectMatching)
    {x y : V} (hn : ¬ N.Adj x y) {M : (⊤ : SimpleGraph V).Subgraph}
    (hM : M.IsPerfectMatching) (hxy : M.Adj x y)
    (hsub : ∀ v w, M.Adj v w → v ≠ x → v ≠ y → G.Adj v w) :
    ∃ A : SimpleGraph V, A ≤ G ∧ A.Reachable x y ∧ A.IsAlternating N.spanningCoe ∧
      (∀ v, A.Adj x v → N.Adj x v) ∧ (∀ v, A.Adj y v → N.Adj y v) := by
  have hal := hN.isAlternating_symmDiff_left hM
  have h1 : (N.spanningCoe ∆ M.spanningCoe).Adj x y := by simp [symmDiff_def, hn, hxy]
  refine ⟨_, fun v w h => ?_, (hN.symmDiff_isCycles hM).reachable_deleteEdges h1,
    hal.mono (deleteEdges_le _), fun v h => ?_, fun v h => ?_⟩ <;>
    obtain ⟨h, h'⟩ := deleteEdges_adj.mp h
  · rcases h with ⟨hn', -⟩ | ⟨hm, -⟩
    · exact N.adj_sub hn'
    refine hsub v w hm ?_ ?_ <;> rintro rfl <;> apply h'
    · rw [hM.1.eq_of_adj_left hm hxy]; exact rfl
    · rw [hM.1.eq_of_adj_left hm hxy.symm]; exact Sym2.eq_swap
  · exact (hal (by rintro rfl; exact h' rfl) h h1).2 hn
  · exact (hal (by rintro rfl; exact h' Sym2.eq_swap) h h1.symm).2 fun h => hn h.symm

/-- On a path whose end edges lie in `N`, alternation forces the parity pattern and odd length. -/
theorem FanRaspaudOddPath.par {G N : SimpleGraph V} {x y : V} (hn : x ≠ y)
    (halt : G.IsAlternating N) (hx : ∀ v, G.Adj x v → N.Adj x v)
    (hy : ∀ v, G.Adj y v → N.Adj y v) (Q : G.Walk x y) (hp : Q.IsPath) :
    (∀ i : Fin Q.edges.length, (Q.edges.get i ∈ N.edgeSet ↔ Even i.val)) ∧ Odd Q.length := by
  have step : ∀ i < Q.length, (N.Adj (Q.getVert i) (Q.getVert (i + 1)) ↔ Even i) := by
    intro i
    induction i with
    | zero =>
      intro h
      have := Q.adj_getVert_succ h
      rw [Q.getVert_zero] at this ⊢
      exact iff_of_true (hx _ this) .zero
    | succ i ih =>
      intro h
      have := halt (fun e => absurd (hp.getVert_injOn (show i + 1 + 1 ≤ Q.length by omega)
        (show i ≤ Q.length by omega) e) (by omega)) (Q.adj_getVert_succ h)
        (Q.adj_getVert_succ (by omega : i < Q.length)).symm
      rw [N.adj_comm _ (Q.getVert i), ih (by omega)] at this
      exact this.trans Nat.even_add_one.symm
  refine ⟨fun i => by
    rw [List.get_eq_getElem, Walk.getElem_edges i.isLt, mem_edgeSet]
    exact step _ (by simpa using i.isLt), ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (mt Walk.eq_of_length_eq_zero hn : Q.length ≠ 0)
  have h := Q.adj_getVert_succ (i := k) (by omega)
  rw [← hk, Q.getVert_length] at h
  rw [hk]
  exact ((step k (by omega)).mp (by rw [← hk, Q.getVert_length]; exact (hy _ h.symm).symm)).add_one

theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1_H2_R1.H3 := by
  intro V _ _ G _ hcub _ N hN h2 hno
  classical
  set F := G.deleteEdges N.edgeSet
  obtain ⟨a, b, hab, hboth⟩ := Set.ncard_eq_two.mp h2
  have ho (c : F.ConnectedComponent) : Odd c.supp.ncard ↔ c = a ∨ c = b := Set.ext_iff.mp hboth c
  have ha : F.connectedComponentMk a.out = a := a.out_eq
  have hb : F.connectedComponentMk b.out = b := b.out_eq
  have hxy : a.out ≠ b.out := fun h => hab (by rw [← ha, h, hb])
  have hn2 (v) : (F.neighborSet v).ncard = 2 := by
    rw [Set.ncard_eq_toFinset_card', ← neighborFinset_def, card_neighborFinset_eq_degree]
    exact degree_deleteEdges_eq_two hcub hN v
  -- each circuit, based at the representative of its component, is paired off
  have hpart (c : F.ConnectedComponent) : ∃ g : V → V, ∀ v ∈ c.supp, v ≠ a.out → v ≠ b.out →
      g v ≠ a.out ∧ g v ≠ b.out ∧ g (g v) = v ∧ F.Adj v (g v) := by
    obtain ⟨p, hp, hc⟩ := IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (fun v _ => hn2 v)
      (c.out_eq : c.out ∈ c.supp) (Set.nonempty_of_ncard_ne_zero (by simp [hn2]))
    obtain ⟨g, hg⟩ := FanRaspaudOddPath.cyc hp
    rw [← IsCycle_ncard_verts hp, hc] at hg
    refine ⟨g, fun v hv h1 h2 => ?_⟩
    obtain ⟨h3, h4, h5⟩ := hg v (by rwa [← p.mem_verts_toSubgraph, hc]) fun h => by
      rcases (ho c).mp h with rfl | rfl <;> assumption
    have hgc : F.connectedComponentMk (g v) = c := c.mem_supp_of_adj_mem_supp hv h5
    refine ⟨fun e => ?_, fun e => ?_, h4, h5⟩ <;> rw [e] at hgc
    · rw [ha] at hgc; subst hgc; exact h3 ((ho _).2 (.inl rfl)) e
    · rw [hb] at hgc; subst hgc; exact h3 ((ho _).2 (.inr rfl)) e
  choose g hg using hpart
  let f : V → V := fun v =>
    if v = a.out then b.out else if v = b.out then a.out else g (F.connectedComponentMk v) v
  have hf (v) : f (f v) = v ∧ v ≠ f v ∧ (v ≠ a.out → v ≠ b.out → F.Adj v (f v)) := by
    by_cases h1 : v = a.out
    · subst h1; simp [f, hxy, hxy.symm]
    by_cases h2 : v = b.out
    · subst h2; simp [f, hxy.symm]
    obtain ⟨h3, h4, h5, h6⟩ := hg _ v rfl h1 h2
    simp [f, h1, h2, h3, h4, ← ConnectedComponent.connectedComponentMk_eq_of_adj h6, h5, h6.ne, h6]
  let M : (⊤ : SimpleGraph V).Subgraph :=
    { verts := Set.univ
      Adj := fun v w => w = f v
      adj_sub := fun h => h ▸ (top_adj _ _).mpr (hf _).2.1
      edge_vert := fun _ => trivial
      symm := ⟨fun v w h => by rw [h, (hf v).1]⟩ }
  obtain ⟨A, hle, hr, halt, hx, hy⟩ := FanRaspaudOddPath.aux hN
    (fun h => hno ⟨_, _, h, (ho _).2 (.inl ha), (ho _).2 (.inr hb), by rwa [ha, hb]⟩)
    (Subgraph.isPerfectMatching_iff.mpr fun v => ⟨f v, rfl, fun w h => h⟩ : M.IsPerfectMatching)
    (if_pos rfl : f a.out = b.out).symm
    fun v w (h : w = f v) h1 h2 => h ▸ (deleteEdges_adj.mp ((hf v).2.2 h1 h2)).1
  obtain ⟨Q, hQ⟩ := hr.exists_isPath
  obtain ⟨hpar, hodd⟩ := FanRaspaudOddPath.par hxy halt hx hy Q hQ
  exact ⟨_, _, Q.mapLe hle, hxy, (Walk.isPath_mapLe hle).mpr hQ, (ho _).2 (.inl ha),
    (ho _).2 (.inr hb), by rwa [ha, hb], Walk.edges_mapLe_eq_edges hle Q ▸ hpar, by simpa using hodd⟩

end
