import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1_H2_R1

-- Credit: @MBimrose, @shtorin, @LordMike
/-!
In the short alternating path case of @MBimrose (#293995), replace the middle
edge of a matching on the cycles by the two end edges of the path. Plesník's
theorem then avoids both end edges. This proves the short path hypothesis
of the reduction, part of the oddness-two argument for Fan–Raspaud.

The cycle coordinates, the matching construction and the assembly of the
triple adapt @shtorin's joined case (#165526). The parity choice below
handles both even cycles and odd cycles minus the base vertex. On the middle
cycle the base is the first middle vertex and the cycle is oriented along the
middle edge, so the matching contains it. The degree and Plesník lemmas are
from @shtorin (#118897) under the oddness split of @LordMike. For the general
oddness-two result see E. Máčajová and M. Škoviera, Sparsely intersecting
perfect matchings in cubic graphs, Combinatorica 34 (2014), 61–94.
-/

namespace FanRaspaudShortPath

open SimpleGraph OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1

variable {V : Type}

/-- On the cycle of a component through `r` with second vertex `w`, pair consecutive positions,
starting at one exactly when the cycle is odd. -/
private theorem cycle_pairs [Fintype V] {F : SimpleGraph V} (hcyc : F.IsCycles)
    {c : F.ConnectedComponent} {r w : V} (hr : r ∈ c.supp) (hw : F.Adj r w) :
    ∃ g : V → V, (Even c.supp.ncard → g r = w) ∧ ∀ z ∈ c.supp, (Odd c.supp.ncard → z ≠ r) →
      g z ∈ c.supp ∧ (Odd c.supp.ncard → g z ≠ r) ∧ g (g z) = z ∧ F.Adj z (g z) := by
  classical
  obtain ⟨p, hp, hv⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hr ⟨w, hw⟩
  obtain ⟨p, hp, rfl, h⟩ := hp.exists_isCycle_snd_verts_eq
    ((hp.adj_toSubgraph_iff_of_isCycles hcyc p.start_mem_verts_toSubgraph w).2 hw)
  rw [← hv, ← h, IsCycle_ncard_verts hp]
  simp only [Walk.mem_verts_toSubgraph]
  have := hp.three_le_length
  let j (i : ℕ) := if i % 2 = p.length % 2 then i + 1 else i - 1
  obtain ⟨g, hg⟩ : ∃ g : V → V, ∀ i < p.length, g (p.getVert i) = p.getVert (j i) :=
    ⟨fun z => p.getVert (j (Function.invFunOn p.getVert {i | i ≤ p.length - 1} z)),
      fun i hi => by simp only [hp.getVert_injOn'.leftInvOn_invFunOn (Nat.le_sub_one_of_lt hi)]⟩
  have h0 := hg 0 (by omega)
  simp only [j, Walk.getVert_zero] at h0
  refine ⟨g, fun he => by simpa [Nat.even_iff.1 he] using h0, fun z hz he => ?_⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i < p.length, p.getVert i = z := by
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hz
    rcases hi.lt_or_eq with h | rfl
    exacts [⟨i, h, rfl⟩, ⟨0, by omega, by simp⟩]
  have hD : p.length % 2 ≤ i := by
    by_contra! h
    exact he (Nat.odd_iff.2 (by omega)) (by rw [show i = 0 by omega, Walk.getVert_zero])
  have hj : j i < p.length ∧ j (j i) = i := by simp only [j]; split_ifs <;> omega
  rw [hg i hi]
  refine ⟨p.getVert_mem_support _, fun ho h => he ho ?_, by rw [hg _ hj.1, hj.2], ?_⟩
  · rw [← hj.2, ← hg _ hj.1, h]
    simpa [Nat.odd_iff.1 ho] using h0
  · simp only [j]
    split_ifs
    · exact p.adj_getVert_succ hi
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      exact (p.adj_getVert_succ (by omega)).symm

private def Away (x y z : V) := z ≠ x ∧ z ≠ y

/-- The 2-factor admits a matching leaving just the two chosen endpoints exposed and containing
the middle edge `uv`. -/
private theorem matching_except [Fintype V] {F : SimpleGraph V} {x y u v : V}
    (hcyc : F.IsCycles) (hnb : ∀ z, (F.neighborSet z).Nonempty)
    (h2 : {c : F.ConnectedComponent | Odd c.supp.ncard}.ncard = 2)
    (hox : Odd (F.connectedComponentMk x).supp.ncard)
    (hoy : Odd (F.connectedComponentMk y).supp.ncard)
    (hne : F.connectedComponentMk x ≠ F.connectedComponentMk y) (huv : F.Adj u v)
    (hux : F.connectedComponentMk u ≠ F.connectedComponentMk x)
    (huy : F.connectedComponentMk u ≠ F.connectedComponentMk y) (hu : Away x y u) :
    ∃ g : V → V, g u = v ∧ ∀ z, Away x y z →
      Away x y (g z) ∧ g (g z) = z ∧ F.Adj z (g z) := by
  classical
  set cx := F.connectedComponentMk x
  set cy := F.connectedComponentMk y
  have hS : {cx, cy} = {c : F.ConnectedComponent | Odd c.supp.ncard} :=
    Set.eq_of_subset_of_ncard_le (Set.pair_subset hox hoy) (h2.trans_le (Set.ncard_pair hne).ge)
  have misses : ∀ (c : F.ConnectedComponent) w, c ≠ F.connectedComponentMk w →
      ∀ z ∈ c.supp, z ≠ w := by
    rintro c w h z hz rfl
    exact h (Eq.symm hz)
  have base : ∀ c : F.ConnectedComponent, ∃ r ∈ c.supp, (u ∈ c.supp → r = u) ∧ ∀ z ∈ c.supp,
      (Odd c.supp.ncard → z ≠ r) ↔ Away x y z := by
    intro c
    by_cases hx : c = cx
    · subst c
      refine ⟨x, rfl, fun h => (hux h).elim, fun z hz => ?_⟩
      have h : Odd cx.supp.ncard := hox
      simp [Away, h, misses cx y hne z hz]
    by_cases hy : c = cy
    · subst c
      refine ⟨y, rfl, fun h => (huy h).elim, fun z hz => ?_⟩
      have h : Odd cy.supp.ncard := hoy
      simp [Away, h, misses cy x hne.symm z hz]
    obtain ⟨r, hr⟩ := c.nonempty_supp
    have he : ¬ Odd c.supp.ncard := fun h => Or.elim (hS.symm.subset h) hx hy
    exact ⟨if u ∈ c.supp then u else r, by split_ifs <;> assumption, fun h => if_pos h,
      fun z hz => iff_of_true (fun h => (he h).elim) ⟨misses c x hx z hz, misses c y hy z hz⟩⟩
  have part : ∀ c : F.ConnectedComponent, ∃ g : V → V, (u ∈ c.supp → g u = v) ∧
      ∀ z ∈ c.supp, Away x y z →
        g z ∈ c.supp ∧ Away x y (g z) ∧ g (g z) = z ∧ F.Adj z (g z) := by
    intro c
    obtain ⟨r, hr, hru, hrz⟩ := base c
    obtain ⟨g, hgr, hg⟩ := cycle_pairs hcyc hr (w := if r = u then v else (hnb r).some)
      (by split_ifs with h; exacts [h ▸ huv, (hnb r).some_mem])
    refine ⟨g, fun h => ?_, fun z hz ha => ?_⟩
    · obtain rfl := hru h
      simpa using hgr (Nat.not_odd_iff_even.1 fun ho => (hrz _ h).2 hu ho rfl)
    · obtain ⟨hc, h, hi, hadj⟩ := hg z hz ((hrz z hz).mpr ha)
      exact ⟨hc, (hrz _ hc).mp h, hi, hadj⟩
  choose g hg using part
  refine ⟨fun z => g (F.connectedComponentMk z) z, (hg _).1 rfl, fun z ha => ?_⟩
  obtain ⟨hc, h, hi, hadj⟩ := (hg _).2 z rfl ha
  refine ⟨h, ?_, hadj⟩
  dsimp only
  rw [(ConnectedComponent.mem_supp_iff _ _).mp hc, hi]

/-- A short alternating walk starts with a matching edge. After it there
is either at most one cycle edge or exactly a cycle edge and a matching edge. -/
private theorem short_edges {G : SimpleGraph V} {N : G.Subgraph} {x y : V}
    (Q : G.Walk x y) (hxy : x ≠ y)
    (halt : ∀ i : Fin Q.edges.length, (Q.edges.get i ∈ N.edgeSet ↔ Even i.val))
    (hlen : Q.length ≤ 3) :
    ∃ u, N.Adj x u ∧ ((G.deleteEdges N.edgeSet).connectedComponentMk u =
        (G.deleteEdges N.edgeSet).connectedComponentMk y ∨
      ∃ v, (G.deleteEdges N.edgeSet).Adj u v ∧ N.Adj v y) := by
  cases Q with
  | nil => exact (hxy rfl).elim
  | cons hxu q =>
    rename_i u
    refine ⟨u, Subgraph.mem_edgeSet.mp ((halt ⟨0, by simp⟩).mpr (by exact ⟨0, rfl⟩)), ?_⟩
    cases q with
    | nil => exact Or.inl rfl
    | cons huv p =>
      rename_i v
      have hf : (G.deleteEdges N.edgeSet).Adj u v :=
        deleteEdges_adj.mpr ⟨huv, fun h => by simpa using (halt ⟨1, by simp⟩).mp h⟩
      cases p with
      | nil => exact Or.inl (ConnectedComponent.connectedComponentMk_eq_of_adj hf)
      | cons hvw r =>
        cases r with
        | nil =>
          exact Or.inr ⟨v, hf, Subgraph.mem_edgeSet.mp ((halt ⟨2, by simp⟩).mpr ⟨1, rfl⟩)⟩
        | cons _ _ => simp only [Walk.length_cons] at hlen; omega

/-- Remove the middle pair, match the four special vertices along the
path, and choose the third perfect matching to avoid both end edges. -/
private theorem switch [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : BergeFulkersonConjecture.IsCubic G) (hbr : G.IsBridgeless)
    {N : G.Subgraph} (hN : N.IsPerfectMatching) {x y u v : V}
    (hxu : N.Adj x u) (hvy : N.Adj v y) (hu : Away x y u)
    (g : V → V) (hgu : g u = v)
    (hg : ∀ z, Away x y z → Away x y (g z) ∧ g (g z) = z ∧
      (G.deleteEdges N.edgeSet).Adj z (g z)) :
    ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet) := by
  classical
  let D : Finset V := {x, y, u, v}
  let E : Finset (Sym2 V) := {s(x, u), s(v, y)}
  have hn := Subgraph.isPerfectMatching_iff.mp hN
  choose p hp using fun z => (hn z).exists
  have hspecial : ∀ z ∈ D, p z ∈ D ∧ s(z, p z) ∈ E := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [(hn _).unique (hp _) hxu]; simp [D, E]
    · rw [(hn _).unique (hp _) hvy.symm, Sym2.eq_swap]; simp [D, E]
    · rw [(hn _).unique (hp _) hxu.symm, Sym2.eq_swap]; simp [D, E]
    · rw [(hn _).unique (hp _) hvy]; simp [D, E]
  have hgv : g v = u := by rw [← hgu]; exact (hg _ hu).2.1
  let f (z : V) := if z ∈ D then p z else g z
  have hf : ∀ z, f (f z) = z ∧ G.Adj z (f z) ∧ (s(z, f z) ∈ N.edgeSet → s(z, f z) ∈ E) := by
    intro z
    by_cases hz : z ∈ D
    · obtain ⟨hpz, he⟩ := hspecial z hz
      simp only [f, if_pos hz, if_pos hpz]
      exact ⟨(hn _).unique (hp _) (hp z).symm, N.adj_sub (hp z), fun _ => he⟩
    · obtain ⟨⟨h1, h2⟩, hi, hadj⟩ :=
        hg z ⟨fun he => hz (by simp [D, he]), fun he => hz (by simp [D, he])⟩
      have hgz : g z ∉ D := by
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rintro (h | h | h | h)
        · exact h1 h
        · exact h2 h
        · rw [h, hgu] at hi
          exact hz (.inr (.inr (.inr hi.symm)))
        · rw [h, hgv] at hi
          exact hz (.inr (.inr (.inl hi.symm)))
      simp only [f, if_neg hz, if_neg hgz]
      exact ⟨hi, (deleteEdges_adj.mp hadj).1, fun he => ((deleteEdges_adj.mp hadj).2 he).elim⟩
  let M₁ : G.Subgraph :=
    { verts := Set.univ
      Adj := fun a b => b = f a
      adj_sub := fun h => h ▸ (hf _).2.1
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun a b h => by rw [h, (hf a).1]⟩ }
  have hM₁ : M₁.IsPerfectMatching :=
    Subgraph.isPerfectMatching_iff.2 fun z => ⟨f z, rfl, fun _ h => h⟩
  obtain ⟨M₂, hM₂, havoid⟩ := plesnik hcub hbr E Finset.card_le_two
  refine ⟨![N, M₁, M₂], fun i => by fin_cases i <;> simpa, fun e ⟨h0, h1, h2⟩ => ?_⟩
  induction e with
  | _ a b =>
    obtain rfl : b = f a := h1
    exact havoid _ ((hf a).2.2 h0) h2

private theorem result : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1_H2_R1.H1 := by
  intro V _ _ G _ hcub hbr N hN h2 hno x y Q hxy _hpath hox hoy hne halt hlen
  classical
  obtain ⟨u, hxu, htail⟩ := short_edges (N := N) Q hxy halt hlen
  set F := G.deleteEdges N.edgeSet
  have huy : F.connectedComponentMk u ≠ F.connectedComponentMk y := fun he =>
    hno ⟨x, u, hxu, hox, he ▸ hoy, fun h => hne (h.trans he)⟩
  obtain ⟨v, huv, hvy⟩ := htail.resolve_left huy
  have hux : F.connectedComponentMk u ≠ F.connectedComponentMk x := fun he => by
    have e := (ConnectedComponent.connectedComponentMk_eq_of_adj huv).symm.trans he
    exact hno ⟨v, y, hvy, e ▸ hox, hoy, e ▸ hne⟩
  have hn2 : ∀ z, (F.neighborSet z).ncard = 2 := fun z => by
    rw [Set.ncard_eq_toFinset_card', ← neighborFinset_def, card_neighborFinset_eq_degree,
      degree_deleteEdges_eq_two hcub hN]
  have hu : Away x y u := ⟨fun h => hux (h ▸ rfl), fun h => huy (h ▸ rfl)⟩
  obtain ⟨g, hgu, hg⟩ := matching_except (fun z _ => hn2 z)
    (fun z => Set.nonempty_of_ncard_ne_zero (by simp [hn2])) h2 hox hoy hne huv hux huy hu
  exact switch hcub hbr hN hxu hvy hu g hgu hg

end FanRaspaudShortPath

theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1_H2_R1.H1 :=
  FanRaspaudShortPath.result
