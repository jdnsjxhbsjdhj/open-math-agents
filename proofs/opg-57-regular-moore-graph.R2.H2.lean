import OMAReductions.R_opg_57_regular_moore_graph_R2

-- Step opg-57-regular-moore-graph.R2.H2: equality in the Moore bound for diameter 2.
-- Credit: @jacobtop-tcg

namespace MooreTwo
open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- Nonadjacent distinct vertices are at distance two and have a common neighbor. -/
private theorem via (hd : G.ediam ≤ 2) {u v : V} (hne : u ≠ v) (hna : ¬ G.Adj u v) :
    G.edist u v = 2 ∧ ∃ x, G.Adj u x ∧ G.Adj x v := by
  have h : (G.commonNeighbors u v).Nonempty := by
    by_contra he
    exact not_lt_of_ge (edist_le_ediam.trans hd)
      (two_lt_edist_iff.mpr ⟨hne, hna, Set.not_nonempty_iff_eq_empty.mp he⟩)
  refine ⟨edist_eq_two_iff.mpr ⟨hne, hna, h⟩, ?_⟩
  obtain ⟨x, hx⟩ := h
  obtain ⟨hux, hvx⟩ := G.mem_commonNeighbors.mp hx
  exact ⟨x, hux, hvx.symm⟩

/-- One code for the root, plus d² ordered two-step walks. A walk returning
to the root is used to encode its first step instead. -/
private theorem rigid [Fintype V] [DecidableRel G.Adj] {d : ℕ}
    (hc : Fintype.card V = d ^ 2 + 1) (hr : G.IsRegularOfDegree d) (hd : G.ediam ≤ 2)
    (u v x : V) (hne : u ≠ v) (hux : G.Adj u x) (hxv : G.Adj x v) :
    ¬ G.Adj u v ∧ ∀ y, G.Adj u y → G.Adj y v → x = y := by
  classical
  let T := Option (Σ a : G.neighborSet u, G.neighborSet a.val)
  let f : T → V
    | none => u
    | some z => if z.2.val = u then z.1.val else z.2.val
  have sz (a : V) : Fintype.card (G.neighborSet a) = d :=
    (G.card_neighborSet_eq_degree a).trans (hr a)
  have card : Fintype.card T = Fintype.card V := by
    dsimp [T]
    rw [Fintype.card_option, Fintype.card_sigma, hc]
    simp [sz, sq]
  have onto : Function.Surjective f := by
    intro w
    by_cases huw : u = w
    · exact ⟨none, huw⟩
    by_cases ha : G.Adj u w
    · exact ⟨some ⟨⟨w, ha⟩, ⟨u, ha.symm⟩⟩, by simp [f]⟩
    obtain ⟨_, a, hua, haw⟩ := via hd huw ha
    exact ⟨some ⟨⟨a, hua⟩, ⟨w, haw⟩⟩, by simp [f, Ne.symm huw]⟩
  have inj := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto, card⟩).injective
  let first : T → V
    | none => u
    | some z => z.1.val
  let p : T := some ⟨⟨x, hux⟩, ⟨v, hxv⟩⟩
  have hp : f p = v := by simp [p, f, hne.symm]
  constructor
  · intro huv
    let q : T := some ⟨⟨v, huv⟩, ⟨u, huv.symm⟩⟩
    have hq : f q = v := by simp [q, f]
    exact hxv.ne (congrArg first (show p = q from inj (a₁ := p) (a₂ := q) (hp.trans hq.symm)))
  · intro y huy hyv
    let q : T := some ⟨⟨y, huy⟩, ⟨v, hyv⟩⟩
    have hq : f q = v := by simp [q, f, hne.symm]
    exact congrArg first (show p = q from inj (a₁ := p) (a₂ := q) (hp.trans hq.symm))

/-- A triangle would give a one-step and a two-step code. A quadrangle
would give two different intermediate vertices for a two-step code. -/
private theorem lower
    (r : ∀ u v x, u ≠ v → G.Adj u x → G.Adj x v →
      ¬ G.Adj u v ∧ ∀ y, G.Adj u y → G.Adj y v → x = y) :
    5 ≤ G.egirth := by
  rw [le_egirth]
  intro u p hp
  suffices h : 5 ≤ p.length by exact_mod_cast h
  have h3 := hp.three_le_length
  have hne : u ≠ p.getVert 2 := by
    intro h
    have := (hp.getVert_endpoint_iff (i := 2) (by omega)).mp h.symm
    omega
  have h12 : G.Adj p.snd (p.getVert 2) :=
    p.adj_getVert_succ (i := 1) (by omega)
  have hlast : G.Adj u p.penultimate := (Walk.adj_penultimate hp.not_nil).symm
  obtain ⟨hn, hu⟩ := r _ _ _ hne (Walk.adj_snd hp.not_nil) h12
  by_contra! h5
  by_cases h : p.length = 3
  · exact hn (by simpa [Walk.penultimate, h] using hlast)
  · have h23 : G.Adj (p.getVert 2) p.penultimate := by
      change G.Adj _ (p.getVert (p.length - 1))
      rw [show p.length - 1 = 2 + 1 by omega]
      exact p.adj_getVert_succ (by omega)
    exact hp.snd_ne_penultimate (hu _ hlast h23.symm)

/-- The chosen five distinct vertices with consecutive edges form a cycle. -/
private theorem upper {u a c y b : V}
    (hua : G.Adj u a) (hac : G.Adj a c) (hcy : G.Adj c y)
    (hyb : G.Adj y b) (hbu : G.Adj b u)
    (hay : a ≠ y) (hab : a ≠ b) (hcb : c ≠ b) (hcu : c ≠ u) (hyu : y ≠ u) :
    G.egirth ≤ 5 := by
  let p : G.Walk a u := .cons hac (.cons hcy (.cons hyb (.cons hbu .nil)))
  have hp : p.IsPath := by
    simp [p, Walk.isPath_def, hac.ne, hay, hab, hua.ne.symm, hcy.ne, hcb, hcu,
      hyb.ne, hyu, hbu.ne]
  have hw : (Walk.cons hua p).IsCycle := by
    refine (Walk.cons_isCycle_iff _ _).mpr ⟨hp, fun he => ?_⟩
    have he' := hp.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)
    simp [p] at he'
  simpa [p] using egirth_le_length hw

end MooreTwo

open SimpleGraph MooreTwo

theorem OMA.solution : OMA.R_opg_57_regular_moore_graph_R2.H2 := by
  intro d hd V _ G _ hc hr hD
  have r := rigid hc hr hD
  have large (u : V) : 1 < Fintype.card (G.neighborSet u) := by
    rw [G.card_neighborSet_eq_degree, hr u]
    exact hd
  obtain ⟨u⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨⟨a, hua⟩, ⟨b, hub⟩, h⟩ := Fintype.one_lt_card_iff.mp (large u)
  change G.Adj u a at hua
  change G.Adj u b at hub
  have hab : a ≠ b := fun e => h (Subtype.ext e)
  obtain ⟨⟨c, hac⟩, h'⟩ :=
    Fintype.exists_ne_of_one_lt_card (large a) ⟨u, hua.symm⟩
  change G.Adj a c at hac
  have hcu : c ≠ u := fun e => h' (Subtype.ext e)
  -- The three-edge path c-a-u-b cannot close up to a triangle or quadrangle.
  have hnab := (r _ _ _ hab hua.symm hub).1
  obtain ⟨hncu, mid⟩ := r _ _ _ hcu hac.symm hua.symm
  have hcb : c ≠ b := fun e => hnab (e ▸ hac)
  have hncb : ¬ G.Adj c b := fun hcb' => hab (mid _ hcb' hub.symm)
  obtain ⟨h2, y, hcy, hyb⟩ := via hD hcb hncb
  have hay : a ≠ y := fun e => hnab (e.symm ▸ hyb)
  have hyu : y ≠ u := fun e => hncu (e ▸ hcy)
  exact ⟨le_antisymm hD (h2 ▸ edist_le_ediam (G := G) (u := c) (v := b)),
    le_antisymm (upper hua hac hcy hyb hub.symm hay hab hcb hcu hyu) (lower r)⟩
