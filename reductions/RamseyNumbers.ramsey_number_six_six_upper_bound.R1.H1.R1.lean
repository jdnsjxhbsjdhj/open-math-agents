import OMAReductions.R_RamseyNumbers_ramsey_number_six_six_upper_bound_R1

/-!
The two smaller Ramsey bounds leave degrees 39 and 40. Since the order
is odd, some vertex has degree 40. Deleting it leaves a compatibility
problem for two smaller Ramsey graphs with arbitrary edges between them.
The neighborhood and degree arguments are adapted from the parent reduction.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_six_six_upper_bound_R1_H1_R1

open SimpleGraph RamseyNumbers

private lemma restrict_neighbors {n m k : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree (k + 1)) (v : Fin n) (f : Fin m ↪ Fin n)
    (hf : ∀ x, G.Adj v (f x)) : (G.comap f).CliqueFree k := by
    intro t ht
    have hnotv : v ∉ t.image f := by
      intro hv
      obtain ⟨x, _, hfx⟩ := Finset.mem_image.mp hv
      have hmem := hf x
      rw [hfx] at hmem
      exact G.ne_of_adj hmem rfl
    have hcard : (insert v (t.image f)).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hnotv, Finset.card_image_of_injective _ f.injective, ht.2]
    have hclq : G.IsClique (↑(insert v (t.image f)) : Set (Fin n)) := by
      rw [Finset.coe_insert, isClique_insert]
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        have hxy : x ≠ y := fun h => hab (congrArg f h)
        exact ht.1 hx hy hxy
      · intro a ha _
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
        exact hf x
    exact hG (insert v (t.image f)) ⟨hclq, hcard⟩

private lemma neighbor_card_lt_of_ramsey {n m k l : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (hG : G.CliqueFree (k + 1)) (hGc : Gᶜ.CliqueFree l)
    (hR : IsGraphRamsey m k l) (v : Fin n) :
    (G.neighborFinset v).card < m := by
  by_contra hge
  push Not at hge
  let S := G.neighborFinset v
  let eFin : Fin S.card ≃ S := S.equivFin.symm
  let f : Fin m ↪ Fin n :=
    (Fin.castLEEmb hge).trans (eFin.toEmbedding.trans (Function.Embedding.subtype _))
  let H : SimpleGraph (Fin m) := G.comap f
  have hH_cf : H.CliqueFree k := restrict_neighbors G hG v f fun x =>
    (mem_neighborFinset G v (f x)).mp (eFin (Fin.castLE hge x)).2
  have hHc_cf : Hᶜ.CliqueFree l := by
    have emb : H ↪g G := SimpleGraph.Embedding.comap f G
    have embc : Hᶜ ↪g Gᶜ := (SimpleGraph.Embedding.complEquiv (G := H) (H := G)).toFun emb
    exact SimpleGraph.CliqueFree.comap embc.isContained hGc
  exact hR H ⟨hH_cf, hHc_cf⟩
private lemma degree_add_compl_degree {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (v : Fin n) :
    G.degree v + Gᶜ.degree v = n - 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rw [mem_neighborFinset] at h1 h2
    exact h2.2 h1
  have hunion : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true,
      compl_adj]
    constructor
    · rintro (h | ⟨hne, _⟩)
      · exact (G.ne_of_adj h).symm
      · exact hne.symm
    · intro hne
      by_cases hadj : G.Adj v w
      · exact Or.inl hadj
      · exact Or.inr ⟨hne.symm, hadj⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin]

def H1 : Prop := IsGraphRamsey 41 4 6

def H2 : Prop := IsGraphRamsey 46 5 5

/-- Every joining of a 40-vertex graph without a 4-clique and a
44-vertex graph without an independent 5-set forces a forbidden set. -/
def H3 : Prop :=
  ∀ G : SimpleGraph (Fin 40 ⊕ Fin 44),
    (G.comap Sum.inl).CliqueFree 4 →
    (Gᶜ.comap Sum.inr).CliqueFree 5 →
    ¬ (G.CliqueFree 5 ∧ Gᶜ.CliqueFree 6)

theorem main : H1 → H2 → H3 →
    OMA.R_RamseyNumbers_ramsey_number_six_six_upper_bound_R1.H1 := by
  classical
  intro h1 h2 h3 G ⟨hg, hc⟩
  have hcc : Gᶜᶜ.CliqueFree 5 := by simpa using hg
  have hd (x : Fin 85) : G.degree x = 39 ∨ G.degree x = 40 := by
    have a := neighbor_card_lt_of_ramsey G hg hc h1 x
    have b := neighbor_card_lt_of_ramsey Gᶜ hc hcc h2 x
    rw [card_neighborFinset_eq_degree] at a b
    have := degree_add_compl_degree G x
    omega
  obtain ⟨v, hv⟩ : ∃ v, G.degree v = 40 := by
    by_contra! h
    have ho (x : Fin 85) : Odd (G.degree x) := by
      rw [(hd x).resolve_right (h x)]
      exact ⟨19, rfl⟩
    have he := G.even_card_odd_degree_vertices
    simp [ho] at he
    obtain ⟨k, hk⟩ := he
    omega
  have hw : Gᶜ.degree v = 44 := by
    have := degree_add_compl_degree G v
    omega
  let a := (G.neighborFinset v).equivFinOfCardEq
    (show (G.neighborFinset v).card = 40 by simpa using hv)
  let b := (Gᶜ.neighborFinset v).equivFinOfCardEq
    (show (Gᶜ.neighborFinset v).card = 44 by simpa using hw)
  let l := a.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let r := b.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hl (i : Fin 40) : G.Adj v (l i) := (mem_neighborFinset _ _ _).mp (a.symm i).2
  have hr (i : Fin 44) : Gᶜ.Adj v (r i) := (mem_neighborFinset _ _ _).mp (b.symm i).2
  have dis (i : Fin 40) (j : Fin 44) : l i ≠ r j := fun e => (hr j).2 (e ▸ hl i)
  let f : (Fin 40 ⊕ Fin 44) ↪ Fin 85 :=
    ⟨Sum.elim l r, by
      rintro (i|i) (j|j) e
      · exact congrArg Sum.inl (l.injective e)
      · exact (dis i j e).elim
      · exact (dis j i e.symm).elim
      · exact congrArg Sum.inr (r.injective e)⟩
  have emb := SimpleGraph.Embedding.comap f G
  have ec := (SimpleGraph.Embedding.complEquiv (G := G.comap f) (H := G)).toFun emb
  apply h3 (G.comap f) (restrict_neighbors G hg v l hl)
  · intro t ht
    apply restrict_neighbors Gᶜ hc v r hr t
    refine ⟨?_, ht.2⟩
    intro x hx y hy hxy
    exact ⟨r.injective.ne hxy, (ht.1 hx hy hxy).2⟩
  · exact ⟨CliqueFree.comap emb.isContained hg, CliqueFree.comap ec.isContained hc⟩

end OMA.R_RamseyNumbers_ramsey_number_six_six_upper_bound_R1_H1_R1
