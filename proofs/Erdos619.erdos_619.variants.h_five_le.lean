import FormalConjectures.ErdosProblems.«619»

/-!
Shortened proof of `Erdos619.erdos_619.variants.h_five_le` (following Erdős–Gyárfás–Ruszinkó).
-/

open Finset SimpleGraph

namespace OMA.E619

private lemma indep_dom {V : Type*} (G : SimpleGraph V) (C : Finset V) :
    ∃ S ⊆ C, G.IsIndepSet (S : Set V) ∧ ∀ v ∈ C, v ∈ S ∨ ∃ x ∈ S, G.Adj v x := by
  classical
  obtain ⟨S, hS, hmax⟩ := exists_max_image
    (C.powerset.filter fun S : Finset V => G.IsIndepSet (S : Set V)) card
    ⟨∅, by simp [isIndepSet_iff]⟩
  obtain ⟨hSC, hi⟩ := mem_filter.1 hS
  refine ⟨S, mem_powerset.1 hSC, hi, fun v hv => or_iff_not_imp_left.2 fun hvS => ?_⟩
  by_contra! hn
  have hcard := hmax (insert v S) (mem_filter.2 ⟨mem_powerset.2
    (insert_subset_iff.2 ⟨hv, mem_powerset.1 hSC⟩), fun x hx y hy hxy hA => by
      rcases mem_insert.1 hx with rfl | hxS <;> rcases mem_insert.1 hy with rfl | hyS
      · exact hxy rfl
      · exact hn y hyS hA
      · exact hn x hxS hA.symm
      · exact hi hxS hyS hxy hA⟩)
  rw [card_insert_of_notMem hvS] at hcard; omega

private def ext {V : Type*} (G : SimpleGraph V) (F : Finset (Sym2 V)) : SimpleGraph V :=
  G ⊔ fromEdgeSet (F : Set (Sym2 V))

private lemma star_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V} {p x y : V} {S : Finset V} (hp : p ∉ S) :
    (ext G (S.image fun z => s(p, z))).Adj x y ↔
      G.Adj x y ∨ (x = p ∧ y ∈ S) ∨ (y = p ∧ x ∈ S) := by
  simp only [ext, sup_adj, fromEdgeSet_adj, mem_coe, mem_image, Sym2.eq_iff]
  constructor
  · rintro (h | ⟨⟨v, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, _⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, hv⟩)
    · exact Or.inr (Or.inr ⟨rfl, hv⟩)
  · rintro (h | ⟨rfl, hy⟩ | ⟨rfl, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨y, hy, Or.inl ⟨rfl, rfl⟩⟩, fun h => hp (h ▸ hy)⟩
    · exact Or.inr ⟨⟨x, hx, Or.inr ⟨rfl, rfl⟩⟩, fun h => hp (h ▸ hx)⟩

private lemma star_cf {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hG : G.CliqueFree 3)
    {p : V} {S : Finset V} (hp : p ∉ S) (hi : G.IsIndepSet (S : Set V))
    (hfar : ∀ x ∈ S, 2 < G.edist p x) :
    (ext G (S.image fun z => s(p, z))).CliqueFree 3 := by
  let H := ext G (S.image fun z => s(p, z))
  have hnp {x y : V} (hx : x ≠ p) (hy : y ≠ p) (ha : H.Adj x y) : G.Adj x y := by
    rcases (star_adj hp).1 ha with h | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact h; exact (hx rfl).elim; exact (hy rfl).elim]
  have hpiv {x : V} (ha : H.Adj p x) : G.Adj p x ∨ x ∈ S := by
    rcases (star_adj hp).1 ha with h | ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h; exact (hp h).elim]
  have hno {x y : V} (hx : H.Adj p x) (hy : H.Adj p y) (hxy : H.Adj x y) : False := by
    have he := hnp hx.ne.symm hy.ne.symm hxy
    rcases hpiv hx with hx | hx <;> rcases hpiv hy with hy | hy
    · exact hG _ (is3Clique_triple_iff.2 ⟨hx, hy, he⟩)
    · exact (hfar y hy).not_ge (G.edist_triangle.trans (add_le_add (G.edist_le_one_iff_adj_or_eq.2 (Or.inl hx))
        (G.edist_le_one_iff_adj_or_eq.2 (Or.inl he))))
    · exact (hfar x hx).not_ge (G.edist_triangle.trans (add_le_add (G.edist_le_one_iff_adj_or_eq.2 (Or.inl hy))
        (G.edist_le_one_iff_adj_or_eq.2 (Or.inl he.symm))))
    · exact hi hx hy he.ne he
  intro T hT
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.1 hT
  by_cases hx : x = p; · subst x; exact hno hxy hxz hyz
  by_cases hy : y = p; · subst y; exact hno hxy.symm hyz hxz
  by_cases hz : z = p; · subst z; exact hno hxz.symm hyz.symm hxy
  exact hG _ (is3Clique_triple_iff.2 ⟨hnp hx hy hxy, hnp hx hz hxz, hnp hy hz hyz⟩)

private lemma close_centers {V : Type*} [DecidableEq V] (C : Finset V) (G : SimpleGraph V)
    (hG : G.CliqueFree 3) :
    ∃ F : Finset (Sym2 V), F.card ≤ C.card - 1 ∧ (ext G F).CliqueFree 3 ∧
      ∀ x ∈ C, ∀ y ∈ C, (ext G F).edist x y ≤ 3 := by
  classical
  induction C using strongInductionOn generalizing G with
  | _ C ih =>
    by_cases hC : C = ∅
    · subst C; exact ⟨∅, by simp, by simpa [ext] using hG, by simp⟩
    obtain ⟨p, hpC⟩ := nonempty_iff_ne_empty.2 hC
    obtain ⟨S, hSA, hInd, hdom⟩ := indep_dom G (C.filter fun x => 2 < G.edist p x)
    have hSC : S ⊆ C := hSA.trans (filter_subset _ _)
    have hfar (x : V) (hx : x ∈ S) : 2 < G.edist p x := (mem_filter.1 (hSA hx)).2
    have hpS : p ∉ S := fun hp => by simpa using hfar p hp
    let E := S.image fun z => s(p, z)
    let H := ext G E
    have hnear (x : V) (hx : x ∈ C) : H.edist p x ≤ 2 := by
      by_cases hf : 2 < G.edist p x
      · rcases hdom x (mem_filter.2 ⟨hx, hf⟩) with hs | ⟨z, hz, hxz⟩
        · exact (H.edist_le_one_iff_adj_or_eq.2 (Or.inl ((star_adj hpS).2 (Or.inr (Or.inl ⟨rfl, hs⟩))))).trans (by decide)
        · exact H.edist_triangle.trans (add_le_add
            (H.edist_le_one_iff_adj_or_eq.2 (Or.inl ((star_adj hpS).2 (Or.inr (Or.inl ⟨rfl, hz⟩)))))
            (H.edist_le_one_iff_adj_or_eq.2 (Or.inl ((le_sup_left : G ≤ H) hxz.symm))))
      · exact (edist_anti le_sup_left).trans (le_of_not_gt hf)
    let D := insert p S
    let R := C \ D
    have hDC : D ⊆ C := insert_subset_iff.2 ⟨hpC, hSC⟩
    have hR : R ⊂ C := Finset.ssubset_iff_subset_ne.2 ⟨sdiff_subset, fun he =>
      (mem_sdiff.1 (show p ∈ R from he.symm ▸ hpC)).2 (mem_insert_self _ _)⟩
    have hrem (x : V) (hx : x ∈ D) (y : V) (hy : y ∈ C) : H.edist x y ≤ 3 := by
      rcases mem_insert.1 hx with rfl | hs
      · exact (hnear y hy).trans (by decide)
      · exact H.edist_triangle.trans (add_le_add
          (H.edist_le_one_iff_adj_or_eq.2 (Or.inl ((star_adj hpS).2 (Or.inr (Or.inl ⟨rfl, hs⟩))).symm))
          (hnear y hy))
    obtain ⟨F, hFcard, hFtri, hFdist⟩ := ih R hR H (star_cf hG hpS hInd hfar)
    have hcard : R.card + (S.card + 1) = C.card := by
      simpa [R, D, card_insert_of_notMem hpS] using card_sdiff_add_card_eq_card hDC
    have hEF : ext G (E ∪ F) = ext H F := by
      simp only [ext, H, coe_union, fromEdgeSet_union, sup_assoc]
    refine ⟨E ∪ F, ?_, hEF ▸ hFtri, fun x hx y hy => ?_⟩
    · have := card_union_le E F; have : E.card ≤ S.card := card_image_le; omega
    · rw [hEF]
      by_cases hxD : x ∈ D; · exact (edist_anti le_sup_left).trans (hrem x hxD y hy)
      by_cases hyD : y ∈ D; · rw [SimpleGraph.edist_comm]; exact (edist_anti le_sup_left).trans (hrem y hyD x hx)
      exact hFdist x (mem_sdiff.2 ⟨hx, hxD⟩) y (mem_sdiff.2 ⟨hy, hyD⟩)

end OMA.E619

open Finset SimpleGraph OMA.E619 in
theorem OMA.solution : type_of% @Erdos619.erdos_619.variants.h_five_le := by
  intro V _ G hG htri
  classical
  have : Nonempty V := hG.nonempty
  by_cases hType : Nontrivial V
  · obtain ⟨S, _, hi, hs⟩ := indep_dom G univ
    let T := univ \ S
    have hdS (v : V) : ∃ c ∈ S, G.edist v c ≤ 1 := by
      rcases hs v (mem_univ _) with hv | ⟨c, hc, hvc⟩
      · exact ⟨v, hv, by simp⟩
      · exact ⟨c, hc, G.edist_le_one_iff_adj_or_eq.2 (Or.inl hvc)⟩
    have hdT (v : V) : ∃ c ∈ T, G.edist v c ≤ 1 := by
      by_cases hv : v ∈ S
      · obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
        exact ⟨w, mem_sdiff.2 ⟨mem_univ _, fun hwS => hi hv hwS hw.ne hw⟩,
          G.edist_le_one_iff_adj_or_eq.2 (Or.inl hw)⟩
      · exact ⟨v, mem_sdiff.2 ⟨mem_univ _, hv⟩, by simp⟩
    have hcard : T.card + S.card = Fintype.card V := by simpa [T] using card_sdiff_add_card_eq_card (subset_univ S)
    obtain ⟨s, hsS, _⟩ := hdS (Classical.arbitrary V)
    obtain ⟨t, htT, _⟩ := hdT (Classical.arbitrary V)
    obtain ⟨C, hC, hCcard, hdom⟩ : ∃ C : Finset V, C.Nonempty ∧ 2 * C.card ≤ Fintype.card V ∧
        ∀ v, ∃ c ∈ C, G.edist v c ≤ 1 :=
      if hc : S.card ≤ T.card then ⟨S, ⟨s, hsS⟩, by omega, hdS⟩ else ⟨T, ⟨t, htT⟩, by omega, hdT⟩
    obtain ⟨F, hFcard, hFtri, hFdist⟩ := close_centers C G htri
    let H := ext G F
    have hdiam : H.ediam ≤ 5 := ediam_le_of_edist_le fun u v => by
      obtain ⟨x, hx, hux⟩ := hdom u; obtain ⟨y, hy, hvy⟩ := hdom v
      exact H.edist_triangle.trans (add_le_add (H.edist_triangle.trans (add_le_add
        ((edist_anti le_sup_left).trans hux) (hFdist x hx y hy)))
        (show H.edist y v ≤ 1 by rw [SimpleGraph.edist_comm]; exact (edist_anti le_sup_left).trans hvy))
    have hsub : (H \ G).edgeSet ⊆ (F : Set (Sym2 V)) := by
      dsimp only [H, E619.ext]
      rw [edgeSet_sdiff, edgeSet_sup, edgeSet_fromEdgeSet]
      intro e he; exact he.1.elim (fun hg => (he.2 hg).elim) (fun hf => hf.1)
    have hinf : Erdos619.minNewEdges 5 G ≤ (H \ G).edgeSet.ncard :=
      Nat.sInf_le ⟨H, le_sup_left, hFtri, hdiam, rfl⟩
    have hbudget := hinf.trans (by simpa using Set.ncard_le_ncard hsub)
    have hCpos := card_pos.2 hC
    have hnR : (2 : ℝ) * Erdos619.minNewEdges 5 G + 1 ≤ Fintype.card V := by exact_mod_cast (by omega : 2 * Erdos619.minNewEdges 5 G + 1 ≤ Fintype.card V)
    linarith
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.1 hType
    rw [Erdos619.erdos_619.test.minNewEdges_eq_zero htri (by rw [ediam_eq_zero_of_subsingleton]; decide)]
    have : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
    linarith
