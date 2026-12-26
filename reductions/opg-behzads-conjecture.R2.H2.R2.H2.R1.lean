import OMAReductions.R_opg_behzads_conjecture_R2_H2_R2

-- Reduction opg-behzads-conjecture.R2.H2.R2.H2.R1 of step opg-behzads-conjecture.R2.H2.R2.H2
-- Credit: @erubboli

/-!
Hall obstruction for a low-degree star. Hold D fixed throughout the
induction, even if the maximum degree decreases. Isolate a vertex x of
degree d with 0 < 2d < D+2. In a coloring of the remainder every neighbor
w offers at least D+2−degree(w) colors for the edge xw. If these lists have
distinct representatives, x itself has at most 2d forbidden colors.

Thus any minimal obstruction has a set S among the neighbors of each such
x with at least three members and degree(w)+|S| > D+2 throughout S.
In particular a degree-three vertex needs three full-degree neighbors.
The two remaining cases are open; isolated vertices require no condition.
-/

namespace OMA.R_opg_behzads_conjecture_R2_H2_R2_H2_R1

open SimpleGraph Finset OMA.S_opg_behzads_conjecture

/-- Every nonisolated vertex already has high degree. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ), 7 ≤ D → (∀ v, G.degree v ≤ D) →
    (∀ v, 0 < G.degree v → D+2 ≤ 2*G.degree v) →
    ∃ (cv : V → Fin (D+2)) (ce : G.edgeSet → Fin (D+2)), IsTotalColoring G cv ce

/-- Low-degree vertices occur, but all have a heavy subset of neighbors. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ), 7 ≤ D → (∀ v, G.degree v ≤ D) →
    (∃ v, 0 < G.degree v ∧ 2*G.degree v < D+2) →
    (∀ v, 0 < G.degree v → 2*G.degree v < D+2 →
      ∃ S ⊆ G.neighborFinset v, 3 ≤ S.card ∧ ∀ w ∈ S, D+2 < G.degree w + S.card) →
    ∃ (cv : V → Fin (D+2)) (ce : G.edgeSet → Fin (D+2)), IsTotalColoring G cv ce

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

lemma star_colors (x : V) (bound : ∀ w, G.degree w ≤ D)
    (light : ¬ ∃ S ⊆ G.neighborFinset x, 3 ≤ S.card ∧ ∀ w ∈ S, D+2 < G.degree w + S.card)
    (cv : V → Fin (D+2)) (b : Sym2 V → Fin (D+2)) :
    ∃ g : V → Fin (D+2),
      (∀ u v, G.Adj x u → G.Adj x v → u ≠ v → g u ≠ g v) ∧
      (∀ u, G.Adj x u → g u ≠ cv u) ∧
      ∀ u v, G.Adj x u → G.Adj u v → v ≠ x → g u ≠ b s(u,v) := by
  classical
  let N := G.neighborFinset x
  let blocked (u : V) := insert (cv u) (((G.neighborFinset u).erase x).image (fun v => b s(u,v)))
  let L (u : N) := univ \ blocked u.val
  have size (u : N) : D+2 ≤ G.degree u.val + (L u).card := by
    have h := (G.mem_neighborFinset x u.val).mp u.property
    have he := (G.mem_neighborFinset u.val x).mpr h.symm
    have hpos := card_pos.mpr (show (G.neighborFinset u.val).Nonempty from ⟨x,he⟩)
    have hb : (blocked u.val).card ≤ G.degree u.val := by
      refine (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le 1).trans ?_)
      rw [card_erase_of_mem he,← G.card_neighborFinset_eq_degree]
      omega
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have hall (s : Finset N) : s.card ≤ (s.biUnion L).card := by
    by_contra! bad
    obtain ⟨u,hu⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt bad)
    have large : 3 ≤ s.card := by
      have := size u
      have := bound u.val
      have := card_le_card (subset_biUnion_of_mem L hu)
      omega
    apply light
    have he : (s.image Subtype.val).card = s.card := card_image_of_injective _ Subtype.val_injective
    refine ⟨s.image Subtype.val,?_,large.trans_eq he.symm,?_⟩
    · intro w hw
      obtain ⟨v,_,rfl⟩ := mem_image.mp hw
      exact v.property
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
      rw [he]
      have := size v
      have := card_le_card (subset_biUnion_of_mem L hv)
      omega
  obtain ⟨f,hf,free⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  let g (u : V) := if h : u ∈ N then f ⟨u,h⟩ else 0
  have hg (u : V) (h : G.Adj x u) : g u = f ⟨u,(G.mem_neighborFinset x u).mpr h⟩ :=
    dif_pos ((G.mem_neighborFinset x u).mpr h)
  have ok (u : V) (h : G.Adj x u) : g u ∉ blocked u := by
    rw [hg u h]
    exact (mem_sdiff.mp (free ⟨u,(G.mem_neighborFinset x u).mpr h⟩)).2
  refine ⟨g,?_,?_,?_⟩
  · intro u v hu hv hne he
    rw [hg u hu,hg v hv] at he
    exact hne (congrArg Subtype.val (hf he))
  · intro u hu he
    exact ok u hu (mem_insert.mpr (Or.inl he))
  · intro u v hu hv hne he
    exact ok u hu (mem_insert.mpr (Or.inr (mem_image.mpr
      ⟨v,mem_erase.mpr ⟨hne,(G.mem_neighborFinset _ _).mpr hv⟩,he.symm⟩)))

omit [Fintype V] [DecidableRel G.Adj] in
lemma assemble (cv : V → Fin (D+2)) (b : Sym2 V → Fin (D+2))
    (vert : ∀ u v, G.Adj u v → cv u ≠ cv v)
    (star : ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → b s(u,v) ≠ b s(u,w))
    (inc : ∀ u v, G.Adj u v → b s(u,v) ≠ cv u) :
    IsTotalColoring G cv (fun e => b e.val) := by
  have edge (e : G.edgeSet) (u : V) (h : u ∈ e.val) : G.Adj u (Sym2.Mem.other h) :=
    G.mem_edgeSet.mp (by rw [Sym2.other_spec h]; exact e.property)
  refine ⟨vert,?_,?_⟩
  · rintro e f ne ⟨u,he,hf⟩
    have hne : Sym2.Mem.other he ≠ Sym2.Mem.other hf := by
      intro eq
      exact ne (Subtype.ext (by rw [← Sym2.other_spec he,← Sym2.other_spec hf,eq]))
    have h := star u _ _ (edge e u he) (edge f u hf) hne
    rwa [Sym2.other_spec he,Sym2.other_spec hf] at h
  · intro e u he
    have h := inc u _ (edge e u he)
    rwa [Sym2.other_spec he] at h

lemma restore_star (x : V) (bound : ∀ w, G.degree w ≤ D)
    (small : 2*G.degree x < D+2)
    (light : ¬ ∃ S ⊆ G.neighborFinset x, 3 ≤ S.card ∧ ∀ w ∈ S, D+2 < G.degree w + S.card)
    (prev : ∃ (cv : V → Fin (D+2)) (ce : (G.deleteIncidenceSet x).edgeSet → Fin (D+2)),
      IsTotalColoring (G.deleteIncidenceSet x) cv ce) :
    ∃ (cv : V → Fin (D+2)) (ce : G.edgeSet → Fin (D+2)), IsTotalColoring G cv ce := by
  classical
  let H := G.deleteIncidenceSet x
  obtain ⟨cv,ce,vert,star,inc⟩ := prev
  let b (e : Sym2 V) := if he : e ∈ H.edgeSet then ce ⟨e,he⟩ else 0
  obtain ⟨g,inj,miss,safe⟩ := star_colors x bound light cv b
  let N := G.neighborFinset x
  have card : (N.image g ∪ N.image cv).card < (univ : Finset (Fin (D+2))).card := by
    rw [card_univ,Fintype.card_fin]
    refine (card_union_le _ _).trans_lt ?_
    refine (add_le_add card_image_le card_image_le).trans_lt ?_
    unfold N
    rw [G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨α,_,hα⟩ := exists_mem_notMem_of_card_lt_card card
  have absent (v : V) (hv : G.Adj x v) : α ≠ g v ∧ α ≠ cv v := by
    have hn : v ∈ N := (G.mem_neighborFinset _ _).mpr hv
    exact ⟨fun he => hα (mem_union_left _ (he.symm ▸ mem_image_of_mem g hn)),
      fun he => hα (mem_union_right _ (he.symm ▸ mem_image_of_mem cv hn))⟩
  let c (v : V) := if v = x then α else cv v
  let d (e : Sym2 V) := if he : x ∈ e then g (Sym2.Mem.other he) else b e
  have fresh (v : V) : d s(x,v) = g v := by
    have h := Sym2.mem_mk_left x v
    have hv : Sym2.Mem.other h = v := by
      rcases Sym2.eq_iff.mp (Sym2.other_spec h) with h | h <;> grind
    unfold d
    rw [dif_pos h,hv]
  have old (u v : V) (hu : u ≠ x) (hv : v ≠ x) : d s(u,v) = b s(u,v) :=
    dif_neg (fun h => (Sym2.mem_iff.mp h).elim hu.symm hv.symm)
  have kept (u v : V) (huv : G.Adj u v) (hu : u ≠ x) (hv : v ≠ x) :
      s(u,v) ∈ H.edgeSet := H.mem_edgeSet.mpr (deleteIncidenceSet_adj.mpr ⟨huv,hu,hv⟩)
  refine ⟨c,fun e => d e.val,assemble c d ?_ ?_ ?_⟩
  · intro u v huv
    by_cases hu : u=x
    · subst u
      simpa only [c,if_pos rfl,if_neg huv.ne'] using (absent v huv).2
    by_cases hv : v=x
    · subst v
      simpa only [c,if_pos rfl,if_neg hu] using (absent u huv.symm).2.symm
    simpa only [c,if_neg hu,if_neg hv] using vert u v (deleteIncidenceSet_adj.mpr ⟨huv,hu,hv⟩)
  · intro u v w huv huw ne
    by_cases hu : u=x
    · subst u; rw [fresh,fresh]; exact inj _ _ huv huw ne
    by_cases hv : v=x
    · subst v
      rw [Sym2.eq_swap (a := u) (b := x),fresh,old u w hu ne.symm]
      exact safe _ _ huv.symm huw ne.symm
    by_cases hw : w=x
    · subst w
      rw [Sym2.eq_swap (a := u) (b := x),fresh,old u v hu hv]
      exact (safe _ _ huw.symm huv hv).symm
    have he := kept u v huv hu hv
    have hf := kept u w huw hu hw
    rw [old u v hu hv,old u w hu hw]
    unfold b
    rw [dif_pos he,dif_pos hf]
    apply star _ _ _ ⟨u,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩
    intro eq
    have h : s(u,v)=s(u,w) := congrArg Subtype.val eq
    rcases Sym2.eq_iff.mp h with h|h <;> grind
  · intro u v huv
    by_cases hu : u=x
    · subst u; rw [fresh]; simpa only [c,if_pos rfl] using (absent v huv).1.symm
    by_cases hv : v=x
    · subst v
      rw [Sym2.eq_swap,fresh]
      simpa only [c,if_neg hu] using miss u huv.symm
    rw [old u v hu hv]
    unfold b c
    rw [dif_pos (kept u v huv hu hv),if_neg hu]
    exact inc _ _ (Sym2.mem_mk_left _ _)

lemma fewer_edges (x : V) (hx : 0 < G.degree x) :
    letI : DecidableRel (G.deleteIncidenceSet x).Adj := Classical.decRel _
    (G.deleteIncidenceSet x).edgeFinset.card < G.edgeFinset.card := by
  classical
  let dec : DecidableRel (G.deleteIncidenceSet x).Adj := Classical.decRel _
  have ne : (G.neighborFinset x).Nonempty := card_pos.mp (by rwa [G.card_neighborFinset_eq_degree])
  obtain ⟨y,hy⟩ := ne
  have hxy := (G.mem_neighborFinset x y).mp hy
  apply card_lt_card
  refine ⟨edgeFinset_mono (G.deleteIncidenceSet_le x),?_⟩
  intro sub
  have h := sub (G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hxy))
  rw [mem_edgeFinset,mem_edgeSet,deleteIncidenceSet_adj] at h
  exact h.2.1 rfl

lemma induction_on_edges (h₁ : H1) (h₂ : H2) (hD : 7 ≤ D) (m : ℕ) :
    ∀ (F : SimpleGraph V) [DecidableRel F.Adj], F.edgeFinset.card = m →
      (∀ w, F.degree w ≤ D) →
      ∃ (cv : V → Fin (D+2)) (ce : F.edgeSet → Fin (D+2)), IsTotalColoring F cv ce := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro F dec hm bound
    by_cases low : ∃ v, 0 < F.degree v ∧ 2*F.degree v < D+2
    · by_cases heavy : ∀ v, 0 < F.degree v → 2*F.degree v < D+2 →
          ∃ S ⊆ F.neighborFinset v, 3 ≤ S.card ∧ ∀ w ∈ S, D+2 < F.degree w + S.card
      · exact h₂ V F D hD bound low heavy
      · obtain ⟨v,hv⟩ := not_forall.mp heavy
        obtain ⟨hp,hv⟩ := Classical.not_imp.mp hv
        obtain ⟨hs,light⟩ := Classical.not_imp.mp hv
        let dec' : DecidableRel (F.deleteIncidenceSet v).Adj := Classical.decRel _
        apply restore_star v bound hs light
        exact ih _ ((fewer_edges v hp).trans_eq hm) (F.deleteIncidenceSet v) rfl
          (fun w => (degree_le_of_le (F.deleteIncidenceSet_le v)).trans (bound w))
    · apply h₁ V F D hD bound
      exact fun v hv => le_of_not_gt (fun h => low ⟨v,hv,h⟩)

theorem main : H1 → H2 → OMA.R_opg_behzads_conjecture_R2_H2_R2.H2 := by
  intro h₁ h₂ V _ G _ hD
  exact induction_on_edges h₁ h₂ hD _ G rfl G.degree_le_maxDegree

end OMA.R_opg_behzads_conjecture_R2_H2_R2_H2_R1
