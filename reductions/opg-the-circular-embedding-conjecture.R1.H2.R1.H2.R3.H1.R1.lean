import OMAReductions.R_opg_the_circular_embedding_conjecture_R1_H2_R1_H2_R3

/-!
# Circular embeddings from strict Hall inequalities on stars

Give each edge an unordered pair of labels. At a vertex of degree d,
require at most d labels in total and more than r labels on every
nonempty proper set of r incident edges.

Removing any one edge leaves all d labels present. Double counting then
gives exactly two occurrences of each active label. Thus the edges of
each label form a disjoint union of simple cycles. We use one face per
nontrivial component. A disconnected link would split a star into two
parts with disjoint palettes, violating the inequalities.

For d-regular graphs with a proper d-edge-coloring, consecutive colors
in a cyclic ordering give the required labels. Theorem colored handles
this case for every d at least two, without any connectivity assumption.
H1 asks for the labels in the remaining cases. Theorem twice proves H2.

Source: https://www.openproblemgarden.org/op/the_circular_embedding_conjecture
-/

-- Credit: @winsid96

namespace OMA.R_opg_the_circular_embedding_conjecture_R1_H2_R1_H2_R3_H1_R1

open SimpleGraph OMA.S_opg_the_circular_embedding_conjecture

/-- Except for d-regular graphs with a proper d-edge-coloring,
give each edge two labels. A star of size d uses at most d labels.
Each nonempty proper substar of size r must see at least r+1 labels. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 5 ≤ n → TwoConnected G →
    (∀ v, 3 ≤ (G.neighborSet v).ncard) →
    (¬ ∃ (d : ℕ) (f : Sym2 (Fin n) → Fin d),
      (∀ v, (G.neighborSet v).ncard = d) ∧ (∀ v, Set.InjOn f (G.incidenceSet v))) →
    ∃ (m : ℕ) (C : Sym2 (Fin n) → Finset (Fin m)),
      (∀ e ∈ G.edgeSet, (C e).card = 2) ∧
      ∀ v, ∃ E : Finset (Sym2 (Fin n)), (E : Set _) = G.incidenceSet v ∧
        (E.biUnion C).card ≤ E.card ∧
        ∀ S ⊂ E, S.Nonempty → S.card < (S.biUnion C).card

/-- Finite counting on a single star. The label sets have size two, and
the inequalities force every label in use to occur exactly twice. -/
def H2 : Prop :=
  ∀ {α : Type} {m : ℕ} (E : Finset α) (C : α → Finset (Fin m)),
    2 ≤ E.card → (∀ e ∈ E, (C e).card = 2) →
    (E.biUnion C).card ≤ E.card →
    (∀ S ⊂ E, S.Nonempty → S.card < (S.biUnion C).card) →
    ∀ c ∈ E.biUnion C, (E.filter fun e => c ∈ C e).card = 2

/-- The extremal inequalities need only be checked on the sets E minus one
edge for this part. Each such set already sees the entire palette. -/
theorem twice : H2 := by
  classical
  intro α m E C hd hp hu hs
  have he (e) (he : e ∈ E) : (E.erase e).biUnion C = E.biUnion C := by
    have hcard := Finset.card_erase_of_mem he
    have hne : (E.erase e).Nonempty := Finset.card_pos.mp (by omega)
    have hlt := hs _ (Finset.erase_ssubset he) hne
    exact Finset.eq_of_subset_of_card_le (Finset.biUnion_subset_biUnion_of_subset_left C
      (Finset.erase_subset _ _)) (by omega)
  have htot : (E.biUnion C).card = E.card := by
    obtain ⟨e, hem⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
    have hcard := Finset.card_erase_of_mem hem
    have hlt := hs _ (Finset.erase_ssubset hem) (Finset.card_pos.mp (by omega))
    rw [he e hem] at hlt
    omega
  have hl (c) (hc : c ∈ E.biUnion C) : 2 ≤ (E.filter fun e => c ∈ C e).card := by
    obtain ⟨e,hem,hec⟩ := Finset.mem_biUnion.mp hc
    rw [← he e hem] at hc
    obtain ⟨f,hfm,hfc⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨hne,hfe⟩ := Finset.mem_erase.mp hfm
    have sub : ({f,e} : Finset α) ⊆ E.filter (fun g => c ∈ C g) := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hfe,hfc⟩
      · exact Finset.mem_filter.mpr ⟨hem,hec⟩
    simpa [hne] using Finset.card_le_card sub
  have hsum : (∑ c ∈ E.biUnion C, (E.filter fun e => c ∈ C e).card) =
      ∑ _ ∈ E.biUnion C, 2 := by
    have hcnt (c : Fin m) : (E.filter fun e => c ∈ C e).card =
        ∑ e ∈ E, (if c ∈ C e then 1 else 0 : ℕ) := by simp
    simp_rw [hcnt]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ ∈ E, 2 := by
        refine Finset.sum_congr rfl fun e hem => ?_
        rw [Finset.sum_boole]
        have hf : ((E.biUnion C).filter fun c => c ∈ C e) = C e := by
          ext c
          simp only [Finset.mem_filter]
          exact ⟨And.right, fun h => ⟨Finset.mem_biUnion.mpr ⟨e,hem,h⟩,h⟩⟩
        simp [hf, hp e hem]
      _ = _ := by simp [htot]
  intro c hc
  apply le_antisymm _ (hl c hc)
  by_contra! hn
  exact hsum.not_gt (Finset.sum_lt_sum hl ⟨c,hc,hn⟩)

/-- A component with an edge is one cycle. Its incidence test in the
ambient graph only depends on the component of either endpoint. -/
lemma component_face {V : Type} [Fintype V] {G F : SimpleGraph V}
    (hf : F ≤ G) (h : F.IsCycles) (D : F.ConnectedComponent)
    (hd : ∃ v ∈ D.supp, (F.neighborSet v).Nonempty) :
    ∃ p : (Σ u : V, G.Walk u u), p.2.IsCycle ∧
      ∀ (e : Sym2 V) (v : V), v ∈ e →
        (e ∈ p.2.edges ↔ e ∈ F.edgeSet ∧ F.connectedComponentMk v = D) := by
  classical
  obtain ⟨u,hu,hn⟩ := hd
  obtain ⟨p,hp,hv⟩ := h.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hu hn
  refine ⟨⟨u,p.mapLe hf⟩, hp.mapLe hf, ?_⟩
  intro e v he
  obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp he
  change s(v,w) ∈ (p.mapLe hf).edges ↔ s(v,w) ∈ F.edgeSet ∧ F.connectedComponentMk v = D
  rw [Walk.edges_mapLe_eq_edges, ← Walk.mem_edges_toSubgraph, Subgraph.mem_edgeSet,
    mem_edgeSet]
  constructor
  · intro hadj
    exact ⟨hadj.adj_sub, (D.mem_supp_iff v).mp (hv ▸ hadj.fst_mem)⟩
  · rintro ⟨hadj,heq⟩
    have hmem : v ∈ p.toSubgraph.verts := by rw [hv, D.mem_supp_iff]; exact heq
    exact (hp.adj_toSubgraph_iff_of_isCycles h hmem w).mpr hadj

/-- Split each label graph into faces. The bijection at an edge uses only
the component through the specified endpoint. -/
lemma split_labels {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (F : Fin m → SimpleGraph V) (hf : ∀ c, F c ≤ G) (h : ∀ c, (F c).IsCycles) :
    ∃ (k : ℕ) (P : Fin k → Σ u : V, G.Walk u u) (b : Fin k → Fin m),
      (∀ i, (P i).2.IsCycle) ∧
      (∀ e, {i : Fin k | e ∈ (P i).2.edges}.ncard =
        {c : Fin m | e ∈ (F c).edgeSet}.ncard) ∧
      (∀ (v : V) (e f : Sym2 V), v ∈ e → v ∈ f → ∀ c,
        e ∈ (F c).edgeSet → f ∈ (F c).edgeSet →
        ∃ i, b i = c ∧ e ∈ (P i).2.edges ∧ f ∈ (P i).2.edges) := by
  classical
  let I := Σ c : Fin m, {D : (F c).ConnectedComponent //
    ∃ v ∈ D.supp, ((F c).neighborSet v).Nonempty}
  let : Fintype I := Fintype.ofFinite I
  let φ := (Fintype.equivFin I).symm
  choose P hP spec using fun i : I => component_face (hf i.1) (h i.1) i.2.val i.2.property
  have idx {c : Fin m} {e : Sym2 V} {v : V} (hv : v ∈ e) (he : e ∈ (F c).edgeSet) :
      ∃ i : I, i.1 = c ∧ e ∈ (P i).2.edges := by
    obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp hv
    let i : I := ⟨c, (F c).connectedComponentMk v, v, rfl, w, he⟩
    exact ⟨i,rfl,(spec i _ v (Sym2.mem_mk_left _ _)).mpr ⟨he,rfl⟩⟩
  refine ⟨Fintype.card I, fun i => P (φ i), fun i => (φ i).1, fun i => hP (φ i), ?_, ?_⟩
  · intro e
    induction e using Sym2.ind with
    | _ v w =>
      have hv : v ∈ s(v,w) := Sym2.mem_mk_left _ _
      refine Set.ncard_congr (fun i _ => (φ i).1) (fun i hi => ((spec (φ i) _ v hv).mp hi).1)
        ?_ ?_
      · intro i j hi hj eq
        have h1 := ((spec (φ i) _ v hv).mp hi).2
        have h2 := ((spec (φ j) _ v hv).mp hj).2
        apply φ.injective
        generalize φ i = a at eq h1 ⊢
        generalize φ j = b at eq h2 ⊢
        rcases a with ⟨c,d⟩
        rcases b with ⟨c',d'⟩
        change c = c' at eq
        subst c'
        have hdd : d = d' := Subtype.ext (h1.symm.trans h2)
        rw [hdd]
      · intro c hc
        obtain ⟨i,hi,he⟩ := idx hv (show s(v,w) ∈ (F c).edgeSet from hc)
        refine ⟨φ.symm i, ?_, ?_⟩
        · change s(v,w) ∈ (P (φ (φ.symm i))).2.edges
          rw [φ.apply_symm_apply]
          exact he
        · simpa using hi
  · intro v e f he hf' c hce hcf
    obtain ⟨i,hi,hei⟩ := idx he hce
    have hm := ((spec i _ v he).mp hei).2
    have hfi := (spec i _ v hf').mpr ⟨by rwa [hi], hm⟩
    exact ⟨φ.symm i, by simpa using hi, by
      change e ∈ (P (φ (φ.symm i))).2.edges
      rw [φ.apply_symm_apply]
      exact hei, by
      change f ∈ (P (φ (φ.symm i))).2.edges
      rw [φ.apply_symm_apply]
      exact hfi⟩

/-- A reachable part and its complement cannot have disjoint palettes:
the two strict inequalities would exceed the palette of the whole star. -/
lemma linked {α : Type} {m : ℕ} (E : Finset α) (C : α → Finset (Fin m))
    (hu : (E.biUnion C).card ≤ E.card)
    (hs : ∀ S ⊂ E, S.Nonempty → S.card < (S.biUnion C).card)
    (R : α → α → Prop)
    (hr : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → ∀ c ∈ C i, c ∈ C j → R i j) :
    ∀ i ∈ E, ∀ j ∈ E, Relation.ReflTransGen R i j := by
  classical
  intro i hi j hj
  by_contra h
  let A := E.filter (Relation.ReflTransGen R i)
  have ha : i ∈ A := Finset.mem_filter.mpr ⟨hi,.refl⟩
  have hb : j ∈ E \ A := Finset.mem_sdiff.mpr ⟨hj, fun ht => h (Finset.mem_filter.mp ht).2⟩
  have haE : A ⊆ E := Finset.filter_subset _ _
  have hbE : E \ A ⊆ E := Finset.sdiff_subset
  have s := hs A ((Finset.ssubset_iff_of_subset haE).mpr
    ⟨j,hj,(Finset.mem_sdiff.mp hb).2⟩) ⟨i,ha⟩
  have t := hs (E \ A) ((Finset.ssubset_iff_of_subset hbE).mpr
    ⟨i,hi,fun hm => (Finset.mem_sdiff.mp hm).2 ha⟩) ⟨j,hb⟩
  have hd : Disjoint (A.biUnion C) ((E \ A).biUnion C) := by
    refine Finset.disjoint_left.mpr ?_
    intro c hc hc'
    obtain ⟨x,hx,hcx⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨y,hy,hcy⟩ := Finset.mem_biUnion.mp hc'
    obtain ⟨hyE,hyA⟩ := Finset.mem_sdiff.mp hy
    have ne : x ≠ y := fun he => hyA (he ▸ hx)
    exact hyA (Finset.mem_filter.mpr ⟨hyE,
      (Finset.mem_filter.mp hx).2.tail (hr x (haE hx) y hyE ne c hcx hcy)⟩)
  have hcard := Finset.card_union_of_disjoint hd
  rw [← Finset.union_biUnion, Finset.union_sdiff_of_subset haE] at hcard
  have := Finset.card_sdiff_add_card_eq_card haE
  omega

lemma star_card {V : Type} (G : SimpleGraph V) (v : V)
    (E : Finset (Sym2 V)) (h : (E : Set _) = G.incidenceSet v) :
    E.card = (G.neighborSet v).ncard := by
  rw [← Set.ncard_coe_finset E, h]
  classical
  exact Set.ncard_congr' (G.incidenceSetEquivNeighborSet v)

/-- Realize any such labeling, without needing a connectivity assumption. -/
theorem realize {V : Type} [Fintype V] (h₂ : H2)
    (G : SimpleGraph V) (hd : ∀ v, 2 ≤ (G.neighborSet v).ncard)
    {m : ℕ} (C : Sym2 V → Finset (Fin m))
    (hp : ∀ e ∈ G.edgeSet, (C e).card = 2)
    (hall : ∀ v, ∃ E : Finset (Sym2 V), (E : Set _) = G.incidenceSet v ∧
      (E.biUnion C).card ≤ E.card ∧
      ∀ S ⊂ E, S.Nonempty → S.card < (S.biUnion C).card) :
    HasCircularEmbedding G := by
  classical
  let F (c : Fin m) := fromEdgeSet {e | e ∈ G.edgeSet ∧ c ∈ C e}
  have mem (c : Fin m) (e : Sym2 V) :
      e ∈ (F c).edgeSet ↔ e ∈ G.edgeSet ∧ c ∈ C e := by
    unfold F
    rw [edgeSet_fromEdgeSet]
    exact ⟨And.left,fun h => ⟨h,G.not_isDiag_of_mem_edgeSet h.1⟩⟩
  have hf (c) : F c ≤ G := by
    rw [← edgeSet_subset_edgeSet]
    exact fun e he => ((mem c e).mp he).1
  have hcy (c) : (F c).IsCycles := by
    intro v hn
    obtain ⟨E,hE,hu,hs⟩ := hall v
    have hem (e) : e ∈ E ↔ e ∈ G.edgeSet ∧ v ∈ e := by
      change e ∈ (E : Set _) ↔ _
      rw [hE]
      rfl
    have hD : 2 ≤ E.card := by rw [star_card G v E hE]; exact hd v
    have hpc : c ∈ E.biUnion C := by
      obtain ⟨w,hw⟩ := hn
      have hh := (mem c s(v,w)).mp hw
      exact Finset.mem_biUnion.mpr
        ⟨s(v,w), (hem _).mpr ⟨hh.1, Sym2.mem_mk_left _ _⟩, hh.2⟩
    have hcount := h₂ E C hD (fun e he => hp e ((hem e).mp he).1) hu hs c hpc
    have eq : (↑(E.filter fun e => c ∈ C e) : Set (Sym2 V)) = (F c).incidenceSet v := by
      ext e
      simp only [Finset.mem_coe, Finset.mem_filter, hem, incidenceSet, Set.mem_ofPred_eq, mem]
      tauto
    exact (star_card _ _ _ eq).symm.trans hcount
  obtain ⟨k,P,_,hP,hcount,hjoin⟩ := split_labels F hf hcy
  refine ⟨k,P,hP,?_,?_⟩
  · intro e he
    have heq : {c | e ∈ (F c).edgeSet} = (C e : Set (Fin m)) := by
      ext c
      simp [mem,he]
    rw [hcount e, heq, Set.ncard_coe_finset, hp e he]
  · intro v e he f hf' hve hvf
    obtain ⟨E,hE,hu,hs⟩ := hall v
    have hem (g) : g ∈ E ↔ g ∈ G.edgeSet ∧ v ∈ g := by
      change g ∈ (E : Set _) ↔ _
      rw [hE]
      rfl
    refine linked E C hu hs (CornerAdj P v) ?_ e ((hem e).mpr ⟨he,hve⟩) f
      ((hem f).mpr ⟨hf',hvf⟩)
    intro x hx y hy hne c hcx hcy'
    obtain ⟨hxG,hvx⟩ := (hem x).mp hx
    obtain ⟨hyG,hvy⟩ := (hem y).mp hy
    obtain ⟨i,_,hix,hiy⟩ := hjoin v x y hvx hvy c ((mem c x).mpr ⟨hxG,hcx⟩)
      ((mem c y).mpr ⟨hyG,hcy'⟩)
    exact ⟨i,hne,hvx,hvy,hix,hiy⟩

/-- In a regular graph with a proper d-edge-coloring, replace color i by
the pair consisting of i and its successor in a fixed cyclic order. -/
theorem colored {V : Type} [Fintype V] (G : SimpleGraph V) {d : ℕ} (hd : 2 ≤ d)
    (hr : ∀ v, (G.neighborSet v).ncard = d)
    (f : Sym2 V → Fin d) (hf : ∀ v, Set.InjOn f (G.incidenceSet v)) :
    HasCircularEmbedding G := by
  classical
  let C : Sym2 V → Finset (Fin d) := fun e => {f e, finRotate d (f e)}
  have hmove (i : Fin d) : finRotate d i ≠ i := by
    rw [← Equiv.Perm.mem_support, support_finRotate_of_le hd]
    exact Finset.mem_univ _
  refine realize twice G (fun v => (hr v).symm ▸ hd) C ?_ ?_
  · intro e _
    exact Finset.card_pair (hmove (f e)).symm
  intro v
  let E := (G.incidenceSet v).toFinset
  have hE : (E : Set _) = G.incidenceSet v := Set.coe_toFinset _
  have hD := (star_card G v E hE).trans (hr v)
  refine ⟨E,hE,?_,?_⟩
  · rw [hD]
    simpa using Finset.card_le_univ (E.biUnion C)
  intro S hs hn
  have inj : Set.InjOn f (S : Set _) := (hf v).mono (by rw [← hE]; exact hs.1)
  have hsc : (S.image f).card = S.card := Finset.card_image_of_injOn inj
  have sub : S.image f ⊆ S.biUnion C := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_insert_self _ _⟩
  by_contra! hle
  have eq := Finset.eq_of_subset_of_card_le sub (hle.trans hsc.ge)
  have step (i : Fin d) (hi : i ∈ S.image f) : finRotate d i ∈ S.image f := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    rw [eq]
    exact Finset.mem_biUnion.mpr ⟨e,he,by simp [C]⟩
  obtain ⟨x,hx⟩ := hn
  have hall : (Finset.univ : Finset (Fin d)) ⊆ S.image f := by
    intro i hi
    clear hi
    obtain ⟨n,rfl⟩ := ((isCycle_finRotate_of_le hd).sameCycle (hmove (f x))
      (hmove i)).exists_nat_pow_eq
    induction n with
    | zero => simpa using Finset.mem_image_of_mem f hx
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact step _ ih
  have hbound := Finset.card_le_card hall
  rw [Finset.card_univ,Fintype.card_fin,hsc] at hbound
  exact (Finset.card_lt_card hs).not_ge (hD.le.trans hbound)

theorem main : H1 → H2 → OMA.R_opg_the_circular_embedding_conjecture_R1_H2_R1_H2_R3.H1 := by
  intro h₁ h₂ n G hn hc hd
  by_cases h : ∃ (d : ℕ) (f : Sym2 (Fin n) → Fin d),
      (∀ v, (G.neighborSet v).ncard = d) ∧ (∀ v, Set.InjOn f (G.incidenceSet v))
  · obtain ⟨d,f,hr,hf⟩ := h
    let v : Fin n := ⟨0,by omega⟩
    have hdeg := (hd v).trans_eq (hr v)
    exact colored G (by omega : 2 ≤ d) hr f hf
  · obtain ⟨_,C,hp,hs⟩ := h₁ n G hn hc hd h
    exact realize h₂ G (fun v => le_trans (by decide : 2 ≤ 3) (hd v)) C hp hs

end OMA.R_opg_the_circular_embedding_conjecture_R1_H2_R1_H2_R3_H1_R1
