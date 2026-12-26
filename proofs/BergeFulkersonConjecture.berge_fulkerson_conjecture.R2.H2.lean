import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2

-- Proof of BergeFulkersonConjecture.berge_fulkerson_conjecture.R2.H2 (small-cut surgery).

open SimpleGraph Finset BergeFulkersonConjecture
open scoped Classical

namespace OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H2

private abbrev cutEdges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (V × V) :=
  (S.product Finset.univ).filter (fun e : V × V => e.2 ∉ S ∧ G.Adj e.1 e.2)

private def IsShoreLabel {V : Type} (G : SimpleGraph V) (T : Finset V)
    (L : V → V → Finset (Fin 6)) : Prop :=
  (∀ v w, L v w = L w v) ∧
  (∀ v w, v ∈ T → ¬ G.Adj v w → L v w = ∅) ∧
  (∀ v w, v ∈ T → G.Adj v w → (L v w).card = 2) ∧
  (∀ v, v ∈ T → ∀ i : Fin 6, ∃! w, i ∈ L v w)

private def IsFullLabel {V : Type} (G : SimpleGraph V)
    (L : V → V → Finset (Fin 6)) : Prop :=
  (∀ v w, L v w = L w v) ∧
  (∀ v w, ¬ G.Adj v w → L v w = ∅) ∧
  (∀ v w, G.Adj v w → (L v w).card = 2) ∧
  (∀ v i, ∃! w, i ∈ L v w)

private lemma cover_to_labels {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (M : Fin 6 → H.Subgraph) (hM : IsPerfectMatchingCover H 6 2 M) :
    ∃ L : W → W → Finset (Fin 6), IsFullLabel H L := by
  let L (v w : W) : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => (M i).Adj v w)
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro v w
    ext i
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(M i).symm.symm v w, (M i).symm.symm w v⟩
  · intro v w h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    exact h ((M i).adj_sub (by simpa [L] using hi))
  · intro v w h
    have h' := hM.2 s(v, w) (H.mem_edgeSet.mpr h)
    simpa [L] using h'
  · intro v i
    simpa [L] using (Subgraph.isPerfectMatching_iff.mp (hM.1 i) v)

private lemma even_card_of_involution {A : Type} [Fintype A]
    (f : A → A) (hi : Function.Involutive f) (hn : ∀ a, f a ≠ a) :
    Even (Fintype.card A) := by
  let H : SimpleGraph A := {
    Adj := fun a b => f a = b
    symm := ⟨fun a b h => by rw [← h]; exact hi a⟩
    loopless := ⟨hn⟩
  }
  have hpm : (⊤ : H.Subgraph).IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro a
    refine ⟨f a, ?_, ?_⟩
    · simp [H]
    · intro b hb
      simpa [H, eq_comm] using hb
  exact hpm.even_card

private lemma mem_cutEdges {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {e : V × V} :
    e ∈ cutEdges G S ↔ e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2 := by
  simp [cutEdges, and_assoc]

private lemma cutEdges_compl_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (cutEdges G Sᶜ).card = (cutEdges G S).card := by
  refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
  · intro e he
    rw [mem_cutEdges] at he ⊢
    exact ⟨by simpa using he.2.1, by simpa using he.1, he.2.2.symm⟩
  · intro e₁ _ e₂ _ h
    cases e₁; cases e₂
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro e he
    rw [mem_cutEdges] at he
    refine ⟨(e.2, e.1), ?_, by simp⟩
    rw [mem_cutEdges]
    exact ⟨by simpa using he.2.1, by simpa using he.1, he.2.2.symm⟩

private lemma card_compl_bounds {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset V} (h1 : 1 < S.card) (h2 : S.card + 1 < Fintype.card V) :
    1 < Sᶜ.card ∧ Sᶜ.card + 1 < Fintype.card V := by
  have hsum : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
  omega

private lemma reachable_deleteEdges_of_bridgeless {V : Type} {G : SimpleGraph V}
    (hbr : G.IsBridgeless) {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).Reachable u v := by
  have hnb : ¬ G.IsBridge s(u, v) := hbr s(u, v) (G.mem_edgeSet.mpr huv)
  rw [SimpleGraph.isBridge_iff] at hnb
  push Not at hnb
  exact hnb

private lemma bridgeless_of_reachable_deleteEdges {V : Type} {G : SimpleGraph V}
    (h : ∀ u v : V, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v) :
    G.IsBridgeless := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [SimpleGraph.isBridge_iff]
    intro hnr
    exact hnr (h u v (G.mem_edgeSet.mp he))

private lemma exists_first_exit {V : Type} [DecidableEq V]
    {H : SimpleGraph V} {T : Finset V} {a b : V}
    (p : H.Walk a b) (ha : a ∈ T) (hb : b ∉ T) :
    ∃ x : V, ∃ hx : x ∈ T, ∃ y : V, y ∉ T ∧ H.Adj x y ∧
      (H.induce (T : Set V)).Reachable ⟨a, ha⟩ ⟨x, hx⟩ := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w huv q ih =>
    by_cases hv : v ∈ T
    · obtain ⟨x, hx, y, hy, hxy, hreach⟩ := ih hv hb
      exact ⟨x, hx, y, hy, hxy,
        Reachable.trans (Adj.reachable (show (H.induce (T : Set V)).Adj ⟨u, ha⟩ ⟨v, hv⟩ from huv))
          hreach⟩
    · exact ⟨u, ha, v, hv, huv, Reachable.refl _⟩

private lemma cutEdges_ne_one {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbr : G.IsBridgeless) (T : Finset V) :
    (cutEdges G T).card ≠ 1 := by
  intro hcard
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  have hmem : e ∈ cutEdges G T := by rw [he]; simp
  rcases e with ⟨u, w⟩
  rw [mem_cutEdges] at hmem
  rcases hmem with ⟨hu, hw, huw⟩
  obtain ⟨p⟩ := reachable_deleteEdges_of_bridgeless hbr huw
  obtain ⟨x, hx, y, hy, hxy, _⟩ := exists_first_exit p hu hw
  rw [SimpleGraph.deleteEdges_adj] at hxy
  have hxyG : G.Adj x y := hxy.1
  have hne : s(x, y) ≠ s(u, w) := by simpa using hxy.2
  have hxy_cut : (x, y) ∈ cutEdges G T := mem_cutEdges.mpr ⟨hx, hy, hxyG⟩
  rw [he, Finset.mem_singleton] at hxy_cut
  cases hxy_cut
  exact hne rfl

private lemma cutEdges_card_eq_sum_out {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    (cutEdges G T).card = ∑ v ∈ T, ((G.neighborFinset v).filter (· ∉ T)).card := by
  have hbij : cutEdges G T = T.biUnion (fun v => ((G.neighborFinset v).filter (· ∉ T)).map
      ⟨fun w => (v, w), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨u, w⟩
    rw [mem_cutEdges]
    simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hu, hw, hadj⟩
      exact ⟨u, hu, w, ⟨hadj, hw⟩, rfl⟩
    · rintro ⟨a, ha, b, ⟨hadj, hb⟩, h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨ha, hb, hadj⟩
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_map]
  · intro u _ v _ huv
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map] at hp1 hp2
    rcases hp1 with ⟨w₁, _, rfl⟩
    rcases hp2 with ⟨w₂, _, h⟩
    exact huv (Prod.mk.inj h).1.symm

private lemma deg_split {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcub : IsCubic G) (T : Finset V) (v : V) :
    ((G.neighborFinset v).filter (· ∈ T)).card +
      ((G.neighborFinset v).filter (· ∉ T)).card = 3 := by
  have hdisj : Disjoint ((G.neighborFinset v).filter (· ∈ T))
      ((G.neighborFinset v).filter (· ∉ T)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (G.neighborFinset v).filter (· ∈ T) ∪ (G.neighborFinset v).filter (· ∉ T) =
      G.neighborFinset v := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  rw [hunion, SimpleGraph.card_neighborFinset_eq_degree, hcub v]

private lemma sum_in_even {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    Even (∑ v ∈ T, ((G.neighborFinset v).filter (· ∈ T)).card) := by
  let H : SimpleGraph {v : V // v ∈ T} := G.induce (T : Set V)
  have hsum : (∑ v ∈ T, ((G.neighborFinset v).filter (· ∈ T)).card) =
      ∑ x : {v : V // v ∈ T}, H.degree x := by
    rw [← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hw.1
    · intro w₁ _ w₂ _ h
      exact congrArg Subtype.val h
    · intro y hy
      simp only [SimpleGraph.mem_neighborFinset] at hy
      exact ⟨y.1, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G x.1 y.1).mpr hy, y.2⟩, rfl⟩
  rw [hsum, H.sum_degrees_eq_twice_card_edges]
  exact ⟨H.edgeFinset.card, by ring⟩

private lemma handshaking_cut {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcub : IsCubic G) (T : Finset V) :
    (∑ v ∈ T, ((G.neighborFinset v).filter (· ∈ T)).card) + (cutEdges G T).card = 3 * T.card := by
  rw [cutEdges_card_eq_sum_out, ← Finset.sum_add_distrib]
  calc
    ∑ v ∈ T, (((G.neighborFinset v).filter (· ∈ T)).card +
        ((G.neighborFinset v).filter (· ∉ T)).card)
      = ∑ _v ∈ T, 3 := Finset.sum_congr rfl fun v _ => deg_split hcub T v
    _ = 3 * T.card := by simp [mul_comm]

private lemma card_parity_cut {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcub : IsCubic G) (T : Finset V) :
    T.card % 2 = (cutEdges G T).card % 2 := by
  have h1 := handshaking_cut hcub T
  obtain ⟨m, hm⟩ := sum_in_even G T
  omega

private lemma cutEdges_erase_card {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcub : IsCubic G)
    {T : Finset V} {u : V} (hu : u ∈ T) :
    (cutEdges G (T.erase u)).card + 2 * ((G.neighborFinset u).filter (· ∉ T)).card =
      (cutEdges G T).card + 3 := by
  have hT := cutEdges_card_eq_sum_out G T
  have hTe := cutEdges_card_eq_sum_out G (T.erase u)
  rw [← Finset.add_sum_erase _ _ hu] at hT
  have hsplit : ∀ v ∈ T.erase u,
      ((G.neighborFinset v).filter (· ∉ T.erase u)).card =
        ((G.neighborFinset v).filter (· ∉ T)).card + (if G.Adj v u then 1 else 0) := by
    intro v hv
    by_cases hadj : G.Adj v u
    · rw [if_pos hadj]
      have hset : (G.neighborFinset v).filter (· ∉ T.erase u) =
          insert u ((G.neighborFinset v).filter (· ∉ T)) := by
        ext w
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
          Finset.mem_insert, not_and, not_not]
        by_cases hwu : w = u
        · subst hwu; simp [hadj, hu]
        · simp [hwu]
      rw [hset, Finset.card_insert_of_notMem]
      simp [hu]
    · rw [if_neg hadj]
      simp only [add_zero]
      congr 1
      ext w
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      by_cases hwu : w = u
      · subst hwu; simp [hadj]
      · simp [hwu]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib] at hTe
  have hsum_adj : (∑ v ∈ T.erase u, (if G.Adj v u then 1 else 0)) =
      ((G.neighborFinset u).filter (· ∈ T)).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨_, hvT⟩, hvu⟩; exact ⟨hvu.symm, hvT⟩
    · rintro ⟨huv, hvT⟩; exact ⟨⟨huv.ne.symm, hvT⟩, huv.symm⟩
  have hdu := deg_split hcub T u
  omega

-- Case 0: cut size 0
private lemma shore_of_cut_zero {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : IsCubic G) (hbr : G.IsBridgeless)
    (ih : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → IsCubic H → H.IsBridgeless →
      ∃ M : Fin 6 → H.Subgraph, IsPerfectMatchingCover H 6 2 M)
    {T : Finset V} (hT_lt : T.card < Fintype.card V) (hcut : (cutEdges G T).card = 0) :
    ∃ L : V → V → Finset (Fin 6), IsShoreLabel G T L := by
  have hno_cross : ∀ u ∈ T, ∀ w, G.Adj u w → w ∈ T := by
    intro u hu w huw
    by_contra hw
    have hmem : (u, w) ∈ cutEdges G T := mem_cutEdges.mpr ⟨hu, hw, huw⟩
    rw [Finset.card_eq_zero.mp hcut] at hmem
    simp at hmem
  let W := {v : V // v ∈ T}
  let H : SimpleGraph W := G.induce (T : Set V)
  have hcardW : Fintype.card W < Fintype.card V := by
    simpa [W, Fintype.card_coe] using hT_lt
  have hcubH : IsCubic H := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : (H.neighborFinset x).card = (G.neighborFinset x.1).card := by
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy
        simpa [H, SimpleGraph.mem_neighborFinset] using hy
      · intro y₁ _ y₂ _ h
        exact Subtype.ext h
      · intro w hw
        have hadj : G.Adj x.1 w := (SimpleGraph.mem_neighborFinset G x.1 w).mp hw
        exact ⟨⟨w, hno_cross x.1 x.2 w hadj⟩,
          by simpa [H, SimpleGraph.mem_neighborFinset] using hadj, rfl⟩
    rw [hbij, SimpleGraph.card_neighborFinset_eq_degree, hcub x.1]
  have hbrH : H.IsBridgeless := by
    apply bridgeless_of_reachable_deleteEdges
    intro x y hxy
    have hxyG : G.Adj x.1 y.1 := hxy
    obtain ⟨p⟩ := reachable_deleteEdges_of_bridgeless hbr hxyG
    have hlift : ∀ {a b : V} (ha : a ∈ T) (hb : b ∈ T),
        (G.deleteEdges {s(x.1, y.1)}).Walk a b →
        (H.deleteEdges {s(x, y)}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b ha hb q
      induction q with
      | nil => exact Reachable.refl _
      | @cons u v w huv q' ihq =>
        have hv : v ∈ T := hno_cross u ha v huv.1
        have hstep : (H.deleteEdges {s(x, y)}).Adj ⟨u, ha⟩ ⟨v, hv⟩ := by
          rw [SimpleGraph.deleteEdges_adj] at huv ⊢
          refine ⟨huv.1, ?_⟩
          intro heq
          apply huv.2
          simp only [Set.mem_singleton_iff] at heq ⊢
          simpa using congrArg (Sym2.map Subtype.val) heq
        exact Reachable.trans (Adj.reachable hstep) (ihq hv hb)
    exact hlift x.2 y.2 p
  obtain ⟨M, hM⟩ := ih H hcardW hcubH hbrH
  obtain ⟨LH, hLHsym, hLHnon, hLHcard, hLHuniq⟩ := cover_to_labels H M hM
  let L (v w : V) : Finset (Fin 6) :=
    if hv : v ∈ T then if hw : w ∈ T then LH ⟨v, hv⟩ ⟨w, hw⟩ else ∅ else ∅
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro v w
    by_cases hv : v ∈ T <;> by_cases hw : w ∈ T <;> simp [L, hv, hw, hLHsym]
  · intro v w hv hna
    by_cases hw : w ∈ T
    · simp only [L, dif_pos hv, dif_pos hw]
      exact hLHnon ⟨v, hv⟩ ⟨w, hw⟩ hna
    · simp [L, hv, hw]
  · intro v w hv hadj
    have hw : w ∈ T := hno_cross v hv w hadj
    simp only [L, dif_pos hv, dif_pos hw]
    exact hLHcard ⟨v, hv⟩ ⟨w, hw⟩ hadj
  · intro v hv i
    obtain ⟨y, hy, hyu⟩ := hLHuniq ⟨v, hv⟩ i
    refine ⟨y.1, ?_, ?_⟩
    · simpa [L, hv, y.2] using hy
    · intro w hw
      by_cases hwT : w ∈ T
      · simp only [L, dif_pos hv, dif_pos hwT] at hw
        exact congrArg Subtype.val (hyu ⟨w, hwT⟩ hw)
      · simp [L, hv, hwT] at hw

-- Case 3: minimum nontrivial cut has size 3
private lemma shore_of_min_cut_three {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : IsCubic G) (hbr : G.IsBridgeless)
    (ih : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → IsCubic H → H.IsBridgeless →
      ∃ M : Fin 6 → H.Subgraph, IsPerfectMatchingCover H 6 2 M)
    (hmin : ∀ U : Finset V, 1 < U.card → U.card + 1 < Fintype.card V → 3 ≤ (cutEdges G U).card)
    {T : Finset V} (hT1 : 1 < T.card) (hT2 : T.card + 1 < Fintype.card V)
    (hcut : (cutEdges G T).card = 3) :
    ∃ L : V → V → Finset (Fin 6), IsShoreLabel G T L := by
  have hout_le_one : ∀ u ∈ T, ((G.neighborFinset u).filter (· ∉ T)).card ≤ 1 := by
    intro u hu
    by_contra! hge
    have hT_ge3 : 3 ≤ T.card := by
      have hpar := card_parity_cut hcub T
      omega
    have hTe1 : 1 < (T.erase u).card := by rw [Finset.card_erase_of_mem hu]; omega
    have hTe2 : (T.erase u).card + 1 < Fintype.card V := by rw [Finset.card_erase_of_mem hu]; omega
    have hmin_e := hmin (T.erase u) hTe1 hTe2
    have herase := cutEdges_erase_card hcub hu
    omega
  have huniq_out : ∀ u ∈ T, ∀ w₁ w₂ : V, w₁ ∉ T → w₂ ∉ T → G.Adj u w₁ → G.Adj u w₂ → w₁ = w₂ := by
    intro u hu w₁ w₂ hw₁ hw₂ ha₁ ha₂
    have hle := hout_le_one u hu
    have hm1 : w₁ ∈ (G.neighborFinset u).filter (· ∉ T) :=
      Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u w₁).mpr ha₁, hw₁⟩
    have hm2 : w₂ ∈ (G.neighborFinset u).filter (· ∉ T) :=
      Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u w₂).mpr ha₂, hw₂⟩
    exact Finset.card_le_one.mp hle w₁ hm1 w₂ hm2
  let W := Option {v : V // v ∈ T}
  let hasOut (x : {v : V // v ∈ T}) : Prop := ∃ w, w ∉ T ∧ G.Adj x.1 w
  let H : SimpleGraph W := {
    Adj := fun a b => match a, b with
      | some x, some y => G.Adj x.1 y.1
      | some x, none => hasOut x
      | none, some y => hasOut y
      | none, none => False
    symm := ⟨fun a b h => by
      cases a <;> cases b <;> first | exact h.symm | simpa [hasOut] using h⟩
    loopless := ⟨fun a => by
      cases a with
      | none => exact id
      | some x => exact G.loopless.irrefl x.1⟩
  }
  have hcardW : Fintype.card W < Fintype.card V := by
    simpa [W, Fintype.card_option, Fintype.card_coe] using hT2
  have hcubH : IsCubic H := by
    intro a
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    cases a with
    | none =>
      have hbij : (cutEdges G T).card = (H.neighborFinset none).card := by
        refine Finset.card_bij (fun e he => some ⟨e.1, (mem_cutEdges.mp he).1⟩) ?_ ?_ ?_
        · intro e he
          rcases mem_cutEdges.mp he with ⟨hu, hw, huw⟩
          simp only [SimpleGraph.mem_neighborFinset, H, hasOut]
          exact ⟨e.2, hw, huw⟩
        · intro e₁ he₁ e₂ he₂ heq
          have h1 : e₁.1 = e₂.1 := congrArg Subtype.val (Option.some.inj heq)
          rcases mem_cutEdges.mp he₁ with ⟨hu₁, hw₁, ha₁⟩
          rcases mem_cutEdges.mp he₂ with ⟨_, hw₂, ha₂⟩
          have h2 : e₁.2 = e₂.2 := huniq_out e₁.1 hu₁ e₁.2 e₂.2 hw₁ hw₂ ha₁ (h1 ▸ ha₂)
          exact Prod.ext h1 h2
        · intro y hy
          cases y with
          | none => simp [SimpleGraph.mem_neighborFinset, H] at hy
          | some x =>
            simp only [SimpleGraph.mem_neighborFinset, H, hasOut] at hy
            rcases hy with ⟨w, hw, hxw⟩
            exact ⟨(x.1, w), mem_cutEdges.mpr ⟨x.2, hw, hxw⟩, rfl⟩
      omega
    | some x =>
      have hin : ((H.neighborFinset (some x)).filter (fun y => y.isSome)).card =
          ((G.neighborFinset x.1).filter (· ∈ T)).card := by
        refine Finset.card_bij (fun y hy => match y with | some z => z.1 | none => x.1) ?_ ?_ ?_
        · intro y hy
          cases y with
          | none => simp at hy
          | some z =>
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, H, Option.isSome_some,
              and_true] at hy
            exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G x.1 z.1).mpr hy, z.2⟩
        · intro y₁ hy₁ y₂ hy₂ heq
          cases y₁ with
          | none => simp at hy₁
          | some z₁ =>
            cases y₂ with
            | none => simp at hy₂
            | some z₂ => exact congrArg some (Subtype.ext heq)
        · intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwG, hwT⟩
          refine ⟨some ⟨w, hwT⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, H, Option.isSome_some,
            and_true]
          exact (SimpleGraph.mem_neighborFinset G x.1 w).mp hwG
      have hnone : ((H.neighborFinset (some x)).filter (fun y => !y.isSome)).card =
          ((G.neighborFinset x.1).filter (· ∉ T)).card := by
        by_cases ho : hasOut x
        · have hl : (H.neighborFinset (some x)).filter (fun y => !y.isSome) = {none} := by
            ext y
            cases y <;> simp [SimpleGraph.mem_neighborFinset, H, ho]
          rw [hl, Finset.card_singleton]
          rcases ho with ⟨w, hw, hxw⟩
          have hpos : 0 < ((G.neighborFinset x.1).filter (· ∉ T)).card :=
            Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G x.1 w).mpr hxw, hw⟩⟩
          have hle := hout_le_one x.1 x.2
          omega
        · have hl : (H.neighborFinset (some x)).filter (fun y => !y.isSome) = ∅ := by
            ext y
            cases y <;> simp [SimpleGraph.mem_neighborFinset, H, ho]
          have hr : (G.neighborFinset x.1).filter (· ∉ T) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hwG, hwT⟩
            exact ho ⟨w, hwT, (SimpleGraph.mem_neighborFinset G x.1 w).mp hwG⟩
          rw [hl, hr]
          rfl
      have htot : ((H.neighborFinset (some x)).filter (fun y => y.isSome)).card +
          ((H.neighborFinset (some x)).filter (fun y => !y.isSome)).card =
          (H.neighborFinset (some x)).card := by
        have hdisj : Disjoint ((H.neighborFinset (some x)).filter (fun y => y.isSome))
            ((H.neighborFinset (some x)).filter (fun y => !y.isSome)) := by
          rw [Finset.disjoint_left]
          intro y h1 h2
          have h1' := (Finset.mem_filter.mp h1).2
          have h2' := (Finset.mem_filter.mp h2).2
          simp [h1'] at h2'
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1
        ext y
        simp only [Finset.mem_union, Finset.mem_filter]
        cases y.isSome <;> simp
      have hds := deg_split hcub T x.1
      omega
  have hbrH : H.IsBridgeless := by
    apply bridgeless_of_reachable_deleteEdges
    intro a b hab
    let proj : V → W := fun v => if hv : v ∈ T then some ⟨v, hv⟩ else none
    cases a with
    | some x =>
      cases b with
      | some y =>
        have hxyG : G.Adj x.1 y.1 := hab
        obtain ⟨p⟩ := reachable_deleteEdges_of_bridgeless hbr hxyG
        have hmap : ∀ {u v : V}, (G.deleteEdges {s(x.1, y.1)}).Walk u v →
            (H.deleteEdges {s(some x, some y)}).Reachable (proj u) (proj v) := by
          intro u v q
          induction q with
          | nil => exact Reachable.refl _
          | @cons u₁ u₂ u₃ h12 q' ihq =>
            rw [SimpleGraph.deleteEdges_adj] at h12
            have hstep : (H.deleteEdges {s(some x, some y)}).Reachable (proj u₁) (proj u₂) := by
              by_cases h1 : u₁ ∈ T <;> by_cases h2 : u₂ ∈ T
              · apply Adj.reachable
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨?_, ?_⟩
                · simpa [proj, h1, h2, H] using h12.1
                · intro heq
                  simp only [proj, dif_pos h1, dif_pos h2, Set.mem_singleton_iff] at heq
                  apply h12.2
                  simp only [Set.mem_singleton_iff]
                  rw [Sym2.eq_iff] at heq ⊢
                  rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
                  · left
                    exact ⟨congrArg Subtype.val (Option.some.inj ha),
                      congrArg Subtype.val (Option.some.inj hb)⟩
                  · right
                    exact ⟨congrArg Subtype.val (Option.some.inj ha),
                      congrArg Subtype.val (Option.some.inj hb)⟩
              · apply Adj.reachable
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨?_, ?_⟩
                · simp only [proj, dif_pos h1, dif_neg h2, H, hasOut]
                  exact ⟨u₂, h2, h12.1⟩
                · simp [proj, h1, h2]
              · apply Adj.reachable
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨?_, ?_⟩
                · simp only [proj, dif_neg h1, dif_pos h2, H, hasOut]
                  exact ⟨u₁, h1, h12.1.symm⟩
                · simp [proj, h1, h2]
              · simp [proj, h1, h2]
            exact Reachable.trans hstep ihq
        simpa [proj, x.2, y.2] using hmap p
      | none =>
        rcases hab with ⟨w₀, hw₀, hxw₀⟩
        obtain ⟨p⟩ := reachable_deleteEdges_of_bridgeless hbr hxw₀
        obtain ⟨z, hz, y, hy, hzy, hreach⟩ := exists_first_exit p x.2 hw₀
        rw [SimpleGraph.deleteEdges_adj] at hzy
        have hz_ne : z ≠ x.1 := by
          intro heq
          have hyw : y = w₀ := huniq_out z hz y w₀ hy hw₀ hzy.1 (heq ▸ hxw₀)
          rw [heq, hyw] at hzy
          exact hzy.2 (by simp)
        have hlift : ∀ {u v : {v : V // v ∈ T}},
            ((G.deleteEdges {s(x.1, w₀)}).induce (T : Set V)).Reachable u v →
            (H.deleteEdges {s(some x, none)}).Reachable (some u) (some v) := by
          intro u v hr
          obtain ⟨q⟩ := hr
          induction q with
          | nil => exact Reachable.refl _
          | @cons u₁ u₂ u₃ h12 q' ihq =>
            have hstep : (H.deleteEdges {s(some x, none)}).Adj (some u₁) (some u₂) := by
              rw [SimpleGraph.deleteEdges_adj]
              exact ⟨h12.1, by simp⟩
            exact Reachable.trans (Adj.reachable hstep) ihq
        have hlast : (H.deleteEdges {s(some x, none)}).Adj (some ⟨z, hz⟩) none := by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨⟨y, hy, hzy.1⟩, ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact hz_ne (congrArg Subtype.val (Option.some.inj h1))
          · cases h2
        exact Reachable.trans (hlift hreach) (Adj.reachable hlast)
    | none =>
      cases b with
      | none => exact hab.elim
      | some x =>
        rcases hab with ⟨w₀, hw₀, hxw₀⟩
        obtain ⟨p⟩ := reachable_deleteEdges_of_bridgeless hbr hxw₀
        obtain ⟨z, hz, y, hy, hzy, hreach⟩ := exists_first_exit p x.2 hw₀
        rw [SimpleGraph.deleteEdges_adj] at hzy
        have hz_ne : z ≠ x.1 := by
          intro heq
          have hyw : y = w₀ := huniq_out z hz y w₀ hy hw₀ hzy.1 (heq ▸ hxw₀)
          rw [heq, hyw] at hzy
          exact hzy.2 (by simp)
        have hlift : ∀ {u v : {v : V // v ∈ T}},
            ((G.deleteEdges {s(x.1, w₀)}).induce (T : Set V)).Reachable u v →
            (H.deleteEdges {s(none, some x)}).Reachable (some u) (some v) := by
          intro u v hr
          obtain ⟨q⟩ := hr
          induction q with
          | nil => exact Reachable.refl _
          | @cons u₁ u₂ u₃ h12 q' ihq =>
            have hstep : (H.deleteEdges {s(none, some x)}).Adj (some u₁) (some u₂) := by
              rw [SimpleGraph.deleteEdges_adj]
              exact ⟨h12.1, by simp⟩
            exact Reachable.trans (Adj.reachable hstep) ihq
        have hlast : (H.deleteEdges {s(none, some x)}).Adj (some ⟨z, hz⟩) none := by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨⟨y, hy, hzy.1⟩, ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · cases h1
          · exact hz_ne (congrArg Subtype.val (Option.some.inj h1))
        exact (Reachable.trans (hlift hreach) (Adj.reachable hlast)).symm
  obtain ⟨M, hM⟩ := ih H hcardW hcubH hbrH
  obtain ⟨LH, hLHsym, hLHnon, hLHcard, hLHuniq⟩ := cover_to_labels H M hM
  let L (v w : V) : Finset (Fin 6) :=
    if hv : v ∈ T then
      if hw : w ∈ T then LH (some ⟨v, hv⟩) (some ⟨w, hw⟩)
      else if G.Adj v w then LH (some ⟨v, hv⟩) none else ∅
    else
      if hw : w ∈ T then
        if G.Adj v w then LH none (some ⟨w, hw⟩) else ∅
      else ∅
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro v w
    by_cases hv : v ∈ T <;> by_cases hw : w ∈ T
    · simp [L, hv, hw, hLHsym]
    · by_cases hadj : G.Adj v w
      · simp [L, hv, hw, hadj, hadj.symm, hLHsym]
      · have hadj' : ¬ G.Adj w v := fun h => hadj h.symm
        simp [L, hv, hw, hadj, hadj']
    · by_cases hadj : G.Adj v w
      · simp [L, hv, hw, hadj, hadj.symm, hLHsym]
      · have hadj' : ¬ G.Adj w v := fun h => hadj h.symm
        simp [L, hv, hw, hadj, hadj']
    · simp [L, hv, hw]
  · intro v w hv hna
    by_cases hw : w ∈ T
    · simp only [L, dif_pos hv, dif_pos hw]
      exact hLHnon (some ⟨v, hv⟩) (some ⟨w, hw⟩) hna
    · simp [L, hv, hw, hna]
  · intro v w hv hadj
    by_cases hw : w ∈ T
    · simp only [L, dif_pos hv, dif_pos hw]
      exact hLHcard (some ⟨v, hv⟩) (some ⟨w, hw⟩) hadj
    · simp only [L, dif_pos hv, dif_neg hw, if_pos hadj]
      exact hLHcard (some ⟨v, hv⟩) none ⟨w, hw, hadj⟩
  · intro v hv i
    obtain ⟨y, hy, hyu⟩ := hLHuniq (some ⟨v, hv⟩) i
    cases y with
    | some z =>
      refine ⟨z.1, ?_, ?_⟩
      · simpa [L, hv, z.2] using hy
      · intro w hw
        by_cases hwT : w ∈ T
        · simp only [L, dif_pos hv, dif_pos hwT] at hw
          exact congrArg Subtype.val (Option.some.inj (hyu (some ⟨w, hwT⟩) hw))
        · by_cases hadj : G.Adj v w
          · simp only [L, dif_pos hv, dif_neg hwT, if_pos hadj] at hw
            exact absurd (hyu none hw) (by simp)
          · simp [L, hv, hwT, hadj] at hw
    | none =>
      have hadjH : H.Adj (some ⟨v, hv⟩) none := by
        by_contra hna
        rw [hLHnon (some ⟨v, hv⟩) none hna] at hy
        simp at hy
      rcases hadjH with ⟨w₀, hw₀, hvw₀⟩
      refine ⟨w₀, ?_, ?_⟩
      · simpa [L, hv, hw₀, hvw₀] using hy
      · intro w hw
        by_cases hwT : w ∈ T
        · simp only [L, dif_pos hv, dif_pos hwT] at hw
          exact absurd (hyu (some ⟨w, hwT⟩) hw) (by simp)
        · by_cases hadj : G.Adj v w
          · exact huniq_out v hv w w₀ hwT hw₀ hadj hvw₀
          · simp [L, hv, hwT, hadj] at hw

-- Helper for Case 1: extract the 2 distinct endpoints of a 2-edge cut
private lemma two_cut_structure {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : IsCubic G) (hbr : G.IsBridgeless)
    {T : Finset V} (hT1 : 1 < T.card) (hcut : (cutEdges G T).card = 2) :
    4 ≤ T.card ∧ Even T.card ∧
    ∃ u₁ w₁ u₂ w₂ : V,
      u₁ ∈ T ∧ w₁ ∉ T ∧ G.Adj u₁ w₁ ∧
      u₂ ∈ T ∧ w₂ ∉ T ∧ G.Adj u₂ w₂ ∧
      u₁ ≠ u₂ ∧
      cutEdges G T = {(u₁, w₁), (u₂, w₂)} := by
  have heven : Even T.card := by
    have hpar := card_parity_cut hcub T
    rw [Nat.even_iff]
    omega
  have hge4 : 4 ≤ T.card := by
    by_contra! hlt
    have hT2 : T.card = 2 := by
      rcases heven with ⟨k, hk⟩
      omega
    have hsum := handshaking_cut hcub T
    have hle : (∑ v ∈ T, ((G.neighborFinset v).filter (· ∈ T)).card) ≤ 2 := by
      have h1 : ∀ v ∈ T, ((G.neighborFinset v).filter (· ∈ T)).card ≤ 1 := by
        intro v hv
        have hsub : (G.neighborFinset v).filter (· ∈ T) ⊆ T.erase v := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwG, hwT⟩
          exact Finset.mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset G v w).mp hwG).ne.symm, hwT⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv] at hc
        omega
      calc
        ∑ v ∈ T, ((G.neighborFinset v).filter (· ∈ T)).card
          ≤ ∑ _v ∈ T, 1 := Finset.sum_le_sum h1
        _ = T.card := by simp
        _ = 2 := hT2
    omega
  obtain ⟨e₁, e₂, hne, hpair⟩ := Finset.card_eq_two.mp hcut
  rcases e₁ with ⟨u₁, w₁⟩
  rcases e₂ with ⟨u₂, w₂⟩
  have h1 : (u₁, w₁) ∈ cutEdges G T := by rw [hpair]; simp
  have h2 : (u₂, w₂) ∈ cutEdges G T := by rw [hpair]; simp
  rcases mem_cutEdges.mp h1 with ⟨hu₁, hw₁, ha₁⟩
  rcases mem_cutEdges.mp h2 with ⟨hu₂, hw₂, ha₂⟩
  dsimp only at hu₁ hw₁ ha₁ hu₂ hw₂ ha₂
  have hu_ne : u₁ ≠ u₂ := by
    intro heq
    subst heq
    have hw_ne : w₁ ≠ w₂ := fun hw => hne (Prod.ext rfl hw)
    have hout_ge2 : 2 ≤ ((G.neighborFinset u₁).filter (· ∉ T)).card := by
      have hsub : ({w₁, w₂} : Finset V) ⊆ (G.neighborFinset u₁).filter (· ∉ T) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hw | hw
        · rw [hw]; exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u₁ w₁).mpr ha₁, hw₁⟩
        · rw [hw]; exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u₁ w₂).mpr ha₂, hw₂⟩
      calc
        2 = ({w₁, w₂} : Finset V).card := (Finset.card_pair hw_ne).symm
        _ ≤ ((G.neighborFinset u₁).filter (· ∉ T)).card := Finset.card_le_card hsub
    have herase := cutEdges_erase_card hcub hu₁
    rw [hcut] at herase
    have hne1 := cutEdges_ne_one hbr (T.erase u₁)
    have h1 : (cutEdges G (T.erase u₁)).card = 1 := by omega
    exact hne1 h1
  exact ⟨hge4, heven, u₁, w₁, u₂, w₂, hu₁, hw₁, ha₁, hu₂, hw₂, ha₂, hu_ne, hpair⟩

-- Parity lemma for a 2-cut shore label on an even shore
private lemma two_cut_label_eq {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset V} {u₁ w₁ u₂ w₂ : V}
    (heven : Even T.card) (hu₁ : u₁ ∈ T) (hu₂ : u₂ ∈ T) (hune : u₁ ≠ u₂)
    (hcut : cutEdges G T = {(u₁, w₁), (u₂, w₂)})
    {L : V → V → Finset (Fin 6)} (hL : IsShoreLabel G T L) :
    L u₁ w₁ = L u₂ w₂ := by
  rcases hL with ⟨hLsym, hLnon, _, hLuniq⟩
  have h1mem : (u₁, w₁) ∈ cutEdges G T := by rw [hcut]; simp
  have h2mem : (u₂, w₂) ∈ cutEdges G T := by rw [hcut]; simp
  have hw₁ : w₁ ∉ T := (mem_cutEdges.mp h1mem).2.1
  have hw₂ : w₂ ∉ T := (mem_cutEdges.mp h2mem).2.1
  have hiff : ∀ i : Fin 6, i ∈ L u₁ w₁ ↔ i ∈ L u₂ w₂ := by
    intro i
    have h_imp : ∀ (a₁ b₁ a₂ b₂ : V), a₁ ∈ T → b₁ ∉ T → a₂ ∈ T → b₂ ∉ T → a₁ ≠ a₂ →
        cutEdges G T = {(a₁, b₁), (a₂, b₂)} → i ∈ L a₁ b₁ → i ∈ L a₂ b₂ := by
      intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hane hcut' hi1
      by_contra hi2
      let A := {v : V // v ∈ T.erase a₁}
      have hcardA : Fintype.card A = T.card - 1 := by
        rw [Fintype.card_coe (T.erase a₁), Finset.card_erase_of_mem ha₁]
      have hnext : ∀ x : A, ∃ y : A, i ∈ L x.1 y.1 ∧ y ≠ x := by
        intro x
        have hxT : x.1 ∈ T := Finset.mem_of_mem_erase x.2
        have hxne : x.1 ≠ a₁ := Finset.ne_of_mem_erase x.2
        obtain ⟨y, hy, _⟩ := hLuniq x.1 hxT i
        have hadj : G.Adj x.1 y := by
          by_contra hna
          rw [hLnon x.1 y hxT hna] at hy
          simp at hy
        have hyT : y ∈ T := by
          by_contra hy_out
          have hmem : (x.1, y) ∈ cutEdges G T := mem_cutEdges.mpr ⟨hxT, hy_out, hadj⟩
          rw [hcut', Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · exact hxne (Prod.mk.inj h1).1
          · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
            exact hi2 hy
        have hy_ne_a1 : y ≠ a₁ := by
          intro hya
          subst hya
          obtain ⟨w, _, hwu⟩ := hLuniq y ha₁ i
          have h1 : x.1 = w := hwu x.1 (by dsimp only; rw [hLsym]; exact hy)
          have h2 : b₁ = w := hwu b₁ hi1
          have hxb : x.1 = b₁ := h1.trans h2.symm
          exact hb₁ (hxb ▸ hxT)
        have hyA : y ∈ T.erase a₁ := Finset.mem_erase.mpr ⟨hy_ne_a1, hyT⟩
        exact ⟨⟨y, hyA⟩, hy, fun heq => hadj.ne (congrArg Subtype.val heq).symm⟩
      let f : A → A := fun x => Classical.choose (hnext x)
      have hf_mem : ∀ x : A, i ∈ L x.1 (f x).1 := fun x => (Classical.choose_spec (hnext x)).1
      have hf_ne : ∀ x : A, f x ≠ x := fun x => (Classical.choose_spec (hnext x)).2
      have hf_inv : Function.Involutive f := by
        intro x
        have hfxT : (f x).1 ∈ T := Finset.mem_of_mem_erase (f x).2
        obtain ⟨w, _, hwu⟩ := hLuniq (f x).1 hfxT i
        have h1 : (f (f x)).1 = w := hwu (f (f x)).1 (hf_mem (f x))
        have h2 : x.1 = w := hwu x.1 (by dsimp only; rw [hLsym]; exact hf_mem x)
        exact Subtype.ext (h1.trans h2.symm)
      have hevA : Even (Fintype.card A) := even_card_of_involution f hf_inv hf_ne
      rw [hcardA] at hevA
      have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨a₁, ha₁⟩
      rcases heven with ⟨k, hk⟩
      rcases hevA with ⟨m, hm⟩
      omega
    exact ⟨h_imp u₁ w₁ u₂ w₂ hu₁ hw₁ hu₂ hw₂ hune hcut,
      h_imp u₂ w₂ u₁ w₁ hu₂ hw₂ hu₁ hw₁ hune.symm (by rw [hcut, Finset.pair_comm])⟩
  ext i
  exact hiff i

-- Case 1: cut size 2 (strong induction on T.card)
private lemma shore_of_cut_two {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : IsCubic G) (hbr : G.IsBridgeless)
    (ih : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → IsCubic H → H.IsBridgeless →
      ∃ M : Fin 6 → H.Subgraph, IsPerfectMatchingCover H 6 2 M) :
    ∀ n : ℕ, ∀ T : Finset V, T.card = n →
      1 < T.card → T.card + 1 < Fintype.card V → (cutEdges G T).card = 2 →
      ∃ L : V → V → Finset (Fin 6), IsShoreLabel G T L := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
    intro T hTn hT1 hT2 hcut
    obtain ⟨hge4, heven, u₁, w₁, u₂, w₂, hu₁, hw₁, ha₁, hu₂, hw₂, ha₂, hune, hpair⟩ :=
      two_cut_structure hcub hbr hT1 hcut
    have hcut_iff : ∀ x y : V, x ∈ T → y ∉ T → G.Adj x y →
        (x = u₁ ∧ y = w₁) ∨ (x = u₂ ∧ y = w₂) := by
      intro x y hx hy hxy
      have hmem : (x, y) ∈ cutEdges G T := mem_cutEdges.mpr ⟨hx, hy, hxy⟩
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · left; exact Prod.mk.inj h1
      · right; exact Prod.mk.inj h2
    by_cases hadj12 : G.Adj u₁ u₂
    · -- Subcase 1b: G.Adj u₁ u₂; peel T' = (T.erase u₁).erase u₂
      let T' : Finset V := (T.erase u₁).erase u₂
      have hu₂_er : u₂ ∈ T.erase u₁ := Finset.mem_erase.mpr ⟨hune.symm, hu₂⟩
      have hT'_card : T'.card = T.card - 2 := by
        dsimp [T']
        rw [Finset.card_erase_of_mem hu₂_er, Finset.card_erase_of_mem hu₁]
        omega
      have hge6 : 6 ≤ T.card := by
        by_contra! hlt
        have hT4 : T.card = 4 := by
          rcases heven with ⟨k, hk⟩
          omega
        have hT'2 : T'.card = 2 := by omega
        obtain ⟨z₁, z₂, hzne, hT'pair⟩ := Finset.card_eq_two.mp hT'2
        have hz_in : ∀ z ∈ T', z ∈ T ∧ z ≠ u₁ ∧ z ≠ u₂ := by
          intro z hz
          dsimp [T'] at hz
          rw [Finset.mem_erase, Finset.mem_erase] at hz
          exact ⟨hz.2.2, hz.2.1, hz.1⟩
        have hz_no_out : ∀ z ∈ T', ∀ w, G.Adj z w → w ∈ T := by
          intro z hz w hzw
          by_contra hw
          rcases hz_in z hz with ⟨hzT, hz1, hz2⟩
          rcases hcut_iff z w hzT hw hzw with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hz1 rfl
          · exact hz2 rfl
        have hT_eq : T = {u₁, u₂, z₁, z₂} := by
          ext v
          by_cases hv1 : v = u₁
          · subst hv1; simp [hu₁]
          · by_cases hv2 : v = u₂
            · subst hv2; simp [hu₂]
            · have : v ∈ T' ↔ v ∈ T := by simp [T', hv1, hv2]
              rw [← this, hT'pair]
              simp [hv1, hv2]
        have hz_adj_u1 : ∀ z ∈ T', G.Adj z u₁ := by
          intro z hz
          have hzT := (hz_in z hz).1
          have hsub : G.neighborFinset z ⊆ T.erase z := by
            intro w hw
            have hzw : G.Adj z w := (SimpleGraph.mem_neighborFinset G z w).mp hw
            exact Finset.mem_erase.mpr ⟨hzw.ne.symm, hz_no_out z hz w hzw⟩
          have hcard_eq : (G.neighborFinset z).card = (T.erase z).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hcub z, Finset.card_erase_of_mem hzT, hT4]
          have hEq : G.neighborFinset z = T.erase z := Finset.eq_of_subset_of_card_le hsub (by omega)
          have hu1_mem : u₁ ∈ T.erase z := Finset.mem_erase.mpr ⟨(hz_in z hz).2.1.symm, hu₁⟩
          rw [← hEq, SimpleGraph.mem_neighborFinset] at hu1_mem
          exact hu1_mem
        have hz1T' : z₁ ∈ T' := by rw [hT'pair]; simp
        have hz2T' : z₂ ∈ T' := by rw [hT'pair]; simp
        have h4sub : ({u₂, w₁, z₁, z₂} : Finset V) ⊆ G.neighborFinset u₁ := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [SimpleGraph.mem_neighborFinset]
          rcases hw with hw | hw | hw | hw
          · rw [hw]; exact hadj12
          · rw [hw]; exact ha₁
          · rw [hw]; exact (hz_adj_u1 z₁ hz1T').symm
          · rw [hw]; exact (hz_adj_u1 z₂ hz2T').symm
        have hcard4 : ({u₂, w₁, z₁, z₂} : Finset V).card = 4 := by
          have hw1_u2 : w₁ ≠ u₂ := fun h => hw₁ (h ▸ hu₂)
          have hw1_z1 : w₁ ≠ z₁ := fun h => hw₁ (h ▸ (hz_in z₁ hz1T').1)
          have hw1_z2 : w₁ ≠ z₂ := fun h => hw₁ (h ▸ (hz_in z₂ hz2T').1)
          have hu2_z1 : u₂ ≠ z₁ := (hz_in z₁ hz1T').2.2.symm
          have hu2_z2 : u₂ ≠ z₂ := (hz_in z₂ hz2T').2.2.symm
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hzne]
          · simp [hw1_z1, hw1_z2]
          · simp [hw1_u2.symm, hu2_z1, hu2_z2]
        have hle3 : 4 ≤ 3 := by
          calc
            4 = ({u₂, w₁, z₁, z₂} : Finset V).card := hcard4.symm
            _ ≤ (G.neighborFinset u₁).card := Finset.card_le_card h4sub
            _ = 3 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hcub u₁]
        omega
      -- Each of u₁, u₂ has exactly 1 neighbor in T'
      have hu1_in_T' : ((G.neighborFinset u₁).filter (· ∈ T')).card = 1 := by
        have h1 : (G.neighborFinset u₁).filter (· ∉ T') = {u₂, w₁} := by
          ext v
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨huv, hnot⟩
            by_cases hvT : v ∈ T
            · by_cases hv1 : v = u₁
              · exact (huv.ne hv1.symm).elim
              · by_cases hv2 : v = u₂
                · left; exact hv2
                · exact (hnot (Finset.mem_erase.mpr ⟨hv2, Finset.mem_erase.mpr ⟨hv1, hvT⟩⟩)).elim
            · rcases hcut_iff u₁ v hu₁ hvT huv with ⟨_, rfl⟩ | ⟨h, _⟩
              · right; rfl
              · exact (hune h).elim
          · rintro (rfl | rfl)
            · exact ⟨hadj12, by simp [T']⟩
            · exact ⟨ha₁, fun h => hw₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))⟩
        have hsplit := deg_split hcub T' u₁
        have hne_u2_w1 : u₂ ≠ w₁ := fun h => hw₁ (h ▸ hu₂)
        rw [h1, Finset.card_pair hne_u2_w1] at hsplit
        omega
      have hu2_in_T' : ((G.neighborFinset u₂).filter (· ∈ T')).card = 1 := by
        have h1 : (G.neighborFinset u₂).filter (· ∉ T') = {u₁, w₂} := by
          ext v
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨huv, hnot⟩
            by_cases hvT : v ∈ T
            · by_cases hv2 : v = u₂
              · exact (huv.ne hv2.symm).elim
              · by_cases hv1 : v = u₁
                · left; exact hv1
                · exact (hnot (Finset.mem_erase.mpr ⟨hv2, Finset.mem_erase.mpr ⟨hv1, hvT⟩⟩)).elim
            · rcases hcut_iff u₂ v hu₂ hvT huv with ⟨h, _⟩ | ⟨_, rfl⟩
              · exact (hune h.symm).elim
              · right; rfl
          · rintro (rfl | rfl)
            · exact ⟨hadj12.symm, by simp [T']⟩
            · exact ⟨ha₂, fun h => hw₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))⟩
        have hsplit := deg_split hcub T' u₂
        have hne_u1_w2 : u₁ ≠ w₂ := fun h => hw₂ (h ▸ hu₁)
        rw [h1, Finset.card_pair hne_u1_w2] at hsplit
        omega
      obtain ⟨a₁, ha₁_eq⟩ := Finset.card_eq_one.mp hu1_in_T'
      obtain ⟨a₂, ha₂_eq⟩ := Finset.card_eq_one.mp hu2_in_T'
      have ha₁_mem : a₁ ∈ (G.neighborFinset u₁).filter (· ∈ T') := by rw [ha₁_eq]; simp
      have ha₂_mem : a₂ ∈ (G.neighborFinset u₂).filter (· ∈ T') := by rw [ha₂_eq]; simp
      have ha₁T' : a₁ ∈ T' := (Finset.mem_filter.mp ha₁_mem).2
      have ha₂T' : a₂ ∈ T' := (Finset.mem_filter.mp ha₂_mem).2
      have ha₁_adj : G.Adj a₁ u₁ := ((SimpleGraph.mem_neighborFinset G u₁ a₁).mp
        (Finset.mem_filter.mp ha₁_mem).1).symm
      have ha₂_adj : G.Adj a₂ u₂ := ((SimpleGraph.mem_neighborFinset G u₂ a₂).mp
        (Finset.mem_filter.mp ha₂_mem).1).symm
      have hcutT'_eq : cutEdges G T' = {(a₁, u₁), (a₂, u₂)} := by
        ext ⟨x, y⟩
        rw [mem_cutEdges, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxT', hy_not, hxy⟩
          have hxT : x ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxT')
          have hx1 : x ≠ u₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxT')
          have hx2 : x ≠ u₂ := Finset.ne_of_mem_erase hxT'
          have hyT : y ∈ T := by
            by_contra hy_out
            rcases hcut_iff x y hxT hy_out hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hx1 rfl
            · exact hx2 rfl
          have hy12 : y = u₁ ∨ y = u₂ := by
            by_contra hnot
            push Not at hnot
            exact hy_not (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hyT⟩⟩)
          rcases hy12 with hy1 | hy2
          · left
            rw [hy1] at hxy ⊢
            have hx_f : x ∈ (G.neighborFinset u₁).filter (· ∈ T') :=
              Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u₁ x).mpr hxy.symm, hxT'⟩
            rw [ha₁_eq, Finset.mem_singleton] at hx_f
            exact Prod.ext hx_f rfl
          · right
            rw [hy2] at hxy ⊢
            have hx_f : x ∈ (G.neighborFinset u₂).filter (· ∈ T') :=
              Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u₂ x).mpr hxy.symm, hxT'⟩
            rw [ha₂_eq, Finset.mem_singleton] at hx_f
            exact Prod.ext hx_f rfl
        · rintro (h | h)
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact ⟨ha₁T', by simp [T'], ha₁_adj⟩
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact ⟨ha₂T', by simp [T'], ha₂_adj⟩
      have hcutT'_card : (cutEdges G T').card = 2 := by
        rw [hcutT'_eq, Finset.card_pair]
        intro h
        exact hune (Prod.mk.inj h).2
      have hT'1 : 1 < T'.card := by omega
      have hT'2 : T'.card + 1 < Fintype.card V := by omega
      have hT'_lt : T'.card < n := by omega
      -- Apply strong induction hypothesis to T'
      obtain ⟨L', hL'⟩ := ihn T'.card hT'_lt T' rfl hT'1 hT'2 hcutT'_card
      -- Show a₁ ≠ a₂ (from two_cut_structure on T')
      have ha_ne : a₁ ≠ a₂ := by
        obtain ⟨_, _, b₁, c₁, b₂, c₂, _, _, _, _, _, _, hbne, hbpair⟩ :=
          two_cut_structure hcub hbr hT'1 hcutT'_card
        have h1 : (a₁, u₁) ∈ ({(b₁, c₁), (b₂, c₂)} : Finset (V × V)) := by
          rw [← hbpair, hcutT'_eq]; simp
        have h2 : (a₂, u₂) ∈ ({(b₁, c₁), (b₂, c₂)} : Finset (V × V)) := by
          rw [← hbpair, hcutT'_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact (hune ((Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm)).elim
        · rw [(Prod.mk.inj h1).1, (Prod.mk.inj h2).1]; exact hbne
        · rw [(Prod.mk.inj h1).1, (Prod.mk.inj h2).1]; exact hbne.symm
        · exact (hune ((Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm)).elim
      have hevenT' : Even T'.card := by
        rw [hT'_card]
        rcases heven with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      have hC0_eq : L' a₁ u₁ = L' a₂ u₂ :=
        two_cut_label_eq hevenT' ha₁T' ha₂T' ha_ne hcutT'_eq hL'
      let C₀ : Finset (Fin 6) := L' a₁ u₁
      have hC0_card : C₀.card = 2 := hL'.2.2.1 a₁ u₁ ha₁T' ha₁_adj
      have hrem_card : (Finset.univ \ C₀).card = 4 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ C₀), Finset.card_fin, hC0_card]
      obtain ⟨C₁, hC1_sub, hC1_card⟩ :=
        Finset.exists_subset_card_eq (s := Finset.univ \ C₀) (n := 2) (by omega)
      let C₂ : Finset (Fin 6) := (Finset.univ \ C₀) \ C₁
      have hC2_card : C₂.card = 2 := by
        dsimp [C₂]
        rw [Finset.card_sdiff_of_subset hC1_sub, hrem_card, hC1_card]
      have hC01 : Disjoint C₀ C₁ := by
        rw [Finset.disjoint_left]
        intro i hi0 hi1
        exact (Finset.mem_sdiff.mp (hC1_sub hi1)).2 hi0
      have hC02 : Disjoint C₀ C₂ := by
        rw [Finset.disjoint_left]
        intro i hi0 hi2
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi2).1).2 hi0
      have hC12 : Disjoint C₁ C₂ := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (Finset.mem_sdiff.mp hi2).2 hi1
      have hpart : ∀ i : Fin 6, i ∈ C₀ ∨ i ∈ C₁ ∨ i ∈ C₂ := by
        intro i
        by_cases h0 : i ∈ C₀
        · exact Or.inl h0
        · by_cases h1 : i ∈ C₁
          · exact Or.inr (Or.inl h1)
          · right; right
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h0⟩, h1⟩
      -- Define L extending L' across {u₁, u₂}
      let L (v w : V) : Finset (Fin 6) :=
        if (v = u₁ ∧ w = u₂) ∨ (v = u₂ ∧ w = u₁) then C₁
        else if (v = u₁ ∧ w = w₁) ∨ (v = w₁ ∧ w = u₁) then C₂
        else if (v = u₂ ∧ w = w₂) ∨ (v = w₂ ∧ w = u₂) then C₂
        else if (v = u₁ ∧ w = a₁) ∨ (v = a₁ ∧ w = u₁) then C₀
        else if (v = u₂ ∧ w = a₂) ∨ (v = a₂ ∧ w = u₂) then C₀
        else if v ∈ T' ∧ w ∈ T' then L' v w
        else ∅
      have hu1_not_T' : u₁ ∉ T' := by simp [T']
      have hu2_not_T' : u₂ ∉ T' := by simp [T']
      have hw1_not_T' : w₁ ∉ T' := fun h => hw₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have hw2_not_T' : w₂ ∉ T' := fun h => hw₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have hu1_ne_w1 : u₁ ≠ w₁ := fun h => hw₁ (h ▸ hu₁)
      have hu1_ne_w2 : u₁ ≠ w₂ := fun h => hw₂ (h ▸ hu₁)
      have hu2_ne_w1 : u₂ ≠ w₁ := fun h => hw₁ (h ▸ hu₂)
      have hu2_ne_w2 : u₂ ≠ w₂ := fun h => hw₂ (h ▸ hu₂)
      have ha1_ne_u1 : a₁ ≠ u₁ := fun h => hu1_not_T' (h ▸ ha₁T')
      have ha1_ne_u2 : a₁ ≠ u₂ := fun h => hu2_not_T' (h ▸ ha₁T')
      have ha2_ne_u1 : a₂ ≠ u₁ := fun h => hu1_not_T' (h ▸ ha₂T')
      have ha2_ne_u2 : a₂ ≠ u₂ := fun h => hu2_not_T' (h ▸ ha₂T')
      have ha1_ne_w1 : a₁ ≠ w₁ := fun h => hw1_not_T' (h ▸ ha₁T')
      have ha2_ne_w2 : a₂ ≠ w₂ := fun h => hw2_not_T' (h ▸ ha₂T')
      have hL_u1_u2 : L u₁ u₂ = C₁ := by dsimp only [L]; rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
      have hL_u2_u1 : L u₂ u₁ = C₁ := by dsimp only [L]; rw [if_pos (Or.inr ⟨rfl, rfl⟩)]
      have hL_u1_w1 : L u₁ w₁ = C₂ := by
        dsimp only [L]
        rw [if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hu2_ne_w1.symm h; exact hune h),
          if_pos (Or.inl ⟨rfl, rfl⟩)]
      have hL_u2_w2 : L u₂ w₂ = C₂ := by
        dsimp only [L]
        rw [if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hune.symm h; exact hu1_ne_w2.symm h),
          if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hune.symm h; exact hu1_ne_w2.symm h),
          if_pos (Or.inl ⟨rfl, rfl⟩)]
      have hL_u1_a1 : L u₁ a₁ = C₀ := by
        dsimp only [L]
        rw [if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact ha1_ne_u2 h; exact hune h),
          if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact ha1_ne_w1 h; exact hu1_ne_w1 h),
          if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hune h; exact hu1_ne_w2 h),
          if_pos (Or.inl ⟨rfl, rfl⟩)]
      have hL_u2_a2 : L u₂ a₂ = C₀ := by
        dsimp only [L]
        rw [if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hune.symm h; exact ha2_ne_u1 h),
          if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hune.symm h; exact hu2_ne_w1 h),
          if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact ha2_ne_w2 h; exact hu2_ne_w2 h),
          if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hune.symm h; exact ha1_ne_u2 h.symm),
          if_pos (Or.inl ⟨rfl, rfl⟩)]
      have hL_u1_empty : ∀ w, w ≠ u₂ → w ≠ w₁ → w ≠ a₁ → L u₁ w = ∅ := by
        intro w hwu2 hww1 hwa1
        dsimp only [L]
        rw [if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hwu2 h; exact hune h),
          if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hww1 h; exact hu1_ne_w1 h),
          if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hune h; exact hu1_ne_w2 h),
          if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hwa1 h; exact ha1_ne_u1.symm h),
          if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hune h; exact ha2_ne_u1.symm h),
          if_neg (fun h => hu1_not_T' h.1)]
      have hL_u2_empty : ∀ w, w ≠ u₁ → w ≠ w₂ → w ≠ a₂ → L u₂ w = ∅ := by
        intro w hwu1 hww2 hwa2
        dsimp only [L]
        rw [if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hune.symm h; exact hwu1 h),
          if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hune.symm h; exact hu2_ne_w1 h),
          if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hww2 h; exact hu2_ne_w2 h),
          if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hune.symm h; exact ha1_ne_u2.symm h),
          if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hwa2 h; exact ha2_ne_u2.symm h),
          if_neg (fun h => hu2_not_T' h.1)]
      have hL_on_T' : ∀ v ∈ T', ∀ w : V, L v w = L' v w := by
        intro v hv w
        have hv1 : v ≠ u₁ := fun h => hu1_not_T' (h ▸ hv)
        have hv2 : v ≠ u₂ := fun h => hu2_not_T' (h ▸ hv)
        have hvw1 : v ≠ w₁ := fun h => hw1_not_T' (h ▸ hv)
        have hvw2 : v ≠ w₂ := fun h => hw2_not_T' (h ▸ hv)
        by_cases hwT' : w ∈ T'
        · have hw1' : w ≠ u₁ := fun h => hu1_not_T' (h ▸ hwT')
          have hw2' : w ≠ u₂ := fun h => hu2_not_T' (h ▸ hwT')
          have hww1 : w ≠ w₁ := fun h => hw1_not_T' (h ▸ hwT')
          have hww2 : w ≠ w₂ := fun h => hw2_not_T' (h ▸ hwT')
          simp [L, hv, hwT', hv1, hv2, hvw1, hvw2, hw1', hw2', hww1, hww2]
        · by_cases hwu1 : w = u₁
          · rw [hwu1]
            by_cases hva1 : v = a₁
            · rw [hva1]
              dsimp only [L]
              rw [if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact ha1_ne_u1 h; exact ha1_ne_u2 h),
                if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact ha1_ne_u1 h; exact ha1_ne_w1 h),
                if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact ha1_ne_u2 h; exact hune h),
                if_pos (Or.inr ⟨rfl, rfl⟩)]
            · have hna : ¬ G.Adj v u₁ := by
                intro hadj
                have hmem : (v, u₁) ∈ cutEdges G T' := mem_cutEdges.mpr ⟨hv, hu1_not_T', hadj⟩
                rw [hcutT'_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h1 | h2
                · exact hva1 (Prod.mk.inj h1).1
                · exact hune (Prod.mk.inj h2).2
              rw [hL'.2.1 v u₁ hv hna]
              dsimp only [L]
              rw [if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hv1 h; exact hv2 h),
                if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hv1 h; exact hvw1 h),
                if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hv2 h; exact hune h),
                if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hv1 h; exact hva1 h),
                if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hv2 h; exact hune h),
                if_neg (fun h => hu1_not_T' h.2)]
          · by_cases hwu2 : w = u₂
            · rw [hwu2]
              by_cases hva2 : v = a₂
              · rw [hva2]
                dsimp only [L]
                rw [if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact ha2_ne_u1 h; exact ha2_ne_u2 h),
                  if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact ha2_ne_u1 h; exact hune.symm h),
                  if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact ha2_ne_u2 h; exact ha2_ne_w2 h),
                  if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact ha2_ne_u1 h; exact hune.symm h),
                  if_pos (Or.inr ⟨rfl, rfl⟩)]
                exact hC0_eq
              · have hna : ¬ G.Adj v u₂ := by
                  intro hadj
                  have hmem : (v, u₂) ∈ cutEdges G T' := mem_cutEdges.mpr ⟨hv, hu2_not_T', hadj⟩
                  rw [hcutT'_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
                  rcases hmem with h1 | h2
                  · exact hune.symm (Prod.mk.inj h1).2
                  · exact hva2 (Prod.mk.inj h2).1
                rw [hL'.2.1 v u₂ hv hna]
                dsimp only [L]
                rw [if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hv1 h; exact hv2 h),
                  if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hv1 h; exact hune.symm h),
                  if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hv2 h; exact hvw2 h),
                  if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hv1 h; exact hune.symm h),
                  if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hv2 h; exact hva2 h),
                  if_neg (fun h => hu2_not_T' h.2)]
            · have hna : ¬ G.Adj v w := by
                intro hadj
                have hmem : (v, w) ∈ cutEdges G T' := mem_cutEdges.mpr ⟨hv, hwT', hadj⟩
                rw [hcutT'_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h1 | h2
                · exact hwu1 (Prod.mk.inj h1).2
                · exact hwu2 (Prod.mk.inj h2).2
              rw [hL'.2.1 v w hv hna]
              dsimp only [L]
              rw [if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hv1 h; exact hv2 h),
                if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hv1 h; exact hvw1 h),
                if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hv2 h; exact hvw2 h),
                if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hv1 h; exact hwu1 h),
                if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hv2 h; exact hwu2 h),
                if_neg (fun h => hwT' h.2)]
      have hu1_only : ∀ w : V, G.Adj u₁ w → w = u₂ ∨ w = w₁ ∨ w = a₁ := by
        intro w hw
        by_cases hwT' : w ∈ T'
        · right; right
          have hmem : w ∈ (G.neighborFinset u₁).filter (· ∈ T') :=
            Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u₁ w).mpr hw, hwT'⟩
          rw [ha₁_eq, Finset.mem_singleton] at hmem
          exact hmem
        · by_cases hwT : w ∈ T
          · left
            by_contra hne2
            exact hwT' (Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hw.ne.symm, hwT⟩⟩)
          · right; left
            rcases hcut_iff u₁ w hu₁ hwT hw with ⟨_, rfl⟩ | ⟨h, _⟩
            · rfl
            · exact (hune h).elim
      have hu2_only : ∀ w : V, G.Adj u₂ w → w = u₁ ∨ w = w₂ ∨ w = a₂ := by
        intro w hw
        by_cases hwT' : w ∈ T'
        · right; right
          have hmem : w ∈ (G.neighborFinset u₂).filter (· ∈ T') :=
            Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u₂ w).mpr hw, hwT'⟩
          rw [ha₂_eq, Finset.mem_singleton] at hmem
          exact hmem
        · by_cases hwT : w ∈ T
          · left
            by_contra hne1
            exact hwT' (Finset.mem_erase.mpr ⟨hw.ne.symm, Finset.mem_erase.mpr ⟨hne1, hwT⟩⟩)
          · right; left
            rcases hcut_iff u₂ w hu₂ hwT hw with ⟨h, _⟩ | ⟨_, rfl⟩
            · exact (hune h.symm).elim
            · rfl
      refine ⟨L, ?_, ?_, ?_, ?_⟩
      · intro v w
        dsimp only [L]
        have swap : ∀ {a b : V}, ((v = a ∧ w = b) ∨ (v = b ∧ w = a)) ↔
            ((w = a ∧ v = b) ∨ (w = b ∧ v = a)) := fun {a b} =>
          ⟨fun h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩),
           fun h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
        by_cases h1 : (v = u₁ ∧ w = u₂) ∨ (v = u₂ ∧ w = u₁)
        · rw [if_pos h1, if_pos (swap.mp h1)]
        · rw [if_neg h1, if_neg (mt swap.mpr h1)]
          by_cases h2 : (v = u₁ ∧ w = w₁) ∨ (v = w₁ ∧ w = u₁)
          · rw [if_pos h2, if_pos (swap.mp h2)]
          · rw [if_neg h2, if_neg (mt swap.mpr h2)]
            by_cases h3 : (v = u₂ ∧ w = w₂) ∨ (v = w₂ ∧ w = u₂)
            · rw [if_pos h3, if_pos (swap.mp h3)]
            · rw [if_neg h3, if_neg (mt swap.mpr h3)]
              by_cases h4 : (v = u₁ ∧ w = a₁) ∨ (v = a₁ ∧ w = u₁)
              · rw [if_pos h4, if_pos (swap.mp h4)]
              · rw [if_neg h4, if_neg (mt swap.mpr h4)]
                by_cases h5 : (v = u₂ ∧ w = a₂) ∨ (v = a₂ ∧ w = u₂)
                · rw [if_pos h5, if_pos (swap.mp h5)]
                · rw [if_neg h5, if_neg (mt swap.mpr h5)]
                  by_cases h6 : v ∈ T' ∧ w ∈ T'
                  · rw [if_pos h6, if_pos ⟨h6.2, h6.1⟩, hL'.1 v w]
                  · rw [if_neg h6, if_neg (fun h => h6 ⟨h.2, h.1⟩)]
      · intro v w hv hna
        by_cases hv1 : v = u₁
        · rcases hv1 with rfl
          exact hL_u1_empty w (fun h => hna (h ▸ hadj12))
            (fun h => hna (h ▸ ha₁)) (fun h => hna (h ▸ ha₁_adj.symm))
        · by_cases hv2 : v = u₂
          · rcases hv2 with rfl
            exact hL_u2_empty w (fun h => hna (h ▸ hadj12.symm))
              (fun h => hna (h ▸ ha₂)) (fun h => hna (h ▸ ha₂_adj.symm))
          · have hvT' : v ∈ T' := Finset.mem_erase.mpr ⟨hv2, Finset.mem_erase.mpr ⟨hv1, hv⟩⟩
            rw [hL_on_T' v hvT' w]
            exact hL'.2.1 v w hvT' hna
      · intro v w hv hadj
        by_cases hv1 : v = u₁
        · rcases hv1 with rfl
          rcases hu1_only w hadj with rfl | rfl | rfl
          · rw [hL_u1_u2]; exact hC1_card
          · rw [hL_u1_w1]; exact hC2_card
          · rw [hL_u1_a1]; exact hC0_card
        · by_cases hv2 : v = u₂
          · rcases hv2 with rfl
            rcases hu2_only w hadj with rfl | rfl | rfl
            · rw [hL_u2_u1]; exact hC1_card
            · rw [hL_u2_w2]; exact hC2_card
            · rw [hL_u2_a2]; exact hC0_card
          · have hvT' : v ∈ T' := Finset.mem_erase.mpr ⟨hv2, Finset.mem_erase.mpr ⟨hv1, hv⟩⟩
            rw [hL_on_T' v hvT' w]
            exact hL'.2.2.1 v w hvT' hadj
      · intro v hv i
        by_cases hv1 : v = u₁
        · rw [hv1]
          have hmem_only : ∀ w, i ∈ L u₁ w → w = u₂ ∨ w = w₁ ∨ w = a₁ := by
            intro w hw
            apply hu1_only w
            by_contra hna
            rw [hL_u1_empty w (fun h => hna (h ▸ hadj12))
              (fun h => hna (h ▸ ha₁)) (fun h => hna (h ▸ ha₁_adj.symm))] at hw
            simp at hw
          rcases hpart i with hi0 | hi1 | hi2
          · refine ⟨a₁, by dsimp only; rwa [hL_u1_a1], fun w hw => ?_⟩
            rcases hmem_only w hw with rfl | rfl | rfl
            · rw [hL_u1_u2] at hw; exact (Finset.disjoint_left.mp hC01 hi0 hw).elim
            · rw [hL_u1_w1] at hw; exact (Finset.disjoint_left.mp hC02 hi0 hw).elim
            · rfl
          · refine ⟨u₂, by dsimp only; rwa [hL_u1_u2], fun w hw => ?_⟩
            rcases hmem_only w hw with rfl | rfl | rfl
            · rfl
            · rw [hL_u1_w1] at hw; exact (Finset.disjoint_left.mp hC12 hi1 hw).elim
            · rw [hL_u1_a1] at hw; exact (Finset.disjoint_left.mp hC01 hw hi1).elim
          · refine ⟨w₁, by dsimp only; rwa [hL_u1_w1], fun w hw => ?_⟩
            rcases hmem_only w hw with rfl | rfl | rfl
            · rw [hL_u1_u2] at hw; exact (Finset.disjoint_left.mp hC12 hw hi2).elim
            · rfl
            · rw [hL_u1_a1] at hw; exact (Finset.disjoint_left.mp hC02 hw hi2).elim
        · by_cases hv2 : v = u₂
          · rw [hv2]
            have hmem_only : ∀ w, i ∈ L u₂ w → w = u₁ ∨ w = w₂ ∨ w = a₂ := by
              intro w hw
              apply hu2_only w
              by_contra hna
              rw [hL_u2_empty w (fun h => hna (h ▸ hadj12.symm))
                (fun h => hna (h ▸ ha₂)) (fun h => hna (h ▸ ha₂_adj.symm))] at hw
              simp at hw
            rcases hpart i with hi0 | hi1 | hi2
            · refine ⟨a₂, by dsimp only; rwa [hL_u2_a2], fun w hw => ?_⟩
              rcases hmem_only w hw with rfl | rfl | rfl
              · rw [hL_u2_u1] at hw; exact (Finset.disjoint_left.mp hC01 hi0 hw).elim
              · rw [hL_u2_w2] at hw; exact (Finset.disjoint_left.mp hC02 hi0 hw).elim
              · rfl
            · refine ⟨u₁, by dsimp only; rwa [hL_u2_u1], fun w hw => ?_⟩
              rcases hmem_only w hw with rfl | rfl | rfl
              · rfl
              · rw [hL_u2_w2] at hw; exact (Finset.disjoint_left.mp hC12 hi1 hw).elim
              · rw [hL_u2_a2] at hw; exact (Finset.disjoint_left.mp hC01 hw hi1).elim
            · refine ⟨w₂, by dsimp only; rwa [hL_u2_w2], fun w hw => ?_⟩
              rcases hmem_only w hw with rfl | rfl | rfl
              · rw [hL_u2_u1] at hw; exact (Finset.disjoint_left.mp hC12 hw hi2).elim
              · rfl
              · rw [hL_u2_a2] at hw; exact (Finset.disjoint_left.mp hC02 hw hi2).elim
          · have hvT' : v ∈ T' := Finset.mem_erase.mpr ⟨hv2, Finset.mem_erase.mpr ⟨hv1, hv⟩⟩
            simpa [hL_on_T' v hvT'] using hL'.2.2.2 v hvT' i
    · -- Subcase 1a: ¬ G.Adj u₁ u₂; form H = G[T] + {u₁, u₂}
      let W := {v : V // v ∈ T}
      let x₁ : W := ⟨u₁, hu₁⟩
      let x₂ : W := ⟨u₂, hu₂⟩
      have hxne : x₁ ≠ x₂ := fun h => hune (congrArg Subtype.val h)
      let H : SimpleGraph W := {
        Adj := fun a b => G.Adj a.1 b.1 ∨ (a = x₁ ∧ b = x₂) ∨ (a = x₂ ∧ b = x₁)
        symm := ⟨fun a b h => by
          rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        loopless := ⟨fun a h => by
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact G.loopless.irrefl a.1 h
          · exact hxne (h1.symm.trans h2)
          · exact hxne (h2.symm.trans h1)⟩
      }
      have hcardW : Fintype.card W < Fintype.card V := by
        have hlt : T.card < Fintype.card V := by omega
        simpa [W, Fintype.card_coe] using hlt
      have hcubH : IsCubic H := by
        intro x
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        by_cases hx1 : x = x₁
        · subst hx1
          have hset : H.neighborFinset x₁ = insert x₂
              ((G.neighborFinset u₁).filter (· ∈ T) |>.attach.map
                ⟨fun (y : {v // v ∈ (G.neighborFinset u₁).filter (· ∈ T)}) =>
                    (⟨y.1, (Finset.mem_filter.mp y.2).2⟩ : W),
                 fun _ _ h => Subtype.ext (congrArg (Subtype.val : W → V) h)⟩) := by
            ext y
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_map,
              Finset.mem_attach, true_and, Function.Embedding.coeFn_mk, Subtype.exists, H]
            constructor
            · rintro (hG | ⟨_, rfl⟩ | ⟨h12, _⟩)
              · right
                exact ⟨y.1, Finset.mem_filter.mpr
                  ⟨(SimpleGraph.mem_neighborFinset G u₁ y.1).mpr hG, y.2⟩, rfl⟩
              · left; rfl
              · exact (hxne h12).elim
            · rintro (rfl | ⟨v, hv, hy⟩)
              · simp
              · left
                have hvG : G.Adj u₁ v := (SimpleGraph.mem_neighborFinset G u₁ v).mp
                  (Finset.mem_filter.mp hv).1
                have : y.1 = v := (congrArg Subtype.val hy).symm
                rwa [this]
          have hnotmem : x₂ ∉ ((G.neighborFinset u₁).filter (· ∈ T) |>.attach.map
              ⟨fun (y : {v // v ∈ (G.neighborFinset u₁).filter (· ∈ T)}) =>
                  (⟨y.1, (Finset.mem_filter.mp y.2).2⟩ : W),
               fun _ _ h => Subtype.ext (congrArg (Subtype.val : W → V) h)⟩) := by
            simp only [Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk,
              Subtype.exists]
            rintro ⟨v, hv, heq⟩
            have hvu : v = u₂ := congrArg Subtype.val heq
            subst hvu
            exact hadj12 ((SimpleGraph.mem_neighborFinset G u₁ v).mp (Finset.mem_filter.mp hv).1)
          rw [hset, Finset.card_insert_of_notMem hnotmem, Finset.card_map, Finset.card_attach]
          have hout1 : (G.neighborFinset u₁).filter (· ∉ T) = {w₁} := by
            ext w
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · rintro ⟨hwG, hwT⟩
              rcases hcut_iff u₁ w hu₁ hwT hwG with ⟨_, rfl⟩ | ⟨h, _⟩
              · rfl
              · exact (hune h).elim
            · rintro rfl; exact ⟨ha₁, hw₁⟩
          have hds := deg_split hcub T u₁
          rw [hout1, Finset.card_singleton] at hds
          omega
        · by_cases hx2 : x = x₂
          · subst hx2
            have hset : H.neighborFinset x₂ = insert x₁
                ((G.neighborFinset u₂).filter (· ∈ T) |>.attach.map
                  ⟨fun (y : {v // v ∈ (G.neighborFinset u₂).filter (· ∈ T)}) =>
                      (⟨y.1, (Finset.mem_filter.mp y.2).2⟩ : W),
                   fun _ _ h => Subtype.ext (congrArg (Subtype.val : W → V) h)⟩) := by
              ext y
              simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_map,
                Finset.mem_attach, true_and, Function.Embedding.coeFn_mk, Subtype.exists, H]
              constructor
              · rintro (hG | ⟨h21, _⟩ | ⟨_, rfl⟩)
                · right
                  exact ⟨y.1, Finset.mem_filter.mpr
                    ⟨(SimpleGraph.mem_neighborFinset G u₂ y.1).mpr hG, y.2⟩, rfl⟩
                · exact (hxne h21.symm).elim
                · left; rfl
              · rintro (rfl | ⟨v, hv, hy⟩)
                · simp
                · left
                  have hvG : G.Adj u₂ v := (SimpleGraph.mem_neighborFinset G u₂ v).mp
                    (Finset.mem_filter.mp hv).1
                  have : y.1 = v := (congrArg Subtype.val hy).symm
                  rwa [this]
            have hnotmem : x₁ ∉ ((G.neighborFinset u₂).filter (· ∈ T) |>.attach.map
                ⟨fun (y : {v // v ∈ (G.neighborFinset u₂).filter (· ∈ T)}) =>
                    (⟨y.1, (Finset.mem_filter.mp y.2).2⟩ : W),
                 fun _ _ h => Subtype.ext (congrArg (Subtype.val : W → V) h)⟩) := by
              simp only [Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk,
                Subtype.exists]
              rintro ⟨v, hv, heq⟩
              have hvu : v = u₁ := congrArg Subtype.val heq
              subst hvu
              exact hadj12 ((SimpleGraph.mem_neighborFinset G u₂ v).mp
                (Finset.mem_filter.mp hv).1).symm
            rw [hset, Finset.card_insert_of_notMem hnotmem, Finset.card_map, Finset.card_attach]
            have hout2 : (G.neighborFinset u₂).filter (· ∉ T) = {w₂} := by
              ext w
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
              constructor
              · rintro ⟨hwG, hwT⟩
                rcases hcut_iff u₂ w hu₂ hwT hwG with ⟨h, _⟩ | ⟨_, rfl⟩
                · exact (hune h.symm).elim
                · rfl
              · rintro rfl; exact ⟨ha₂, hw₂⟩
            have hds := deg_split hcub T u₂
            rw [hout2, Finset.card_singleton] at hds
            omega
          · have hno : ∀ w, G.Adj x.1 w → w ∈ T := by
              intro w hxw
              by_contra hw
              rcases hcut_iff x.1 w x.2 hw hxw with ⟨h, _⟩ | ⟨h, _⟩
              · exact hx1 (Subtype.ext h)
              · exact hx2 (Subtype.ext h)
            have hbij : (H.neighborFinset x).card = (G.neighborFinset x.1).card := by
              refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
              · intro y hy
                simp only [SimpleGraph.mem_neighborFinset, H] at hy ⊢
                rcases hy with hG | ⟨h, _⟩ | ⟨h, _⟩
                · exact hG
                · exact (hx1 h).elim
                · exact (hx2 h).elim
              · intro y₁ _ y₂ _ h
                exact Subtype.ext h
              · intro w hw
                have hadj : G.Adj x.1 w := (SimpleGraph.mem_neighborFinset G x.1 w).mp hw
                exact ⟨⟨w, hno w hadj⟩,
                  by simp only [SimpleGraph.mem_neighborFinset, H]; exact Or.inl hadj, rfl⟩
            rw [hbij, SimpleGraph.card_neighborFinset_eq_degree, hcub x.1]
      have hbrH : H.IsBridgeless := by
        apply bridgeless_of_reachable_deleteEdges
        intro a b hab
        rcases hab with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · -- Old edge s(a, b) in G[T]: use walk in G \ {s(a.1, b.1)}
          have hne_new : s(x₁, x₂) ≠ s(a, b) := by
            intro heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj12 hG
            · exact hadj12 hG.symm
          have h12_del : (H.deleteEdges {s(a, b)}).Adj x₁ x₂ := by
            rw [SimpleGraph.deleteEdges_adj]
            exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), by simpa using hne_new⟩
          obtain ⟨p⟩ := reachable_deleteEdges_of_bridgeless hbr hG
          have hinv : ∀ {u w : V}, (G.deleteEdges {s(a.1, b.1)}).Walk u w → w = b.1 →
              (∀ hu : u ∈ T, (H.deleteEdges {s(a, b)}).Reachable ⟨u, hu⟩ b) ∧
              (u ∉ T → (H.deleteEdges {s(a, b)}).Reachable x₁ b) := by
            intro u w q
            induction q with
            | nil =>
              intro hw
              refine ⟨fun hu => ?_, fun h => (h (hw ▸ b.2)).elim⟩
              have : (⟨_, hu⟩ : W) = b := Subtype.ext hw
              rw [this]
            | @cons u₁' u₂' u₃' h12 q' ihq =>
              intro hw
              have ihq' := ihq hw
              rw [SimpleGraph.deleteEdges_adj] at h12
              constructor
              · intro hu₁'
                by_cases hu₂' : u₂' ∈ T
                · have hstep : (H.deleteEdges {s(a, b)}).Adj ⟨u₁', hu₁'⟩ ⟨u₂', hu₂'⟩ := by
                    rw [SimpleGraph.deleteEdges_adj]
                    refine ⟨Or.inl h12.1, ?_⟩
                    intro heq
                    apply h12.2
                    simp only [Set.mem_singleton_iff] at heq ⊢
                    simpa using congrArg (Sym2.map Subtype.val) heq
                  exact Reachable.trans (Adj.reachable hstep) (ihq'.1 hu₂')
                · have hrx1 := ihq'.2 hu₂'
                  rcases hcut_iff u₁' u₂' hu₁' hu₂' h12.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact hrx1
                  · exact Reachable.trans (Adj.reachable h12_del.symm) hrx1
              · intro hu₁'
                by_cases hu₂' : u₂' ∈ T
                · have hr2 := ihq'.1 hu₂'
                  rcases hcut_iff u₂' u₁' hu₂' hu₁' h12.1.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact hr2
                  · exact Reachable.trans (Adj.reachable h12_del) hr2
                · exact ihq'.2 hu₂'
          exact (hinv p rfl).1 a.2
        · -- New edge s(x₁, x₂): walk in G \ {s(u₁, w₁)} from u₁ to w₁
          obtain ⟨p⟩ := reachable_deleteEdges_of_bridgeless hbr ha₁
          obtain ⟨z, hz, y, hy, hzy, hreach⟩ := exists_first_exit p hu₁ hw₁
          rw [SimpleGraph.deleteEdges_adj] at hzy
          have hz_eq : z = u₂ := by
            rcases hcut_iff z y hz hy hzy.1 with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
            · exact (hzy.2 (by simp)).elim
            · rfl
          have hlift : ∀ {u v : W},
              ((G.deleteEdges {s(u₁, w₁)}).induce (T : Set V)).Reachable u v →
              (H.deleteEdges {s(x₁, x₂)}).Reachable u v := by
            intro u v hr
            obtain ⟨q⟩ := hr
            induction q with
            | nil => exact Reachable.refl _
            | @cons u₁' u₂' u₃' h12 q' ihq =>
              have hstep : (H.deleteEdges {s(x₁, x₂)}).Adj u₁' u₂' := by
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨Or.inl h12.1, ?_⟩
                simp only [Set.mem_singleton_iff, Sym2.eq_iff]
                rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact hadj12 h12.1
                · exact hadj12 h12.1.symm
              exact Reachable.trans (Adj.reachable hstep) ihq
          have : (⟨z, hz⟩ : W) = x₂ := Subtype.ext hz_eq
          exact this ▸ hlift hreach
        · -- New edge s(x₂, x₁): symmetric
          obtain ⟨p⟩ := reachable_deleteEdges_of_bridgeless hbr ha₁
          obtain ⟨z, hz, y, hy, hzy, hreach⟩ := exists_first_exit p hu₁ hw₁
          rw [SimpleGraph.deleteEdges_adj] at hzy
          have hz_eq : z = u₂ := by
            rcases hcut_iff z y hz hy hzy.1 with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
            · exact (hzy.2 (by simp)).elim
            · rfl
          have hlift : ∀ {u v : W},
              ((G.deleteEdges {s(u₁, w₁)}).induce (T : Set V)).Reachable u v →
              (H.deleteEdges {s(x₂, x₁)}).Reachable u v := by
            intro u v hr
            obtain ⟨q⟩ := hr
            induction q with
            | nil => exact Reachable.refl _
            | @cons u₁' u₂' u₃' h12 q' ihq =>
              have hstep : (H.deleteEdges {s(x₂, x₁)}).Adj u₁' u₂' := by
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨Or.inl h12.1, ?_⟩
                simp only [Set.mem_singleton_iff, Sym2.eq_iff]
                rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact hadj12 h12.1.symm
                · exact hadj12 h12.1
              exact Reachable.trans (Adj.reachable hstep) ihq
          have : (⟨z, hz⟩ : W) = x₂ := Subtype.ext hz_eq
          exact (this ▸ hlift hreach).symm
      obtain ⟨M, hM⟩ := ih H hcardW hcubH hbrH
      obtain ⟨LH, hLHsym, hLHnon, hLHcard, hLHuniq⟩ := cover_to_labels H M hM
      let C : Finset (Fin 6) := LH x₁ x₂
      let L (v w : V) : Finset (Fin 6) :=
        if (v = u₁ ∧ w = w₁) ∨ (v = w₁ ∧ w = u₁) then C
        else if (v = u₂ ∧ w = w₂) ∨ (v = w₂ ∧ w = u₂) then C
        else if hv : v ∈ T then
          if hw : w ∈ T then
            if G.Adj v w then LH ⟨v, hv⟩ ⟨w, hw⟩ else ∅
          else ∅
        else ∅
      have hL_u1_w1 : L u₁ w₁ = C := by simp [L]
      have hL_u2_w2 : L u₂ w₂ = C := by
        simp [L, hune.symm, fun h : u₂ = w₁ => hw₁ (h ▸ hu₂)]
      refine ⟨L, ?_, ?_, ?_, ?_⟩
      · intro v w
        have h1 : ((v = u₁ ∧ w = w₁) ∨ (v = w₁ ∧ w = u₁)) ↔
            ((w = u₁ ∧ v = w₁) ∨ (w = w₁ ∧ v = u₁)) := by tauto
        have h2 : ((v = u₂ ∧ w = w₂) ∨ (v = w₂ ∧ w = u₂)) ↔
            ((w = u₂ ∧ v = w₂) ∨ (w = w₂ ∧ v = u₂)) := by tauto
        by_cases c1 : (v = u₁ ∧ w = w₁) ∨ (v = w₁ ∧ w = u₁)
        · simp [L, c1, h1.mp c1]
        · by_cases c2 : (v = u₂ ∧ w = w₂) ∨ (v = w₂ ∧ w = u₂)
          · simp [L, c1, h1.not.mp c1, c2, h2.mp c2]
          · by_cases hv : v ∈ T <;> by_cases hw : w ∈ T
            · by_cases hadj : G.Adj v w
              · simp [L, c1, h1.not.mp c1, c2, h2.not.mp c2, hv, hw, hadj, hadj.symm, hLHsym]
              · have hadj' : ¬ G.Adj w v := fun h => hadj h.symm
                simp [L, c1, h1.not.mp c1, c2, h2.not.mp c2, hv, hw, hadj, hadj']
            · simp [L, c1, h1.not.mp c1, c2, h2.not.mp c2, hv, hw]
            · simp [L, c1, h1.not.mp c1, c2, h2.not.mp c2, hv, hw]
            · simp [L, c1, h1.not.mp c1, c2, h2.not.mp c2, hv, hw]
      · intro v w hv hna
        have hc1 : ¬ ((v = u₁ ∧ w = w₁) ∨ (v = w₁ ∧ w = u₁)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hna ha₁
          · exact hw₁ hv
        have hc2 : ¬ ((v = u₂ ∧ w = w₂) ∨ (v = w₂ ∧ w = u₂)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hna ha₂
          · exact hw₂ hv
        by_cases hw : w ∈ T
        · simp [L, hc1, hc2, hv, hw, hna]
        · simp [L, hc1, hc2, hv, hw]
      · intro v w hv hadj
        by_cases hw : w ∈ T
        · have hc1 : ¬ ((v = u₁ ∧ w = w₁) ∨ (v = w₁ ∧ w = u₁)) := by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hw₁ hw
            · exact hw₁ hv
          have hc2 : ¬ ((v = u₂ ∧ w = w₂) ∨ (v = w₂ ∧ w = u₂)) := by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hw₂ hw
            · exact hw₂ hv
          simp only [L, if_neg hc1, if_neg hc2, dif_pos hv, dif_pos hw, if_pos hadj]
          exact hLHcard ⟨v, hv⟩ ⟨w, hw⟩ (Or.inl hadj)
        · rcases hcut_iff v w hv hw hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hL_u1_w1]
            exact hLHcard x₁ x₂ (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · rw [hL_u2_w2]
            exact hLHcard x₁ x₂ (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · intro v hv i
        obtain ⟨y, hy, hyu⟩ := hLHuniq ⟨v, hv⟩ i
        have hadjH : H.Adj ⟨v, hv⟩ y := by
          by_contra hna
          rw [hLHnon ⟨v, hv⟩ y hna] at hy
          simp at hy
        rcases hadjH with hG | ⟨h1, rfl⟩ | ⟨h2, rfl⟩
        · refine ⟨y.1, ?_, ?_⟩
          · have hc1 : ¬ ((v = u₁ ∧ y.1 = w₁) ∨ (v = w₁ ∧ y.1 = u₁)) := by
              rintro (⟨_, h⟩ | ⟨h, _⟩)
              · exact hw₁ (h ▸ y.2)
              · exact hw₁ (h ▸ hv)
            have hc2 : ¬ ((v = u₂ ∧ y.1 = w₂) ∨ (v = w₂ ∧ y.1 = u₂)) := by
              rintro (⟨_, h⟩ | ⟨h, _⟩)
              · exact hw₂ (h ▸ y.2)
              · exact hw₂ (h ▸ hv)
            simpa [L, hc1, hc2, hv, y.2, hG] using hy
          · intro w hw
            by_cases hc1 : (v = u₁ ∧ w = w₁) ∨ (v = w₁ ∧ w = u₁)
            · rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
              · rw [hL_u1_w1] at hw
                have hy2 : x₂ = y := hyu x₂ hw
                rw [← hy2] at hG
                exact (hadj12 hG).elim
              · exact (hw₁ hv).elim
            · by_cases hc2 : (v = u₂ ∧ w = w₂) ∨ (v = w₂ ∧ w = u₂)
              · rcases hc2 with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
                · rw [hL_u2_w2] at hw
                  have hy1 : x₁ = y := hyu x₁ (by dsimp only; rwa [hLHsym])
                  rw [← hy1] at hG
                  exact (hadj12 hG.symm).elim
                · exact (hw₂ hv).elim
              · by_cases hwT : w ∈ T
                · by_cases hadj : G.Adj v w
                  · simp only [L, if_neg hc1, if_neg hc2, dif_pos hv, dif_pos hwT, if_pos hadj] at hw
                    exact congrArg Subtype.val (hyu ⟨w, hwT⟩ hw)
                  · simp [L, hc1, hc2, hv, hwT, hadj] at hw
                · simp [L, hc1, hc2, hv, hwT] at hw
        · have hv1 : v = u₁ := congrArg Subtype.val h1
          rw [hv1]
          rw [h1] at hy
          refine ⟨w₁, by dsimp only; rwa [hL_u1_w1], fun w hw => ?_⟩
          by_cases hc1 : (u₁ = u₁ ∧ w = w₁) ∨ (u₁ = w₁ ∧ w = u₁)
          · rcases hc1 with ⟨_, rfl⟩ | ⟨h, _⟩
            · rfl
            · exact (hw₁ (h ▸ hu₁)).elim
          · by_cases hc2 : (u₁ = u₂ ∧ w = w₂) ∨ (u₁ = w₂ ∧ w = u₂)
            · rcases hc2 with ⟨h, _⟩ | ⟨h, _⟩
              · exact (hune h).elim
              · exact (hw₂ (h ▸ hu₁)).elim
            · by_cases hwT : w ∈ T
              · by_cases hadj : G.Adj u₁ w
                · dsimp only [L] at hw
                  rw [if_neg hc1, if_neg hc2, dif_pos hu₁, dif_pos hwT, if_pos hadj] at hw
                  have hyeq : (⟨w, hwT⟩ : W) = x₂ := hyu ⟨w, hwT⟩ (by dsimp only; rwa [h1])
                  have hw_u2 : w = u₂ := congrArg Subtype.val hyeq
                  exact (hadj12 (hw_u2 ▸ hadj)).elim
                · dsimp only [L] at hw
                  rw [if_neg hc1, if_neg hc2, dif_pos hu₁, dif_pos hwT, if_neg hadj] at hw
                  simp at hw
              · dsimp only [L] at hw
                rw [if_neg hc1, if_neg hc2, dif_pos hu₁, dif_neg hwT] at hw
                simp at hw
        · have hv2 : v = u₂ := congrArg Subtype.val h2
          rw [hv2]
          rw [h2] at hy
          refine ⟨w₂, by dsimp only; rw [hL_u2_w2]; dsimp only [C]; rwa [hLHsym], fun w hw => ?_⟩
          by_cases hc1 : (u₂ = u₁ ∧ w = w₁) ∨ (u₂ = w₁ ∧ w = u₁)
          · rcases hc1 with ⟨h, _⟩ | ⟨h, _⟩
            · exact (hune h.symm).elim
            · exact (hw₁ (h ▸ hu₂)).elim
          · by_cases hc2 : (u₂ = u₂ ∧ w = w₂) ∨ (u₂ = w₂ ∧ w = u₂)
            · rcases hc2 with ⟨_, rfl⟩ | ⟨h, _⟩
              · rfl
              · exact (hw₂ (h ▸ hu₂)).elim
            · by_cases hwT : w ∈ T
              · by_cases hadj : G.Adj u₂ w
                · dsimp only [L] at hw
                  rw [if_neg hc1, if_neg hc2, dif_pos hu₂, dif_pos hwT, if_pos hadj] at hw
                  have hyeq : (⟨w, hwT⟩ : W) = x₁ := hyu ⟨w, hwT⟩ (by dsimp only; rwa [h2])
                  have hw_u1 : w = u₁ := congrArg Subtype.val hyeq
                  exact (hadj12 (hw_u1 ▸ hadj).symm).elim
                · dsimp only [L] at hw
                  rw [if_neg hc1, if_neg hc2, dif_pos hu₂, dif_pos hwT, if_neg hadj] at hw
                  simp at hw
              · dsimp only [L] at hw
                rw [if_neg hc1, if_neg hc2, dif_pos hu₂, dif_neg hwT] at hw
                simp at hw

end OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H2

theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2.H2 := by
  classical
  intro V _ _ G _ hcub hbr ih hcut_ex
  let P (k : ℕ) : Prop :=
    ∃ S : Finset V, 1 < S.card ∧ S.card + 1 < Fintype.card V ∧
      (OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H2.cutEdges G S).card = k
  have hPex : ∃ k : ℕ, P k := by
    rcases hcut_ex with ⟨S, h1, h2, h3⟩
    exact ⟨_, S, h1, h2, rfl⟩
  obtain ⟨S, hS1, hS2, hSk⟩ := Nat.find_spec hPex
  set k := Nat.find hPex with hk_def
  have hk_le3 : k ≤ 3 := by
    rcases hcut_ex with ⟨S₀, h1, h2, h3⟩
    exact (Nat.find_min' hPex ⟨S₀, h1, h2, rfl⟩).trans h3
  have hk_min : ∀ U : Finset V, 1 < U.card → U.card + 1 < Fintype.card V →
      k ≤ (OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H2.cutEdges G U).card := by
    intro U hU1 hU2
    exact Nat.find_min' hPex ⟨U, hU1, hU2, rfl⟩
  have hk_ne1 : k ≠ 1 := by
    rw [← hSk]
    exact OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H2.cutEdges_ne_one hbr S
  refine ⟨S, hS1, hS2, hSk.trans_le hk_le3, ?_⟩
  have hshore : ∀ T : Finset V, 1 < T.card → T.card + 1 < Fintype.card V →
      (OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H2.cutEdges G T).card = k →
      ∃ L : V → V → Finset (Fin 6),
        OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H2.IsShoreLabel G T L := by
    intro T hT1 hT2 hTk
    have hk_cases : k = 0 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with h0 | h2 | h3
    · rw [h0] at hTk
      exact OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H2.shore_of_cut_zero
        hcub hbr ih (by omega) hTk
    · rw [h2] at hTk
      exact OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H2.shore_of_cut_two
        hcub hbr ih T.card T rfl hT1 hT2 hTk
    · rw [h3] at hTk
      rw [h3] at hk_min
      exact OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H2.shore_of_min_cut_three
        hcub hbr ih hk_min hT1 hT2 hTk
  intro b
  cases b with
  | true =>
    obtain ⟨L, hL⟩ := hshore S hS1 hS2 hSk
    refine ⟨L, hL.1, ?_, ?_, ?_⟩
    · intro v w hv; exact hL.2.1 v w (by simpa using hv)
    · intro v w hv; exact hL.2.2.1 v w (by simpa using hv)
    · intro v hv; exact hL.2.2.2 v (by simpa using hv)
  | false =>
    have hc := OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H2.card_compl_bounds hS1 hS2
    have hck : (OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H2.cutEdges G Sᶜ).card = k := by
      rw [OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H2.cutEdges_compl_card, hSk]
    obtain ⟨L, hL⟩ := hshore Sᶜ hc.1 hc.2 hck
    refine ⟨L, hL.1, ?_, ?_, ?_⟩
    · intro v w hv; exact hL.2.1 v w (by simpa using hv)
    · intro v w hv; exact hL.2.2.1 v w (by simpa using hv)
    · intro v hv; exact hL.2.2.2 v (by simpa using hv)
