import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1

-- Credit: @AvPrince26
-- Original Hall proof by @muhuuh. Fiber counts and induced-graph edge bound by @scsa007316.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/Erdos743.erdos_743.variants.bounded_degree.R3.H2.lean#L24-L148 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/Erdos743.erdos_743.variants.bounded_degree.R3.H2.lean#L150-L191 (via LTS Wiki)

open Finset SimpleGraph
open scoped Classical

/-- A pairwise sufficient condition for assigning distinct incident edges.
If some vertex of U has too little slack for the outgoing-edge argument,
each vertex of the complement carries at least half the size of the
complement minus one half. This pays for all edges missed by U.
The additive constant 3 is best possible: with 4, a single request at
the isolated vertex of a three-vertex one-edge graph would be allowed. -/
lemma OMA.incident_hall {V ι : Type} [Fintype V] [DecidableEq V]
    (J : Finset ι) (A : Finset V) (L : SimpleGraph V) [DecidableRel L.Adj] (x : ι → V)
    (hA : ∀ u v, L.Adj u v → u ∈ A) (hx : ∀ j ∈ J, x j ∈ A)
    (hpair : ∀ v ∈ A, ∀ w ∈ A, #A + #{j ∈ J | x j = v} ≤
      L.degree v + 2 * #{j ∈ J | x j = w} + 3)
    (ht : #J ≤ #L.edgeFinset) (S : Finset ι) (hS : S ⊆ J) :
    #S ≤ #(L.edgeFinset.filter (fun e => ∃ v ∈ S.image x, v ∈ e)) := by
  let U := S.image x
  let r := fun v => #{j ∈ J | x j = v}
  have sub : U ⊆ A := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    exact hx j (hS hj)
  have size : #S ≤ #(J.filter (fun j => x j ∈ U)) :=
    card_le_card fun j hj => mem_filter.mpr ⟨hS hj, mem_image_of_mem x hj⟩
  by_cases small : ∀ v ∈ U, r v + (#U - 1) ≤ L.degree v
  · let B := fun v => (L.neighborFinset v \ U).image (fun w => s(v,w))
    have disj : (U : Set V).PairwiseDisjoint B := by
      intro v _ v' hv' hne
      refine Finset.disjoint_left.mpr ?_
      intro e he he'
      obtain ⟨w, hw, rfl⟩ := mem_image.mp he
      obtain ⟨z, _, hz⟩ := mem_image.mp he'
      rcases Sym2.eq_iff.mp hz with ⟨h, _⟩ | ⟨h, _⟩
      · exact hne h.symm
      · exact (mem_sdiff.mp hw).2 (h ▸ mem_coe.mp hv')
    calc
      #S ≤ ∑ v ∈ U, r v := by
        unfold r
        rw [sum_card_fiberwise_eq_card_filter]
        exact size
      _ ≤ ∑ v ∈ U, #(B v) := by
        refine sum_le_sum fun v hv => ?_
        have hin : L.neighborFinset v ∩ U ⊆ U.erase v := by
          intro w hw
          obtain ⟨hw, hu⟩ := mem_inter.mp hw
          rw [mem_neighborFinset] at hw
          exact mem_erase.mpr ⟨hw.ne.symm, hu⟩
        have h := card_le_card hin
        rw [card_erase_of_mem hv] at h
        have hs := card_sdiff_add_card_inter (L.neighborFinset v) U
        rw [card_neighborFinset_eq_degree] at hs
        have hd := small v hv
        unfold B
        rw [card_image_of_injective _ (fun _ _ he => Sym2.congr_right.mp he)]
        omega
      _ = #(U.biUnion B) := (card_biUnion disj).symm
      _ ≤ _ := by
        refine card_le_card fun e he => ?_
        obtain ⟨v, hv, he⟩ := mem_biUnion.mp he
        obtain ⟨w, hw, rfl⟩ := mem_image.mp he
        rw [mem_sdiff, mem_neighborFinset] at hw
        rw [mem_filter, mem_edgeFinset, mem_edgeSet]
        exact ⟨hw.1, v, hv, Sym2.mem_mk_left v w⟩
  · push Not at small
    obtain ⟨v, hv, hbad⟩ := small
    let W := A \ U
    have hu : 0 < #U := card_pos.mpr ⟨v,hv⟩
    have hw : #W = #A - #U := card_sdiff_of_subset sub
    have lower : ∀ w ∈ W, #W - 1 ≤ 2 * r w := by
      intro w h
      have hp := hpair v (sub hv) w (mem_sdiff.mp h).1
      unfold r at hbad ⊢
      omega
    have pay : (#W).choose 2 ≤ #(J.filter (fun j => x j ∉ U)) := by
      have h := card_nsmul_le_sum W (fun w => 2 * r w) (#W - 1) lower
      unfold r at h
      rw [smul_eq_mul, ← mul_sum, sum_card_fiberwise_eq_card_filter] at h
      have hm : #(J.filter (fun j => x j ∈ W)) ≤ #(J.filter (fun j => x j ∉ U)) := by
        refine card_le_card fun j hj => ?_
        exact mem_filter.mpr ⟨(mem_filter.mp hj).1, (mem_sdiff.mp (mem_filter.mp hj).2).2⟩
      rw [Nat.choose_two_right]
      omega
    have miss : #(L.edgeFinset.filter (fun e => ¬ ∃ v ∈ U, v ∈ e)) ≤ (#W).choose 2 := by
      have hbound := (L.induce (W : Set V)).card_edgeFinset_le_card_choose_two
      have hcard : Fintype.card (W : Set V) = #W := by simp
      rw [← L.card_filter_edgeFinset_toFinset_subset W, hcard] at hbound
      refine le_trans (card_le_card ?_) hbound
      intro e he
      obtain ⟨he,hmiss⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨he, fun w hw' => ?_⟩
      have hwe := Sym2.mem_toFinset.mp hw'
      refine mem_sdiff.mpr ⟨?_, fun h => hmiss ⟨w,h,hwe⟩⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : L.Adj a b := mem_edgeFinset.mp he
        rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · exact hA _ _ hab
        · exact hA _ _ hab.symm
    have splitJ := card_filter_add_card_filter_not (s := J) (fun j => x j ∈ U)
    have splitE := card_filter_add_card_filter_not (s := L.edgeFinset) (fun e => ∃ v ∈ U, v ∈ e)
    change #S ≤ #(L.edgeFinset.filter (fun e => ∃ v ∈ U, v ∈ e))
    omega

/-- Assign distinct edges under the pairwise load condition, allowing
arbitrary index types and finite simple graphs. -/
lemma OMA.assign_incident {V ι : Type} [Fintype V] [DecidableEq V]
    (J : Finset ι) (A : Finset V) (L : SimpleGraph V) [DecidableRel L.Adj] (x : ι → V)
    (hA : ∀ u v, L.Adj u v → u ∈ A) (hx : ∀ j ∈ J, x j ∈ A)
    (pair : ∀ v ∈ A, ∀ w ∈ A, #A + #{j ∈ J | x j = v} ≤
      L.degree v + 2 * #{j ∈ J | x j = w} + 3)
    (ht : #J ≤ #L.edgeFinset) :
    ∃ y : ι → V, (∀ j ∈ J, L.Adj (x j) (y j)) ∧ Set.InjOn (fun j => s(x j, y j)) J := by
  let t : J → Finset (Sym2 V) := fun j => L.edgeFinset.filter (fun e => x j ∈ e)
  have hall : ∀ s : Finset J, #s ≤ #(s.biUnion t) := by
    intro s
    have h := OMA.incident_hall J A L x hA hx pair ht (s.map (Function.Embedding.subtype _))
      (by
        intro j hj
        obtain ⟨k, _, rfl⟩ := mem_map.mp hj
        exact k.2)
    rw [card_map] at h
    refine h.trans (card_le_card fun e he => ?_)
    rw [mem_filter] at he
    obtain ⟨he, v, hv, hve⟩ := he
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hj
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨he,hve⟩⟩
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  have mem : ∀ j : J, x j ∈ f j := fun j => (mem_filter.mp (hf j)).2
  let y : ι → V := fun j => if h : j ∈ J then Sym2.Mem.other (mem ⟨j,h⟩) else x j
  have hy : ∀ j (h : j ∈ J), s(x j, y j) = f ⟨j,h⟩ := by
    intro j h
    simp only [y, dif_pos h]
    exact Sym2.other_spec (mem ⟨j,h⟩)
  refine ⟨y, fun j hj => ?_, fun j hj k hk heq => ?_⟩
  · have h := mem_edgeFinset.mp (mem_filter.mp (hf ⟨j,hj⟩)).1
    rw [← hy j hj, mem_edgeSet] at h
    exact h
  · exact congrArg Subtype.val (inj ((hy j hj).symm.trans (heq.trans (hy k hk))))

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1.H2 := by
  intro n ι J A L x hA hdeg hx hload ht
  refine OMA.assign_incident J A L x hA hx ?_ ht
  intro v hv w hw
  have hd := hdeg v hv
  have hi := (hload v hv).2
  have lo := (hload w hw).1
  omega

