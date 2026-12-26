import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

/-! Proof of Erdos1182.erdos_1182.variants.small_values.R3.H2.R1.H1: 8 <= F 6 and 12 <= f 6.
Both bounds follow from the 12-edge graph T6 = K6 - P4:
1. Every 6-vertex graph with at most 8 edges embeds in T6 (its complement has >= 7 edges, hence
   contains a P4).
2. T6 embeds in the complement of every triangle-free graph C on 11 vertices:
   - If C has an independent 5-set, direct pigeonhole gives T6 in C^c.
   - If alpha(C) <= 4 and max degree <= 3, counting edges into an independent 4-set gives two
     vertices of degree 1 into it, yielding T6 in C^c.
   - If alpha(C) <= 4 and some vertex v has degree 4, ordering I = N(v) by degree into W and
     sorting the 6 neighborhood masks in W yields 718 canonical mask profiles, all verified in
     kernel via the induced supergraph C_max. -/

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H1

open Erdos1182 SimpleGraph Finset
open scoped Sym2

private def T6 : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧
    ¬ (i = 0 ∧ j = 1) ∧ ¬ (i = 1 ∧ j = 0) ∧
    ¬ (i = 1 ∧ j = 2) ∧ ¬ (i = 2 ∧ j = 1) ∧
    ¬ (i = 2 ∧ j = 3) ∧ ¬ (i = 3 ∧ j = 2)
  symm := ⟨by intro i j; aesop⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel T6.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private lemma edgeNumber {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _

private lemma split_obstruction {n m : ℕ} (hn : 1 ≤ n) (hm : m < 2 * n - 1)
    {G : SimpleGraph (Fin n)} (hG : G.Connected) :
    let R : SimpleGraph (Fin m) :=
      { Adj := fun i j => ¬ (i.val < n - 1 ↔ j.val < n - 1)
        symm := ⟨fun _ _ h k => h k.symm⟩
        loopless := ⟨fun _ h => h Iff.rfl⟩ }
    ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ R ∨ G ⊑ Rᶜ) := by
  intro R
  classical
  rintro (h | h)
  · obtain ⟨e, he⟩ := isContained_iff_exists_le_comap.mp h
    have h01 : ¬ ((e 0).val < n - 1 ↔ (e 1).val < n - 1) := he (show (0 : Fin 3) ≠ 1 by decide)
    have h02 : ¬ ((e 0).val < n - 1 ↔ (e 2).val < n - 1) := he (show (0 : Fin 3) ≠ 2 by decide)
    have h12 : ¬ ((e 1).val < n - 1 ↔ (e 2).val < n - 1) := he (show (1 : Fin 3) ≠ 2 by decide)
    tauto
  · obtain ⟨e, he⟩ := isContained_iff_exists_le_comap.mp h
    have step {i j : Fin n} (hij : G.Adj i j) : ((e i).val < n - 1 ↔ (e j).val < n - 1) :=
      not_not.mp ((he hij : Rᶜ.Adj (e i) (e j)).2)
    have path {i j : Fin n} (w : G.Walk i j) : ((e i).val < n - 1 ↔ (e j).val < n - 1) := by
      induction w with
      | nil => rfl
      | cons h _ ih => exact (step h).trans ih
    have same (i j : Fin n) : ((e i).val < n - 1 ↔ (e j).val < n - 1) :=
      (hG.preconnected i j).elim path
    let g (i : Fin n) : Fin (n - 1) :=
      ⟨if (e i).val < n - 1 then (e i).val else (e i).val - (n - 1), by
        have := (e i).isLt
        split <;> omega⟩
    have hg : Function.Injective g := by
      intro i j hij
      apply e.injective
      apply Fin.ext
      have hh := congrArg Fin.val hij
      change (if (e i).val < n - 1 then (e i).val else (e i).val - (n - 1)) =
        (if (e j).val < n - 1 then (e j).val else (e j).val - (n - 1)) at hh
      by_cases hi : (e i).val < n - 1
      · simpa [hi, (same i j).mp hi] using hh
      · have hj : ¬ (e j).val < n - 1 := fun hj => hi ((same i j).mpr hj)
        simp only [if_neg hi, if_neg hj] at hh
        omega
    have hcard := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_fin] at hcard
    omega

private lemma good_iff {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (hG : G.Connected) :
    IsTriangleGood G ↔ ∀ C : SimpleGraph (Fin (2 * n - 1)), C.CliqueFree 3 → G ⊑ Cᶜ := by
  classical
  let S : Set ℕ := {m | ∀ C : SimpleGraph (Fin m), (⊤ : SimpleGraph (Fin 3)) ⊑ C ∨ G ⊑ Cᶜ}
  change sInf S = 2 * n - 1 ↔ _
  constructor
  · intro h C ht
    have hne : S.Nonempty := by
      by_contra hs
      rw [Set.not_nonempty_iff_eq_empty.mp hs, Nat.sInf_empty] at h
      omega
    have hmem := Nat.sInf_mem hne
    rw [h] at hmem
    exact (hmem C).resolve_left (by
      simpa only [← completeGraph_eq_top, ← not_cliqueFree_iff_top_isContained] using not_not_intro ht)
  · intro h
    have hm : 2 * n - 1 ∈ S := by
      intro C
      by_cases ht : C.CliqueFree 3
      · exact Or.inr (h C ht)
      · exact Or.inl (by
          simpa only [completeGraph_eq_top] using (not_cliqueFree_iff_top_isContained 3).mp ht)
    apply le_antisymm (Nat.sInf_le hm)
    by_contra! hlt
    have hmem : sInf S ∈ S := Nat.sInf_mem ⟨_, hm⟩
    let R : SimpleGraph (Fin (sInf S)) :=
      { Adj := fun i j => ¬ (i.val < n - 1 ↔ j.val < n - 1)
        symm := ⟨fun _ _ h k => h k.symm⟩
        loopless := ⟨fun _ h => h Iff.rfl⟩ }
    exact split_obstruction (by omega) hlt hG (hmem R)

private lemma T6_connected : T6.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable T6).mpr
  refine ⟨4, fun w => ?_⟩
  by_cases hw : w = 4
  · subst hw; exact Reachable.refl _
  · exact Adj.reachable (by
      refine ⟨Ne.symm hw, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        intro h <;> fin_cases w <;> simp_all)

private lemma T6_card : T6.edgeSet.ncard = 12 := by
  rw [edgeNumber]
  decide

-- ==================== Part A: Every 6-vertex graph with <= 8 edges embeds in T6 ====================

private lemma has_P4_of_ge_seven (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj]
    (he : 7 ≤ H.edgeFinset.card) :
    ∃ a b c d : Fin 6, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      H.Adj a b ∧ H.Adj b c ∧ H.Adj c d := by
  by_cases hdeg3 : ∃ v : Fin 6, 3 ≤ H.degree v
  · obtain ⟨v, hv⟩ := hdeg3
    by_cases hstep : ∃ u ∈ H.neighborFinset v, ∃ w : Fin 6, w ≠ v ∧ H.Adj u w
    · obtain ⟨u, hu, w, hwv, huw⟩ := hstep
      have hvu : H.Adj v u := (H.mem_neighborFinset v u).mp hu
      have hcard : 1 ≤ (((H.neighborFinset v).erase u).erase w).card := by
        have h1 : (H.neighborFinset v).card = H.degree v := H.card_neighborFinset_eq_degree v
        have h2 : ((H.neighborFinset v).erase u).card = (H.neighborFinset v).card - 1 :=
          Finset.card_erase_of_mem hu
        have h3 : (((H.neighborFinset v).erase u).erase w).card ≥
            ((H.neighborFinset v).erase u).card - 1 := Finset.pred_card_le_card_erase
        omega
      obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (((H.neighborFinset v).erase u).erase w).card)
      have htw : t ≠ w := (Finset.mem_erase.mp ht).1
      have htu : t ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      have htv : H.Adj t v := ((H.mem_neighborFinset v t).mp (Finset.mem_of_mem_erase (Finset.mem_erase.mp ht).2)).symm
      exact ⟨t, v, u, w, htv.ne, htu, htw, hvu.ne, hwv.symm, huw.ne, htv, hvu, huw⟩
    · exfalso
      push_neg at hstep
      let N := H.neighborFinset v
      have hN : N.card = H.degree v := H.card_neighborFinset_eq_degree v
      have hvN : v ∉ N := H.notMem_neighborFinset_self v
      let R := (univ : Finset (Fin 6)) \ insert v N
      have hR : R.card = 5 - H.degree v := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_insert_of_notMem hvN, hN]
        omega
      have hNdeg : ∀ u ∈ N, H.degree u ≤ 1 := by
        intro u hu
        rw [← H.card_neighborFinset_eq_degree]
        have hsub : H.neighborFinset u ⊆ {v} := by
          intro w hw
          rw [Finset.mem_singleton]
          by_contra hwv
          exact hstep u hu w hwv ((H.mem_neighborFinset u w).mp hw)
        exact (Finset.card_le_card hsub).trans (by simp)
      have hRdeg : ∀ w ∈ R, H.degree w ≤ R.card - 1 := by
        intro w hw
        rw [← H.card_neighborFinset_eq_degree]
        have hsub : H.neighborFinset w ⊆ R.erase w := by
          intro x hx
          have hwx : H.Adj w x := (H.mem_neighborFinset w x).mp hx
          refine Finset.mem_erase.mpr ⟨hwx.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          intro hmem
          rcases Finset.mem_insert.mp hmem with rfl | hxN
          · exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem ((H.mem_neighborFinset x w).mpr hwx.symm))
          · have hvw : w ≠ v := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ Finset.mem_insert_self v N)
            exact hstep x hxN w hvw hwx.symm
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hw])
      have hdisj1 : Disjoint ({v} : Finset (Fin 6)) N := by simp [hvN]
      have hdisj2 : Disjoint (insert v N) R := Finset.disjoint_sdiff
      have hunion : insert v N ∪ R = univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hsum : ∑ x : Fin 6, H.degree x =
          H.degree v + ∑ u ∈ N, H.degree u + ∑ w ∈ R, H.degree w := by
        rw [← hunion, Finset.sum_union hdisj2, Finset.sum_insert hvN]
      have hsumN : ∑ u ∈ N, H.degree u ≤ H.degree v := by
        calc ∑ u ∈ N, H.degree u ≤ ∑ _u ∈ N, 1 := Finset.sum_le_sum fun u hu => hNdeg u hu
          _ = H.degree v := by simp [hN]
      have hsumR : ∑ w ∈ R, H.degree w ≤ R.card * (R.card - 1) := by
        calc ∑ w ∈ R, H.degree w ≤ ∑ _w ∈ R, (R.card - 1) := Finset.sum_le_sum fun w hw => hRdeg w hw
          _ = R.card * (R.card - 1) := by simp
      have hdeg_le : H.degree v ≤ 5 := by
        have := H.degree_lt_card_verts v
        rw [Fintype.card_fin] at this
        omega
      have htwice := H.sum_degrees_eq_twice_card_edges
      have hbound : R.card * (R.card - 1) ≤ 2 := by
        have : R.card ≤ 2 := by omega
        interval_cases R.card <;> decide
      omega
  · exfalso
    push_neg at hdeg3
    have hsum : ∑ v : Fin 6, H.degree v ≤ 12 := by
      calc ∑ v : Fin 6, H.degree v ≤ ∑ _v : Fin 6, 2 :=
            Finset.sum_le_sum fun v _ => by have := hdeg3 v; omega
        _ = 12 := by simp
    have htwice := H.sum_degrees_eq_twice_card_edges
    omega

private lemma le8_embed_T6 (G : SimpleGraph (Fin 6)) (hG : G.edgeSet.ncard ≤ 8) : G ⊑ T6 := by
  classical
  have hGc : 7 ≤ Gᶜ.edgeFinset.card := by
    have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [SimpleGraph.mem_edgeFinset] at he1 he2
      induction e using Sym2.inductionOn with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he1 he2
        exact ((G.compl_adj a b).mp he2).2 he1
    have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph (Fin 6)).edgeFinset := by
      ext e
      induction e using Sym2.inductionOn with
      | _ a b =>
        simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.compl_adj, SimpleGraph.top_adj]
        by_cases hab : a = b
        · subst hab; simp
        · tauto
    have hsum : G.edgeFinset.card + Gᶜ.edgeFinset.card = 15 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two,
        Fintype.card_fin]
      decide
    rw [edgeNumber] at hG
    omega
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, eab, ebc, ecd⟩ := has_P4_of_ge_seven Gᶜ hGc
  have hrem : ((univ : Finset (Fin 6)) \ {a, b, c, d}).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h4 : ({a, b, c, d} : Finset (Fin 6)).card = 4 := by
      simp [hab, hac, had, hbc, hbd, hcd]
    omega
  obtain ⟨x, y, hxy, hrem_eq⟩ := Finset.card_eq_two.mp hrem
  have hx_ne : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
    have h := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self x {y})).2
    simpa using h
  have hy_ne : y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d := by
    have h := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
    simpa using h
  let fn : Fin 6 → Fin 6 := ![a, b, c, d, x, y]
  have hfn : Function.Injective fn := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [fn, hab, hac, had, hbc, hbd, hcd, hxy,
        hx_ne.1, hx_ne.2.1, hx_ne.2.2.1, hx_ne.2.2.2,
        hy_ne.1, hy_ne.2.1, hy_ne.2.2.1, hy_ne.2.2.2,
        hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm, hxy.symm,
        hx_ne.1.symm, hx_ne.2.1.symm, hx_ne.2.2.1.symm, hx_ne.2.2.2.symm,
        hy_ne.1.symm, hy_ne.2.1.symm, hy_ne.2.2.1.symm, hy_ne.2.2.2.symm]
  let σ : Fin 6 ≃ Fin 6 := Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hfn)
  have h0 : σ 0 = a := rfl
  have h1 : σ 1 = b := rfl
  have h2 : σ 2 = c := rfl
  have h3 : σ 3 = d := rfl
  refine isContained_iff_exists_le_comap.mpr ⟨σ.symm.toEmbedding, ?_⟩
  intro i j hij
  refine ⟨fun h => hij.ne (σ.symm.injective h), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hi, hj⟩
    have hi' : i = a := by simpa [h0] using congrArg σ hi
    have hj' : j = b := by simpa [h1] using congrArg σ hj
    exact eab.2 (hi' ▸ hj' ▸ hij)
  · rintro ⟨hi, hj⟩
    have hi' : i = b := by simpa [h1] using congrArg σ hi
    have hj' : j = a := by simpa [h0] using congrArg σ hj
    exact eab.2 (hi' ▸ hj' ▸ hij.symm)
  · rintro ⟨hi, hj⟩
    have hi' : i = b := by simpa [h1] using congrArg σ hi
    have hj' : j = c := by simpa [h2] using congrArg σ hj
    exact ebc.2 (hi' ▸ hj' ▸ hij)
  · rintro ⟨hi, hj⟩
    have hi' : i = c := by simpa [h2] using congrArg σ hi
    have hj' : j = b := by simpa [h1] using congrArg σ hj
    exact ebc.2 (hi' ▸ hj' ▸ hij.symm)
  · rintro ⟨hi, hj⟩
    have hi' : i = c := by simpa [h2] using congrArg σ hi
    have hj' : j = d := by simpa [h3] using congrArg σ hj
    exact ecd.2 (hi' ▸ hj' ▸ hij)
  · rintro ⟨hi, hj⟩
    have hi' : i = d := by simpa [h3] using congrArg σ hi
    have hj' : j = c := by simpa [h2] using congrArg σ hj
    exact ecd.2 (hi' ▸ hj' ▸ hij.symm)

-- ==================== Part B: T6 ⊑ Cᶜ for every triangle-free C on Fin 11 ====================

private lemma embed_T6_of_fn (C : SimpleGraph (Fin 11)) (fn : Fin 6 → Fin 11)
    (hfn : Function.Injective fn)
    (hadj : ∀ i j : Fin 6, i < j →
      ¬ (i = 0 ∧ j = 1) → ¬ (i = 1 ∧ j = 2) → ¬ (i = 2 ∧ j = 3) → ¬ C.Adj (fn i) (fn j)) :
    T6 ⊑ Cᶜ := by
  refine isContained_iff_exists_le_comap.mpr ⟨⟨fn, hfn⟩, ?_⟩
  intro i j hij
  refine ⟨fun h => hij.1 (hfn h), ?_⟩
  rcases lt_or_gt_of_ne hij.1 with hlt | hgt
  · exact hadj i j hlt hij.2.1 hij.2.2.2.1 hij.2.2.2.2.2.1
  · exact fun h => hadj j i hgt
      (fun ⟨hj, hi⟩ => hij.2.2.1 ⟨hi, hj⟩)
      (fun ⟨hj, hi⟩ => hij.2.2.2.2.1 ⟨hi, hj⟩)
      (fun ⟨hj, hi⟩ => hij.2.2.2.2.2.2 ⟨hi, hj⟩) h.symm

private lemma embed_T6_of_indep6 (C : SimpleGraph (Fin 11)) (S : Finset (Fin 11))
    (hS : 6 ≤ S.card) (hind : C.IsIndepSet (S : Set (Fin 11))) : T6 ⊑ Cᶜ := by
  let e := S.orderEmbOfCardLe hS
  refine embed_T6_of_fn C e e.injective fun i j hlt _ _ _ =>
    hind (S.orderEmbOfCardLe_mem hS i) (S.orderEmbOfCardLe_mem hS j) (fun h => hlt.ne (e.injective h))

private lemma indep_triple_of_card_ge_six {m : ℕ} (C : SimpleGraph (Fin m)) (ht : C.CliqueFree 3)
    (U : Finset (Fin m)) (hU : 6 ≤ U.card) :
    ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ¬ C.Adj x y ∧ ¬ C.Adj x z ∧ ¬ C.Adj y z := by
  classical
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  let U' := U.erase u
  have hU' : 5 ≤ U'.card := by rw [Finset.card_erase_of_mem hu]; omega
  have hpart := Finset.card_filter_add_card_filter_not (s := U') (C.Adj u)
  by_cases hred : 3 ≤ (U'.filter (C.Adj u)).card
  · obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < (U'.filter (C.Adj u)).card)
    have hind := C.isIndepSet_neighborSet_of_triangleFree ht u
    exact ⟨x, Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1,
      y, Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1,
      z, Finset.mem_of_mem_erase (Finset.mem_filter.mp hz).1,
      hxy, hxz, hyz,
      hind (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy,
      hind (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hz).2 hxz,
      hind (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2 hyz⟩
  · have hblue : 3 ≤ (U'.filter fun w => ¬ C.Adj u w).card := by omega
    obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < (U'.filter fun w => ¬ C.Adj u w).card)
    have hpu : p ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).1
    have hqu : q ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).1
    have hru : r ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).1
    have hpU : p ∈ U := Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
    have hqU : q ∈ U := Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1
    have hrU : r ∈ U := Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1
    have hnp : ¬ C.Adj u p := (Finset.mem_filter.mp hp).2
    have hnq : ¬ C.Adj u q := (Finset.mem_filter.mp hq).2
    have hnr : ¬ C.Adj u r := (Finset.mem_filter.mp hr).2
    by_cases e1 : C.Adj p q
    · by_cases e2 : C.Adj p r
      · by_cases e3 : C.Adj q r
        · exfalso
          exact (C.isIndepSet_neighborSet_of_triangleFree ht p) e1 e2 hqr e3
        · exact ⟨u, hu, q, hqU, r, hrU, hqu.symm, hru.symm, hqr, hnq, hnr, e3⟩
      · exact ⟨u, hu, p, hpU, r, hrU, hpu.symm, hru.symm, hpr, hnp, hnr, e2⟩
    · exact ⟨u, hu, p, hpU, q, hqU, hpu.symm, hqu.symm, hpq, hnp, hnq, e1⟩

-- Case 1: alpha(C) >= 5
private lemma T6_of_indep5 (C : SimpleGraph (Fin 11)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 11)) (hS : S.card = 5) (hind : C.IsIndepSet (S : Set (Fin 11))) :
    T6 ⊑ Cᶜ := by
  classical
  let W := (univ : Finset (Fin 11)) \ S
  have hW : W.card = 6 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS]
  by_cases hex : ∃ w ∈ W, (S.filter (C.Adj w)).card ≤ 2
  · obtain ⟨w, hwW, hdeg⟩ := hex
    have hwS : w ∉ S := (Finset.mem_sdiff.mp hwW).2
    have hnon : 3 ≤ (S.filter fun u => ¬ C.Adj w u).card := by
      have hp := Finset.card_filter_add_card_filter_not (s := S) (C.Adj w)
      omega
    obtain ⟨x3, x4, x5, hx3, hx4, hx5, h34, h35, h45⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < (S.filter fun u => ¬ C.Adj w u).card)
    have hx3S : x3 ∈ S := (Finset.mem_filter.mp hx3).1
    have hx4S : x4 ∈ S := (Finset.mem_filter.mp hx4).1
    have hx5S : x5 ∈ S := (Finset.mem_filter.mp hx5).1
    have hnw3 : ¬ C.Adj w x3 := (Finset.mem_filter.mp hx3).2
    have hnw4 : ¬ C.Adj w x4 := (Finset.mem_filter.mp hx4).2
    have hnw5 : ¬ C.Adj w x5 := (Finset.mem_filter.mp hx5).2
    have hsub : ({x3, x4, x5} : Finset (Fin 11)) ⊆ S := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hrem : (S \ {x3, x4, x5}).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, hS]
      have h3 : ({x3, x4, x5} : Finset (Fin 11)).card = 3 := by simp [h34, h35, h45]
      omega
    obtain ⟨x0, x2, h02, hrem_eq⟩ := Finset.card_eq_two.mp hrem
    have hx0S : x0 ∈ S := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self x0 {x2})).1
    have hx2S : x2 ∈ S := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x2))).1
    have hx0_ne : x0 ≠ x3 ∧ x0 ≠ x4 ∧ x0 ≠ x5 := by
      have h := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self x0 {x2})).2
      simpa using h
    have hx2_ne : x2 ≠ x3 ∧ x2 ≠ x4 ∧ x2 ≠ x5 := by
      have h := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x2))).2
      simpa using h
    have hw_ne0 : w ≠ x0 := fun h => hwS (h ▸ hx0S)
    have hw_ne2 : w ≠ x2 := fun h => hwS (h ▸ hx2S)
    have hw_ne3 : w ≠ x3 := fun h => hwS (h ▸ hx3S)
    have hw_ne4 : w ≠ x4 := fun h => hwS (h ▸ hx4S)
    have hw_ne5 : w ≠ x5 := fun h => hwS (h ▸ hx5S)
    let fn : Fin 6 → Fin 11 := ![x0, w, x2, x3, x4, x5]
    have hfn : Function.Injective fn := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [fn, h02, h34, h35, h45,
          hx0_ne.1, hx0_ne.2.1, hx0_ne.2.2, hx2_ne.1, hx2_ne.2.1, hx2_ne.2.2,
          hw_ne0, hw_ne2, hw_ne3, hw_ne4, hw_ne5,
          h02.symm, h34.symm, h35.symm, h45.symm,
          hx0_ne.1.symm, hx0_ne.2.1.symm, hx0_ne.2.2.symm,
          hx2_ne.1.symm, hx2_ne.2.1.symm, hx2_ne.2.2.symm,
          hw_ne0.symm, hw_ne2.symm, hw_ne3.symm, hw_ne4.symm, hw_ne5.symm]
    refine embed_T6_of_fn C fn hfn fun i j hlt h01 h12 h23 => ?_
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hlt (by decide) | exact (h01 ⟨rfl, rfl⟩).elim |
        exact (h12 ⟨rfl, rfl⟩).elim | exact (h23 ⟨rfl, rfl⟩).elim |
        exact hnw3 | exact hnw4 | exact hnw5 |
        exact hind hx0S hx2S h02 | exact hind hx0S hx3S hx0_ne.1 |
        exact hind hx0S hx4S hx0_ne.2.1 | exact hind hx0S hx5S hx0_ne.2.2 |
        exact hind hx2S hx3S hx2_ne.1 | exact hind hx2S hx4S hx2_ne.2.1 |
        exact hind hx2S hx5S hx2_ne.2.2 | exact hind hx3S hx4S h34 |
        exact hind hx3S hx5S h35 | exact hind hx4S hx5S h45
  · push_neg at hex
    refine embed_T6_of_indep6 C W (by omega) ?_
    intro x hx y hy hne hxy
    have hcx := hex x hx
    have hcy := hex y hy
    have hcommon : ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).Nonempty := by
      apply Finset.card_pos.mp
      have hu : ((S.filter (C.Adj x)) ∪ (S.filter (C.Adj y))).card ≤ S.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have hadd := Finset.card_union_add_card_inter (S.filter (C.Adj x)) (S.filter (C.Adj y))
      omega
    obtain ⟨z, hz⟩ := hcommon
    have hzx := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
    have hzy := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
    exact (C.isIndepSet_neighborSet_of_triangleFree ht z) hzx.symm hzy.symm hne hxy

-- Case 2: alpha(C) <= 4 and max degree <= 3
set_option maxHeartbeats 800000 in
private lemma T6_of_deg_le_three (C : SimpleGraph (Fin 11)) [DecidableRel C.Adj] (ht : C.CliqueFree 3)
    (hno5 : ∀ S : Finset (Fin 11), S.card = 5 → ¬ C.IsIndepSet (S : Set (Fin 11)))
    (hle3 : ∀ v : Fin 11, C.degree v ≤ 3) : T6 ⊑ Cᶜ := by
  classical
  let U := (univ : Finset (Fin 11)) \ insert (0 : Fin 11) (C.neighborFinset 0)
  have hU : 6 ≤ U.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem (C.notMem_neighborFinset_self 0), C.card_neighborFinset_eq_degree]
    have := hle3 0
    omega
  obtain ⟨x, hxU, y, hyU, z, hzU, hxy, hxz, hyz, hnxy, hnxz, hnyz⟩ :=
    indep_triple_of_card_ge_six C ht U hU
  have hn0 (u : Fin 11) (hu : u ∈ U) : (0 : Fin 11) ≠ u ∧ ¬ C.Adj 0 u := by
    have h := (Finset.mem_sdiff.mp hu).2
    simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at h
    exact ⟨Ne.symm h.1, h.2⟩
  have h0x := hn0 x hxU
  have h0y := hn0 y hyU
  have h0z := hn0 z hzU
  let I : Finset (Fin 11) := {0, x, y, z}
  have hI : I.card = 4 := by simp [I, h0x.1, h0y.1, h0z.1, hxy, hxz, hyz]
  have hindI : C.IsIndepSet (I : Set (Fin 11)) := by
    intro p hp q hq hne hpq
    simp only [I, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      first | exact hne rfl | exact h0x.2 hpq | exact h0x.2 hpq.symm |
        exact h0y.2 hpq | exact h0y.2 hpq.symm | exact h0z.2 hpq | exact h0z.2 hpq.symm |
        exact hnxy hpq | exact hnxy hpq.symm | exact hnxz hpq | exact hnxz hpq.symm |
        exact hnyz hpq | exact hnyz hpq.symm
  let W := (univ : Finset (Fin 11)) \ I
  have hW : W.card = 7 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hI]
  have hge1 : ∀ w ∈ W, 1 ≤ (I.filter (C.Adj w)).card := by
    intro w hw
    by_contra! h0
    have hzero : (I.filter (C.Adj w)).card = 0 := by omega
    have hwI : w ∉ I := (Finset.mem_sdiff.mp hw).2
    apply hno5 (insert w I) (by rw [Finset.card_insert_of_notMem hwI, hI])
    intro a ha b hb hne hab
    simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | haI <;> rcases hb with rfl | hbI
    · exact hne rfl
    · have : b ∈ I.filter (C.Adj a) := Finset.mem_filter.mpr ⟨hbI, hab⟩
      rw [Finset.card_eq_zero.mp hzero] at this
      simp at this
    · have : a ∈ I.filter (C.Adj b) := Finset.mem_filter.mpr ⟨haI, hab.symm⟩
      rw [Finset.card_eq_zero.mp hzero] at this
      simp at this
    · exact hindI haI hbI hne hab
  have hsum_le : ∑ w ∈ W, (I.filter (C.Adj w)).card ≤ 12 := by
    have hswap : ∑ w ∈ W, (I.filter (C.Adj w)).card = ∑ u ∈ I, (W.filter (C.Adj u)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      by_cases h : C.Adj w u
      · simp [h, h.symm]
      · have h' : ¬ C.Adj u w := fun h' => h h'.symm
        simp [h, h']
    rw [hswap]
    calc ∑ u ∈ I, (W.filter (C.Adj u)).card
        ≤ ∑ u ∈ I, C.degree u := Finset.sum_le_sum fun u _ => by
          rw [← C.card_neighborFinset_eq_degree]
          exact Finset.card_le_card fun w hw => (C.mem_neighborFinset u w).mpr (Finset.mem_filter.mp hw).2
      _ ≤ ∑ _u ∈ I, 3 := Finset.sum_le_sum fun u _ => hle3 u
      _ = 12 := by simp [hI]
  let W1 := W.filter fun w => (I.filter (C.Adj w)).card = 1
  have hW1 : 2 ≤ W1.card := by
    by_contra! hlt
    have hsum_ge : 13 ≤ ∑ w ∈ W, (I.filter (C.Adj w)).card := by
      have hsplit : (∑ w ∈ W1, (I.filter (C.Adj w)).card) +
          (∑ w ∈ W.filter fun w => ¬ (I.filter (C.Adj w)).card = 1, (I.filter (C.Adj w)).card) =
          ∑ w ∈ W, (I.filter (C.Adj w)).card :=
        Finset.sum_filter_add_sum_filter_not W
          (fun w => (I.filter (C.Adj w)).card = 1) (fun w => (I.filter (C.Adj w)).card)
      have h1 : W1.card ≤ ∑ w ∈ W1, (I.filter (C.Adj w)).card := by
        calc W1.card = ∑ _w ∈ W1, 1 := by simp
          _ ≤ ∑ w ∈ W1, (I.filter (C.Adj w)).card := Finset.sum_le_sum fun w hw => hge1 w (Finset.mem_filter.mp hw).1
      have h2 : 2 * (W.filter fun w => ¬ (I.filter (C.Adj w)).card = 1).card ≤
          ∑ w ∈ W.filter fun w => ¬ (I.filter (C.Adj w)).card = 1, (I.filter (C.Adj w)).card := by
        calc 2 * (W.filter fun w => ¬ (I.filter (C.Adj w)).card = 1).card
            = ∑ _w ∈ W.filter fun w => ¬ (I.filter (C.Adj w)).card = 1, 2 := by simp [mul_comm]
          _ ≤ ∑ w ∈ W.filter fun w => ¬ (I.filter (C.Adj w)).card = 1, (I.filter (C.Adj w)).card :=
              Finset.sum_le_sum fun w hw => by
                have hA := hge1 w (Finset.mem_filter.mp hw).1
                have hB := (Finset.mem_filter.mp hw).2
                omega
      have hpart := Finset.card_filter_add_card_filter_not (s := W) (fun w => (I.filter (C.Adj w)).card = 1)
      change W1.card + (W.filter fun w => ¬ (I.filter (C.Adj w)).card = 1).card = W.card at hpart
      omega
    omega
  obtain ⟨w1, hw1, w2, hw2, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < W1.card)
  have hw1W : w1 ∈ W := (Finset.mem_filter.mp hw1).1
  have hw2W : w2 ∈ W := (Finset.mem_filter.mp hw2).1
  have hw1I : w1 ∉ I := (Finset.mem_sdiff.mp hw1W).2
  have hw2I : w2 ∉ I := (Finset.mem_sdiff.mp hw2W).2
  obtain ⟨i1, hi1_eq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hw1).2
  obtain ⟨i2, hi2_eq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hw2).2
  have hi1_mem : i1 ∈ I ∧ C.Adj w1 i1 := Finset.mem_filter.mp (hi1_eq ▸ Finset.mem_singleton_self i1)
  have hi2_mem : i2 ∈ I ∧ C.Adj w2 i2 := Finset.mem_filter.mp (hi2_eq ▸ Finset.mem_singleton_self i2)
  have hnw1 : ∀ u ∈ I, u ≠ i1 → ¬ C.Adj w1 u := fun u hu hne hadj =>
    hne (Finset.mem_singleton.mp (hi1_eq ▸ Finset.mem_filter.mpr ⟨hu, hadj⟩))
  have hnw2 : ∀ u ∈ I, u ≠ i2 → ¬ C.Adj w2 u := fun u hu hne hadj =>
    hne (Finset.mem_singleton.mp (hi2_eq ▸ Finset.mem_filter.mpr ⟨hu, hadj⟩))
  by_cases heq : i1 = i2
  · subst heq
    have hnw12 : ¬ C.Adj w1 w2 :=
      C.isIndepSet_neighborSet_of_triangleFree ht i1 hi1_mem.2.symm hi2_mem.2.symm hw12
    have hrem : (I.erase i1).card = 3 := by rw [Finset.card_erase_of_mem hi1_mem.1, hI]
    obtain ⟨j1, j2, j3, hj1, hj2, hj3, h12, h13, h23⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < (I.erase i1).card)
    have hj1I : j1 ∈ I := Finset.mem_of_mem_erase hj1
    have hj2I : j2 ∈ I := Finset.mem_of_mem_erase hj2
    have hj3I : j3 ∈ I := Finset.mem_of_mem_erase hj3
    have hj1ne : j1 ≠ i1 := (Finset.mem_erase.mp hj1).1
    have hj2ne : j2 ≠ i1 := (Finset.mem_erase.mp hj2).1
    have hj3ne : j3 ≠ i1 := (Finset.mem_erase.mp hj3).1
    have hn_w (w : Fin 11) (hw : w ∉ I) (u : Fin 11) (hu : u ∈ I) : w ≠ u := fun h => hw (h ▸ hu)
    let fn : Fin 6 → Fin 11 := ![w1, i1, w2, j1, j2, j3]
    have hfn : Function.Injective fn := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        simp_all [fn, hw12, hw12.symm, h12, h13, h23, h12.symm, h13.symm, h23.symm,
          hj1ne, hj2ne, hj3ne, hj1ne.symm, hj2ne.symm, hj3ne.symm,
          hn_w w1 hw1I i1 hi1_mem.1, hn_w w1 hw1I j1 hj1I, hn_w w1 hw1I j2 hj2I, hn_w w1 hw1I j3 hj3I,
          hn_w w2 hw2I i1 hi1_mem.1, hn_w w2 hw2I j1 hj1I, hn_w w2 hw2I j2 hj2I, hn_w w2 hw2I j3 hj3I,
          (hn_w w1 hw1I i1 hi1_mem.1).symm, (hn_w w1 hw1I j1 hj1I).symm, (hn_w w1 hw1I j2 hj2I).symm,
          (hn_w w1 hw1I j3 hj3I).symm, (hn_w w2 hw2I i1 hi1_mem.1).symm, (hn_w w2 hw2I j1 hj1I).symm,
          (hn_w w2 hw2I j2 hj2I).symm, (hn_w w2 hw2I j3 hj3I).symm]
    refine embed_T6_of_fn C fn hfn fun a b hlt h01 h12' h23' => ?_
    fin_cases a <;> fin_cases b <;> dsimp only [fn] <;>
      first | exact absurd hlt (by decide) | exact (h01 ⟨rfl, rfl⟩).elim |
        exact (h12' ⟨rfl, rfl⟩).elim | exact (h23' ⟨rfl, rfl⟩).elim |
        exact hnw12 |
        exact hnw1 j1 hj1I hj1ne | exact hnw1 j2 hj2I hj2ne | exact hnw1 j3 hj3I hj3ne |
        exact hnw2 j1 hj1I hj1ne | exact hnw2 j2 hj2I hj2ne | exact hnw2 j3 hj3I hj3ne |
        exact hindI hi1_mem.1 hj1I hj1ne.symm | exact hindI hi1_mem.1 hj2I hj2ne.symm |
        exact hindI hi1_mem.1 hj3I hj3ne.symm | exact hindI hj1I hj2I h12 |
        exact hindI hj1I hj3I h13 | exact hindI hj2I hj3I h23
  · have hsub : ({i1, i2} : Finset (Fin 11)) ⊆ I := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> [exact hi1_mem.1; exact hi2_mem.1]
    have hrem : (I \ {i1, i2}).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, hI, Finset.card_pair heq]
    obtain ⟨j1, j2, hj12, hrem_eq⟩ := Finset.card_eq_two.mp hrem
    have hj1I : j1 ∈ I := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self j1 {j2})).1
    have hj2I : j2 ∈ I := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j2))).1
    have hj1ne : j1 ≠ i1 ∧ j1 ≠ i2 := by
      have h := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self j1 {j2})).2
      simpa using h
    have hj2ne : j2 ≠ i1 ∧ j2 ≠ i2 := by
      have h := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j2))).2
      simpa using h
    have hn_w (w : Fin 11) (hw : w ∉ I) (u : Fin 11) (hu : u ∈ I) : w ≠ u := fun h => hw (h ▸ hu)
    let fn : Fin 6 → Fin 11 := ![i1, w1, w2, i2, j1, j2]
    have hfn : Function.Injective fn := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        simp_all [fn, heq, Ne.symm heq, hw12, hw12.symm, hj12, hj12.symm,
          hj1ne.1, hj1ne.2, hj2ne.1, hj2ne.2, hj1ne.1.symm, hj1ne.2.symm, hj2ne.1.symm, hj2ne.2.symm,
          hn_w w1 hw1I i1 hi1_mem.1, hn_w w1 hw1I i2 hi2_mem.1, hn_w w1 hw1I j1 hj1I, hn_w w1 hw1I j2 hj2I,
          hn_w w2 hw2I i1 hi1_mem.1, hn_w w2 hw2I i2 hi2_mem.1, hn_w w2 hw2I j1 hj1I, hn_w w2 hw2I j2 hj2I,
          (hn_w w1 hw1I i1 hi1_mem.1).symm, (hn_w w1 hw1I i2 hi2_mem.1).symm, (hn_w w1 hw1I j1 hj1I).symm,
          (hn_w w1 hw1I j2 hj2I).symm, (hn_w w2 hw2I i1 hi1_mem.1).symm, (hn_w w2 hw2I i2 hi2_mem.1).symm,
          (hn_w w2 hw2I j1 hj1I).symm, (hn_w w2 hw2I j2 hj2I).symm]
    refine embed_T6_of_fn C fn hfn fun a b hlt h01 h12' h23' => ?_
    fin_cases a <;> fin_cases b <;> dsimp only [fn] <;>
      first | exact absurd hlt (by decide) | exact (h01 ⟨rfl, rfl⟩).elim |
        exact (h12' ⟨rfl, rfl⟩).elim | exact (h23' ⟨rfl, rfl⟩).elim |
        exact fun h => hnw2 i1 hi1_mem.1 heq h.symm |
        exact hnw1 i2 hi2_mem.1 (Ne.symm heq) |
        exact hnw1 j1 hj1I hj1ne.1 | exact hnw1 j2 hj2I hj2ne.1 |
        exact hnw2 j1 hj1I hj1ne.2 | exact hnw2 j2 hj2I hj2ne.2 |
        exact hindI hi1_mem.1 hi2_mem.1 heq | exact hindI hi1_mem.1 hj1I hj1ne.1.symm |
        exact hindI hi1_mem.1 hj2I hj2ne.1.symm | exact hindI hi2_mem.1 hj1I hj1ne.2.symm |
        exact hindI hi2_mem.1 hj2I hj2ne.2.symm | exact hindI hj1I hj2I hj12

-- ==================== Case 3: alpha(C) <= 4 and some v has degree 4 ====================
-- Kernel-checked verification of all 718 canonical 6-mask profiles via supergraph C_max.

private def maskOf (ms : List ℕ) (k : ℕ) : ℕ := ms.getD k 0

private def edgeCmax (ms : List ℕ) (a b : Fin 11) : Bool :=
  if a = b then false
  else
    let u := min a.val b.val
    let w := max a.val b.val
    if u < 4 then
      if w < 4 then false
      else if w == 4 then true
      else ((maskOf ms (w - 5)) >>> u) &&& 1 == 1
    else if u == 4 then false
    else ((maskOf ms (u - 5)) &&& (maskOf ms (w - 5))) == 0

private def get6 (t : Fin 11 × Fin 11 × Fin 11 × Fin 11 × Fin 11 × Fin 11) : Fin 6 → Fin 11
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | 3 => t.2.2.2.1
  | 4 => t.2.2.2.2.1
  | 5 => t.2.2.2.2.2

private def validTuple (ms : List ℕ) (t : Fin 11 × Fin 11 × Fin 11 × Fin 11 × Fin 11 × Fin 11) : Bool :=
  (List.finRange 6).all fun i =>
    (List.finRange 6).all fun j =>
      if i < j then
        let u := get6 t i
        let w := get6 t j
        (u != w) &&
          (if (i == 0 && j == 1) || (i == 1 && j == 2) || (i == 2 && j == 3) then true
           else !edgeCmax ms u w)
      else true

private def pop4 (m : ℕ) : ℕ :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1)

private def firstBit4 (m : ℕ) : Fin 11 :=
  if m &&& 1 == 1 then 0
  else if (m >>> 1) &&& 1 == 1 then 1
  else if (m >>> 2) &&& 1 == 1 then 2
  else 3

private def otherBits4 (a b : Fin 11) : List (Fin 11) :=
  ([0, 1, 2, 3] : List (Fin 11)).filter fun x => x != a && x != b

private def finW : List (Fin 11) := [5, 6, 7, 8, 9, 10]
private def finI : List (Fin 11) := [0, 1, 2, 3]

private def tryStrategy1 (ms : List ℕ) : Option (Fin 11 × Fin 11 × Fin 11 × Fin 11 × Fin 11 × Fin 11) :=
  finW.findSome? fun a =>
    let ma := maskOf ms (a.val - 5)
    let pa := pop4 ma
    if pa > 2 then none
    else
      finW.findSome? fun b =>
        if !(a < b) then none
        else
          let mb := maskOf ms (b.val - 5)
          let pb := pop4 mb
          if pb > 2 then none
          else if pa == 1 && pb == 1 then
            let i1 := firstBit4 ma
            let i2 := firstBit4 mb
            if i1 == i2 then
              match otherBits4 i1 i1 with
              | [o1, o2, o3] => some (a, i1, b, o1, o2, o3)
              | _ => none
            else
              match otherBits4 i1 i2 with
              | [o1, o2] => some (i1, a, b, i2, o1, o2)
              | _ => none
          else if (ma &&& mb) != 0 && ((pa == 1 && pb == 2) || (pa == 2 && pb == 1)) then
            let (x, mx, y, my) := if pa == 1 then (a, ma, b, mb) else (b, mb, a, ma)
            let i1 := firstBit4 mx
            let i2 := firstBit4 (my ^^^ mx)
            match otherBits4 i1 i2 with
            | [o1, o2] => some (x, i1, y, i2, o1, o2)
            | _ => none
          else none

private def tryStrategy2 (ms : List ℕ) : Option (Fin 11 × Fin 11 × Fin 11 × Fin 11 × Fin 11 × Fin 11) :=
  finW.findSome? fun drop =>
    let sub := finW.filter fun u => u != drop
    let edges := sub.flatMap fun u =>
      (sub.filter fun w => u < w && edgeCmax ms u w).map fun w => (u, w)
    match edges with
    | [] =>
      match sub with
      | [s0, s1, s2, s3, s4] => some (s0, s1, s2, s3, s4, 4)
      | _ => none
    | [(u, w)] =>
      match sub.filter fun x => x != u && x != w with
      | [r0, r1, r2] => some (u, w, r0, r1, r2, 4)
      | _ => none
    | [(u1, w1), (u2, w2)] =>
      if u1 == u2 then
        match sub.filter fun x => x != u1 && x != w1 && x != w2 with
        | [r0, r1] => some (w1, u1, w2, r0, r1, 4)
        | _ => none
      else if u1 == w2 then
        match sub.filter fun x => x != u1 && x != w1 && x != u2 with
        | [r0, r1] => some (w1, u1, u2, r0, r1, 4)
        | _ => none
      else if w1 == u2 then
        match sub.filter fun x => x != u1 && x != w1 && x != w2 with
        | [r0, r1] => some (u1, w1, w2, r0, r1, 4)
        | _ => none
      else if w1 == w2 then
        match sub.filter fun x => x != u1 && x != w1 && x != u2 with
        | [r0, r1] => some (u1, w1, u2, r0, r1, 4)
        | _ => none
      else
        match sub.filter fun x => x != u1 && x != w1 && x != u2 && x != w2 with
        | [r0] => some (u1, w1, u2, w2, r0, 4)
        | _ => none
    | [_, _, _] =>
      let deg (x : Fin 11) := (sub.filter fun y => edgeCmax ms x y).length
      match sub.filter fun x => deg x == 1, sub.filter fun x => deg x == 2,
            sub.filter fun x => deg x == 0 with
      | [e1, e2], [m1, m2], [iso] =>
        if edgeCmax ms e1 m1 then some (e1, m1, m2, e2, iso, 4)
        else some (e1, m2, m1, e2, iso, 4)
      | _, _, _ => none
    | _ => none

private def tryStrategy3 (ms : List ℕ) : Option (Fin 11 × Fin 11 × Fin 11 × Fin 11 × Fin 11 × Fin 11) :=
  -- (i1, p, q, i2, x, y) for equal masks x, y
  let res := finW.findSome? fun x =>
    finW.findSome? fun y =>
      if !(x < y) || maskOf ms (x.val - 5) != maskOf ms (y.val - 5) then none
      else
        let m := maskOf ms (x.val - 5)
        match finI.filter fun i => ((m >>> i.val) &&& 1) == 0 with
        | [i1, i2] =>
          let rem := finW.filter fun u => u != x && u != y
          rem.findSome? fun p =>
            rem.findSome? fun q =>
              if p == q then none
              else
                let t := (i1, p, q, i2, x, y)
                if validTuple ms t then some t else none
        | _ => none
  match res with
  | some t => some t
  | none =>
    -- Fallback for the 3 profiles (3,3,3,12,12,12), (5,5,5,10,10,10), (6,6,6,9,9,9): (i1, 4, i2, a, b, c)
    finI.findSome? fun i1 =>
      finI.findSome? fun i2 =>
        if !(i1 < i2) then none
        else
          finW.findSome? fun a =>
            finW.findSome? fun b =>
              if !(a < b) then none
              else
                finW.findSome? fun c =>
                  if !(b < c) then none
                  else
                    let t := (i1, 4, i2, a, b, c)
                    if validTuple ms t then some t else none

private def findT6 (ms : List ℕ) : Option (Fin 11 × Fin 11 × Fin 11 × Fin 11 × Fin 11 × Fin 11) :=
  match tryStrategy1 ms with
  | some t => some t
  | none =>
    match tryStrategy2 ms with
    | some t => some t
    | none => tryStrategy3 ms

private def profileOK (ms : List ℕ) : Bool :=
  match findT6 ms with
  | some t => validTuple ms t
  | none => false

private def checkFrom (lo : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, c0, c1, c2, c3, acc =>
      if c0 ≤ c1 && c1 ≤ c2 && c2 ≤ c3 then profileOK acc.reverse else true
  | rem + 1, c0, c1, c2, c3, acc =>
      (List.range (16 - lo)).all fun d =>
        let m := lo + d
        let c0' := c0 + (m &&& 1)
        let c1' := c1 + ((m >>> 1) &&& 1)
        let c2' := c2 + ((m >>> 2) &&& 1)
        let c3' := c3 + ((m >>> 3) &&& 1)
        if c0' ≤ 3 && c1' ≤ 3 && c2' ≤ 3 && c3' ≤ 3 then
          checkFrom m rem c0' c1' c2' c3' (m :: acc)
        else true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 16000000 in
private lemma checkAll718 : checkFrom 1 6 0 0 0 0 [] = true := by
  decide +kernel

private def bitCount (ms : List ℕ) (i : ℕ) : ℕ :=
  (ms.map fun m => (m >>> i) &&& 1).sum

private lemma checkFrom_sound :
    ∀ (rem lo c0 c1 c2 c3 : ℕ) (acc ys : List ℕ),
      checkFrom lo rem c0 c1 c2 c3 acc = true →
      ys.length = rem →
      ys.Pairwise (· ≤ ·) →
      (∀ m ∈ ys, lo ≤ m ∧ m ≤ 15) →
      c0 + bitCount ys 0 ≤ 3 →
      c1 + bitCount ys 1 ≤ 3 →
      c2 + bitCount ys 2 ≤ 3 →
      c3 + bitCount ys 3 ≤ 3 →
      c0 + bitCount ys 0 ≤ c1 + bitCount ys 1 →
      c1 + bitCount ys 1 ≤ c2 + bitCount ys 2 →
      c2 + bitCount ys 2 ≤ c3 + bitCount ys 3 →
      profileOK (acc.reverse ++ ys) = true
  | 0, lo, c0, c1, c2, c3, acc, [], hchk, _, _, _, _, _, _, _, h01, h12, h23 => by
      simp only [bitCount, List.map_nil, List.sum_nil, add_zero] at h01 h12 h23
      simp only [checkFrom, decide_eq_true h01, decide_eq_true h12, decide_eq_true h23,
        Bool.and_self, ite_true] at hchk
      simpa using hchk
  | 0, _, _, _, _, _, _, _ :: _, _, hlen, _, _, _, _, _, _, _, _, _ => by
      simp at hlen
  | rem + 1, _, _, _, _, _, _, [], _, hlen, _, _, _, _, _, _, _, _, _ => by
      simp at hlen
  | rem + 1, lo, c0, c1, c2, c3, acc, m :: rest, hchk, hlen, hpw, hbounds,
      hb0, hb1, hb2, hb3, h01, h12, h23 => by
      have hm_b := hbounds m (by simp)
      have hd_lt : m - lo < 16 - lo := by omega
      have hall := List.all_eq_true.mp hchk (m - lo) (List.mem_range.mpr hd_lt)
      have hmlo : lo + (m - lo) = m := by omega
      have hbc : ∀ i, bitCount (m :: rest) i = ((m >>> i) &&& 1) + bitCount rest i := by
        intro i; simp [bitCount]
      have hbc0 : c0 + ((m >>> 0) &&& 1) ≤ 3 := by rw [hbc 0] at hb0; omega
      have hbc1 : c1 + ((m >>> 1) &&& 1) ≤ 3 := by rw [hbc 1] at hb1; omega
      have hbc2 : c2 + ((m >>> 2) &&& 1) ≤ 3 := by rw [hbc 2] at hb2; omega
      have hbc3 : c3 + ((m >>> 3) &&& 1) ≤ 3 := by rw [hbc 3] at hb3; omega
      have hbc0' : c0 + (m &&& 1) ≤ 3 := by simpa using hbc0
      simp only [hmlo, decide_eq_true hbc0', decide_eq_true hbc1, decide_eq_true hbc2,
        decide_eq_true hbc3, Bool.and_self, ite_true] at hall
      have hpw_cons := List.pairwise_cons.mp hpw
      have hih := checkFrom_sound rem m (c0 + (m &&& 1)) (c1 + ((m >>> 1) &&& 1))
        (c2 + ((m >>> 2) &&& 1)) (c3 + ((m >>> 3) &&& 1)) (m :: acc) rest hall
        (by simpa using hlen) hpw_cons.2
        (fun x hx => ⟨hpw_cons.1 x hx, (hbounds x (List.mem_cons_of_mem m hx)).2⟩)
        (by rw [hbc 0] at hb0; simpa [Nat.shiftRight_zero, add_assoc] using hb0)
        (by rw [hbc 1] at hb1; omega)
        (by rw [hbc 2] at hb2; omega)
        (by rw [hbc 3] at hb3; omega)
        (by rw [hbc 0, hbc 1] at h01; simpa [Nat.shiftRight_zero, add_assoc] using h01)
        (by rw [hbc 1, hbc 2] at h12; omega)
        (by rw [hbc 2, hbc 3] at h23; omega)
      simpa [List.reverse_cons, List.append_assoc] using hih

private lemma and_wmask_eq_zero (a0 a1 a2 a3 b0 b1 b2 b3 : Bool)
    (h0 : ¬ (a0 = true ∧ b0 = true)) (h1 : ¬ (a1 = true ∧ b1 = true))
    (h2 : ¬ (a2 = true ∧ b2 = true)) (h3 : ¬ (a3 = true ∧ b3 = true)) :
    (((if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0) + (if a3 then 8 else 0)) &&&
     ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0))) = 0 := by
  revert a0 a1 a2 a3 b0 b1 b2 b3 h0 h1 h2 h3
  decide

private lemma T6_of_deg_four (C : SimpleGraph (Fin 11)) [DecidableRel C.Adj] (ht : C.CliqueFree 3)
    (hno5 : ∀ S : Finset (Fin 11), S.card = 5 → ¬ C.IsIndepSet (S : Set (Fin 11)))
    (v : Fin 11) (hv4 : 4 ≤ C.degree v) : T6 ⊑ Cᶜ := by
  classical
  have hle4 : ∀ u : Fin 11, C.degree u ≤ 4 := by
    intro u
    by_contra! h5
    rw [← C.card_neighborFinset_eq_degree] at h5
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ (C.neighborFinset u).card)
    refine hno5 S hScard fun a ha b hb hne hab => ?_
    exact C.isIndepSet_neighborSet_of_triangleFree ht u
      ((C.mem_neighborFinset u a).mp (hSsub ha)) ((C.mem_neighborFinset u b).mp (hSsub hb)) hne hab
  have hdv : C.degree v = 4 := le_antisymm (hle4 v) hv4
  let I := C.neighborFinset v
  have hI : I.card = 4 := by rw [C.card_neighborFinset_eq_degree, hdv]
  have hindI : C.IsIndepSet (I : Set (Fin 11)) := by
    simpa [I, SimpleGraph.coe_neighborFinset] using C.isIndepSet_neighborSet_of_triangleFree ht v
  have hvI : v ∉ I := C.notMem_neighborFinset_self v
  let W := (univ : Finset (Fin 11)) \ insert v I
  have hW : W.card = 6 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem hvI, hI]
  -- Sort I by degree into W
  let degW (u : Fin 11) : ℕ := (W.filter (C.Adj u)).card
  let Ilist : List (Fin 11) := I.toList.mergeSort (fun a b => decide (degW a ≤ degW b))
  have hIperm : Ilist.Perm I.toList := List.mergeSort_perm _ _
  have hIlen : Ilist.length = 4 := by rw [hIperm.length_eq, Finset.length_toList, hI]
  have hInodup : Ilist.Nodup := hIperm.nodup_iff.mpr (Finset.nodup_toList I)
  have hIpw : Ilist.Pairwise (fun a b => degW a ≤ degW b) := by
    have h := List.pairwise_mergeSort (le := fun a b => decide (degW a ≤ degW b))
      (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by
        by_cases hab : degW a ≤ degW b
        · simp [hab]
        · have hba : degW b ≤ degW a := by omega
          simp [hab, hba])
      I.toList
    exact h.imp fun {a b} hab => of_decide_eq_true hab
  have hImem : ∀ u ∈ Ilist, u ∈ I := fun u hu => Finset.mem_toList.mp (hIperm.subset hu)
  let uOf (k : Fin 4) : Fin 11 := Ilist[k.val]'(by omega)
  have huOf_mem (k : Fin 4) : uOf k ∈ I := hImem _ (List.getElem_mem _)
  have huOf_inj : Function.Injective uOf := by
    intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hInodup).mp hab)
  have huOf_degW (k : Fin 4) : degW (uOf k) ≤ 3 := by
    have h1 : (W.filter (C.Adj (uOf k))).card + 1 ≤ (C.neighborFinset (uOf k)).card := by
      have hv_adj : C.Adj (uOf k) v := ((C.mem_neighborFinset v (uOf k)).mp (huOf_mem k)).symm
      have hv_notW : v ∉ W.filter (C.Adj (uOf k)) := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 (Finset.mem_insert_self v I)
      have hsub : insert v (W.filter (C.Adj (uOf k))) ⊆ C.neighborFinset (uOf k) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxW
        · exact (C.mem_neighborFinset _ _).mpr hv_adj
        · exact (C.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hxW).2
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem hv_notW] at hle
    have h2 := hle4 (uOf k)
    rw [← C.card_neighborFinset_eq_degree] at h2
    dsimp only [degW]
    omega
  -- Define 4-bit mask of w into (uOf 0, uOf 1, uOf 2, uOf 3)
  let wmask (w : Fin 11) : ℕ :=
    (if C.Adj w (uOf 0) then 1 else 0) +
    (if C.Adj w (uOf 1) then 2 else 0) +
    (if C.Adj w (uOf 2) then 4 else 0) +
    (if C.Adj w (uOf 3) then 8 else 0)
  have hwmask_bit (w : Fin 11) (k : Fin 4) :
      ((wmask w >>> k.val) &&& 1 = 1) ↔ C.Adj w (uOf k) := by
    fin_cases k <;> simp only [wmask, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] <;>
      by_cases h0 : C.Adj w (uOf 0) <;> by_cases h1 : C.Adj w (uOf 1) <;>
      by_cases h2 : C.Adj w (uOf 2) <;> by_cases h3 : C.Adj w (uOf 3) <;>
      simp [h0, h1, h2, h3]
  have hwmask_bounds (w : Fin 11) (hw : w ∈ W) : 1 ≤ wmask w ∧ wmask w ≤ 15 := by
    constructor
    · by_contra! h0
      have hzero : wmask w = 0 := by omega
      have hno : ∀ k : Fin 4, ¬ C.Adj w (uOf k) := fun k => by
        rw [← hwmask_bit w k, hzero]; simp
      have hwI : w ∉ I := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem h)
      apply hno5 (insert w I) (by rw [Finset.card_insert_of_notMem hwI, hI])
      intro a ha b hb hne hab
      simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
      have hinI (u : Fin 11) (hu : u ∈ I) : ∃ k : Fin 4, uOf k = u := by
        have hmem : u ∈ Ilist := hIperm.symm.subset (Finset.mem_toList.mpr hu)
        obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hmem
        exact ⟨⟨idx, by omega⟩, rfl⟩
      rcases ha with rfl | haI <;> rcases hb with rfl | hbI
      · exact hne rfl
      · obtain ⟨k, rfl⟩ := hinI b hbI; exact hno k hab
      · obtain ⟨k, rfl⟩ := hinI a haI; exact hno k hab.symm
      · exact hindI haI hbI hne hab
    · dsimp only [wmask]
      split_ifs <;> omega
  -- Sort W by wmask
  let Wlist : List (Fin 11) := W.toList.mergeSort (fun a b => decide (wmask a ≤ wmask b))
  have hWperm : Wlist.Perm W.toList := List.mergeSort_perm _ _
  have hWlen : Wlist.length = 6 := by rw [hWperm.length_eq, Finset.length_toList, hW]
  have hWnodup : Wlist.Nodup := hWperm.nodup_iff.mpr (Finset.nodup_toList W)
  have hWpw : Wlist.Pairwise (fun a b => wmask a ≤ wmask b) := by
    have h := List.pairwise_mergeSort (le := fun a b => decide (wmask a ≤ wmask b))
      (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by
        by_cases hab : wmask a ≤ wmask b
        · simp [hab]
        · have hba : wmask b ≤ wmask a := by omega
          simp [hab, hba])
      W.toList
    exact h.imp fun {a b} hab => of_decide_eq_true hab
  have hWmem : ∀ w ∈ Wlist, w ∈ W := fun w hw => Finset.mem_toList.mp (hWperm.subset hw)
  let ms : List ℕ := Wlist.map wmask
  have hms_len : ms.length = 6 := by simp [ms, hWlen]
  have hms_pw : ms.Pairwise (· ≤ ·) := List.pairwise_map.mpr hWpw
  have hms_bounds : ∀ m ∈ ms, 1 ≤ m ∧ m ≤ 15 := by
    intro m hm
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
    exact hwmask_bounds w (hWmem w hw)
  have hbitCount_eq (k : Fin 4) : bitCount ms k.val = degW (uOf k) := by
    have hmap : ms.map (fun m => (m >>> k.val) &&& 1) =
        Wlist.map (fun w => if C.Adj w (uOf k) then 1 else 0) := by
      simp only [ms, List.map_map]
      refine List.map_congr_left fun w _ => ?_
      change ((wmask w >>> k.val) &&& 1) = if C.Adj w (uOf k) then 1 else 0
      by_cases h : C.Adj w (uOf k)
      · rw [if_pos h]; exact (hwmask_bit w k).mpr h
      · rw [if_neg h]
        have hne1 : (wmask w >>> k.val) &&& 1 ≠ 1 := fun h1 => h ((hwmask_bit w k).mp h1)
        have hle1 : (wmask w >>> k.val) &&& 1 ≤ 1 := Nat.and_le_right
        omega
    rw [bitCount, hmap]
    have hperm_sum : (Wlist.map (fun w => if C.Adj w (uOf k) then 1 else 0)).sum =
        (W.toList.map (fun w => if C.Adj w (uOf k) then 1 else 0)).sum :=
      (hWperm.map _).sum_eq
    rw [hperm_sum]
    have hfinset : (W.toList.map (fun w => if C.Adj w (uOf k) then 1 else 0)).sum =
        ∑ w ∈ W, if C.Adj w (uOf k) then 1 else 0 := by
      rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList W, Multiset.map_coe, Multiset.sum_coe]
    rw [hfinset, ← Finset.card_filter]
    congr 1
    ext w
    simp [SimpleGraph.adj_comm]
  have hmono : ∀ a b : Fin 4, a < b → degW (uOf a) ≤ degW (uOf b) := fun a b hab =>
    List.pairwise_iff_getElem.mp hIpw a.val b.val (by omega) (by omega) hab
  have hbc0 : bitCount ms 0 = degW (uOf 0) := hbitCount_eq 0
  have hbc1 : bitCount ms 1 = degW (uOf 1) := hbitCount_eq 1
  have hbc2 : bitCount ms 2 = degW (uOf 2) := hbitCount_eq 2
  have hbc3 : bitCount ms 3 = degW (uOf 3) := hbitCount_eq 3
  have hprof : profileOK ms = true := by
    have h := checkFrom_sound 6 1 0 0 0 0 [] ms checkAll718 hms_len hms_pw hms_bounds
      (by simpa [hbc0] using huOf_degW 0)
      (by simpa [hbc1] using huOf_degW 1)
      (by simpa [hbc2] using huOf_degW 2)
      (by simpa [hbc3] using huOf_degW 3)
      (by simpa [hbc0, hbc1] using hmono 0 1 (by decide))
      (by simpa [hbc1, hbc2] using hmono 1 2 (by decide))
      (by simpa [hbc2, hbc3] using hmono 2 3 (by decide))
    simpa using h
  -- Extract the witness tuple t from findT6 ms
  cases hfind : findT6 ms with
  | none =>
    simp [profileOK, hfind] at hprof
  | some t =>
    have hvt : validTuple ms t = true := by simpa [profileOK, hfind] using hprof
    -- Map Fin 11 indices to actual vertices: 0..3 -> uOf, 4 -> v, 5..10 -> Wlist
    let vert (a : Fin 11) : Fin 11 :=
      if ha : a.val < 4 then uOf ⟨a.val, ha⟩
      else if a.val = 4 then v
      else Wlist[a.val - 5]'(by omega)
    have hvert_inj : Function.Injective vert := by
      intro a b hab
      have hdisj_IW : ∀ x ∈ I, ∀ y ∈ W, x ≠ y := fun x hx y hy h =>
        (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem (h ▸ hx))
      have hdisj_vW : ∀ y ∈ W, v ≠ y := fun y hy h =>
        (Finset.mem_sdiff.mp hy).2 (h ▸ Finset.mem_insert_self v I)
      by_cases ha4 : a.val < 4 <;> by_cases hb4 : b.val < 4
      · simp only [vert, ha4, hb4, dite_true] at hab
        have := congrArg Fin.val (huOf_inj hab)
        exact Fin.ext this
      · by_cases hb_eq : b.val = 4
        · have hv_eq : vert b = v := by simp [vert, hb4, hb_eq]
          have ha_eq' : vert a = uOf ⟨a.val, ha4⟩ := by simp [vert, ha4]
          rw [ha_eq', hv_eq] at hab
          exact (hvI (hab ▸ huOf_mem ⟨a.val, ha4⟩)).elim
        · simp only [vert, ha4, hb4, hb_eq, dite_true, dite_false, ite_false] at hab
          exact (hdisj_IW _ (huOf_mem ⟨a.val, ha4⟩) _ (hWmem _ (List.getElem_mem _)) hab).elim
      · by_cases ha_eq : a.val = 4
        · have hv_eq : vert a = v := by simp [vert, ha4, ha_eq]
          have hb_eq' : vert b = uOf ⟨b.val, hb4⟩ := by simp [vert, hb4]
          rw [hv_eq, hb_eq'] at hab
          exact (hvI (hab.symm ▸ huOf_mem ⟨b.val, hb4⟩)).elim
        · simp only [vert, ha4, hb4, ha_eq, dite_true, dite_false, ite_false] at hab
          exact (hdisj_IW _ (huOf_mem ⟨b.val, hb4⟩) _ (hWmem _ (List.getElem_mem _)) hab.symm).elim
      · by_cases ha_eq : a.val = 4 <;> by_cases hb_eq : b.val = 4
        · exact Fin.ext (ha_eq.trans hb_eq.symm)
        · simp only [vert, ha4, hb4, ha_eq, hb_eq, dite_false, ite_true, ite_false] at hab
          exact (hdisj_vW _ (hWmem _ (List.getElem_mem _)) hab).elim
        · simp only [vert, ha4, hb4, ha_eq, hb_eq, dite_false, ite_true, ite_false] at hab
          exact (hdisj_vW _ (hWmem _ (List.getElem_mem _)) hab.symm).elim
        · simp only [vert, ha4, hb4, ha_eq, hb_eq, dite_false, ite_false] at hab
          have := (List.Nodup.getElem_inj_iff hWnodup).mp hab
          exact Fin.ext (by omega)
    have hmaskOf_eq (k : ℕ) (hk : k < 6) : maskOf ms k = wmask (Wlist[k]'(by omega)) := by
      simp only [maskOf, ms, List.getD_eq_getElem?_getD]
      have hlt : k < (Wlist.map wmask).length := by simp [hWlen, hk]
      rw [List.getElem?_eq_getElem hlt]
      simp
    -- Soundness of C_max: every edge of C is an edge of edgeCmax ms
    have hedge_sound (a b : Fin 11) (hadj : C.Adj (vert a) (vert b)) : edgeCmax ms a b = true := by
      have hne : a ≠ b := fun h => hadj.ne (congrArg vert h)
      have haux : ∀ x y : Fin 11, x.val < y.val → C.Adj (vert x) (vert y) → edgeCmax ms x y = true := by
        intro x y hxy hCxy
        have hxne : x ≠ y := fun h => by subst h; omega
        simp only [edgeCmax, if_neg hxne, min_eq_left (Nat.le_of_lt hxy),
          max_eq_right (Nat.le_of_lt hxy)]
        by_cases hx4 : x.val < 4
        · simp only [hx4, ite_true]
          by_cases hy4 : y.val < 4
          · exfalso
            simp only [vert, hx4, hy4, dite_true] at hCxy
            exact hindI (huOf_mem ⟨x.val, hx4⟩) (huOf_mem ⟨y.val, hy4⟩)
              (fun h => hxne (Fin.ext (congrArg (fun k : Fin 4 => k.val) (huOf_inj h)))) hCxy
          · simp only [hy4, ite_false]
            by_cases hy_eq : y.val = 4
            · simp [hy_eq]
            · simp only [beq_iff_eq, hy_eq, ite_false]
              simp only [vert, hx4, hy4, hy_eq, dite_true, dite_false, ite_false] at hCxy
              rw [hmaskOf_eq (y.val - 5) (by omega)]
              exact (hwmask_bit _ ⟨x.val, hx4⟩).mpr hCxy.symm
        · simp only [hx4, ite_false]
          by_cases hx_eq : x.val = 4
          · exfalso
            have hy4 : ¬ y.val < 4 := by omega
            have hy_eq : y.val ≠ 4 := by omega
            simp only [vert, hx4, hx_eq, hy4, hy_eq, dite_false, ite_true, ite_false] at hCxy
            have hyW : Wlist[y.val - 5]'(by omega) ∈ W := hWmem _ (List.getElem_mem _)
            exact (Finset.mem_sdiff.mp hyW).2 (Finset.mem_insert_of_mem ((C.mem_neighborFinset v _).mpr hCxy))
          · simp only [beq_iff_eq, hx_eq, ite_false]
            have hy4 : ¬ y.val < 4 := by omega
            have hy_eq : y.val ≠ 4 := by omega
            simp only [vert, hx4, hx_eq, hy4, hy_eq, dite_false, ite_false] at hCxy
            rw [hmaskOf_eq (x.val - 5) (by omega), hmaskOf_eq (y.val - 5) (by omega)]
            -- Since C.Adj wx wy and C is triangle-free, wx and wy share no neighbor in I
            have hdisj : (wmask (Wlist[x.val - 5]'(by omega)) &&& wmask (Wlist[y.val - 5]'(by omega))) = 0 := by
              have hbit0 : ∀ k : Fin 4, ¬ (decide (C.Adj (Wlist[x.val - 5]'(by omega)) (uOf k)) = true ∧
                  decide (C.Adj (Wlist[y.val - 5]'(by omega)) (uOf k)) = true) := by
                rintro k ⟨h1, h2⟩
                exact C.isIndepSet_neighborSet_of_triangleFree ht (uOf k)
                  (of_decide_eq_true h1).symm (of_decide_eq_true h2).symm hCxy.ne hCxy
              have hconv (w : Fin 11) : wmask w =
                  (if decide (C.Adj w (uOf 0)) then 1 else 0) +
                  (if decide (C.Adj w (uOf 1)) then 2 else 0) +
                  (if decide (C.Adj w (uOf 2)) then 4 else 0) +
                  (if decide (C.Adj w (uOf 3)) then 8 else 0) := by
                simp only [wmask, decide_eq_true_eq]
              rw [hconv, hconv]
              exact and_wmask_eq_zero _ _ _ _ _ _ _ _ (hbit0 0) (hbit0 1) (hbit0 2) (hbit0 3)
            exact hdisj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact haux a b hlt hadj
      · have h := haux b a hgt hadj.symm
        simpa [edgeCmax, hne, hne.symm, min_comm, max_comm] using h
    -- Build the embedding Fin 6 → Fin 11
    have hpair (i j : Fin 6) (hlt : i < j) :
        (get6 t i != get6 t j) = true ∧
        (if (i == 0 && j == 1) || (i == 1 && j == 2) || (i == 2 && j == 3) then true
         else !edgeCmax ms (get6 t i) (get6 t j)) = true := by
      have h1 := List.all_eq_true.mp hvt i (List.mem_finRange i)
      have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
      simpa [hlt] using h2
    have hget_inj : Function.Injective (get6 t) := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (bne_iff_ne.mp (hpair i j hlt).1) hij
      · exact (bne_iff_ne.mp (hpair j i hgt).1) hij.symm
    refine embed_T6_of_fn C (fun i => vert (get6 t i)) (hvert_inj.comp hget_inj) ?_
    intro i j hlt h01 h12 h23 hadj
    have h2 := (hpair i j hlt).2
    have hcond : ((i == 0 && j == 1) || (i == 1 && j == 2) || (i == 2 && j == 3)) = false := by
      fin_cases i <;> fin_cases j <;> simp_all
    rw [hcond] at h2
    have hfalse : edgeCmax ms (get6 t i) (get6 t j) = false := by simpa using h2
    exact Bool.noConfusion ((hedge_sound _ _ hadj).symm.trans hfalse)

private lemma T6_universal (C : SimpleGraph (Fin 11)) (ht : C.CliqueFree 3) : T6 ⊑ Cᶜ := by
  classical
  by_cases h5 : ∃ S : Finset (Fin 11), S.card = 5 ∧ C.IsIndepSet (S : Set (Fin 11))
  · obtain ⟨S, hS, hind⟩ := h5
    exact T6_of_indep5 C ht S hS hind
  · push_neg at h5
    by_cases h4 : ∃ v : Fin 11, 4 ≤ C.degree v
    · obtain ⟨v, hv⟩ := h4
      exact T6_of_deg_four C ht h5 v hv
    · push_neg at h4
      exact T6_of_deg_le_three C ht h5 (fun v => by have := h4 v; omega)

private lemma T6_good : IsTriangleGood T6 :=
  (good_iff (by decide) T6_connected).mpr fun C ht => T6_universal C ht

theorem result : 8 ≤ F 6 ∧ 12 ≤ f 6 := by
  classical
  constructor
  · refine le_F (by decide) fun G hGc hGe => ?_
    rw [good_iff (by decide) hGc]
    intro C ht
    exact (le8_embed_T6 G hGe).trans (T6_universal C ht)
  · unfold f
    apply le_csSup
    · refine ⟨(6 : ℕ).choose 2, ?_⟩
      rintro q ⟨H, _, rfl, _⟩
      rw [edgeNumber]
      have h := SimpleGraph.card_edgeFinset_le_card_choose_two (G := H)
      simpa only [Fintype.card_fin] using h
    · exact ⟨T6, T6_connected, T6_card, T6_good⟩

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1.H1 :=
  OMA.P_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H1.result
