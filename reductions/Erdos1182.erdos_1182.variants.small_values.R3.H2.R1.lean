import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R3
import Mathlib

-- Credit: @bigdegenenergy

/-! Sub-reduction of the remaining rows of the small triangle-good tables (orders 2, 3, and 5..12).
Orders 2, 3, and 5 are completely settled here, together with all upper bounds F n <= ... for
n = 6..12 and the upper bounds f 6 <= 12 and f 7 <= 16. The remaining bounds are split into four
order-grouped hypotheses H1..H4. -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1

open Erdos1182 SimpleGraph Finset
open scoped Sym2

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

private lemma forces_copy {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (good : IsTriangleGood G) (C : SimpleGraph (Fin (2 * n - 1))) (ht : C.CliqueFree 3) :
    G ⊑ Cᶜ := by
  classical
  let S : Set ℕ := {m | ∀ B : SimpleGraph (Fin m), (⊤ : SimpleGraph (Fin 3)) ⊑ B ∨ G ⊑ Bᶜ}
  change sInf S = 2 * n - 1 at good
  have hne : S.Nonempty := by
    by_contra hs
    rw [Set.not_nonempty_iff_eq_empty.mp hs, Nat.sInf_empty] at good
    omega
  have hit := Nat.sInf_mem hne
  rw [good] at hit
  exact (hit C).resolve_left (by
    simpa only [← completeGraph_eq_top, ← not_cliqueFree_iff_top_isContained] using not_not_intro ht)

private lemma blocks_upper {n q : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (gc : G.Connected)
    (size : G.edgeSet.ncard = q + 1) (C : SimpleGraph (Fin (2 * n - 1))) (tr : C.CliqueFree 3)
    (no : ¬ G ⊑ Cᶜ) : F n ≤ q := by
  unfold F
  apply csSup_le'
  rintro z ⟨_, hz⟩
  by_contra! hlt
  exact no (forces_copy hn G (hz G gc (by omega)) C tr)

private lemma f_le_of_blocked {n q : ℕ} (hn : 2 ≤ n)
    (h : ∀ G : SimpleGraph (Fin n), G.Connected → q < G.edgeSet.ncard →
      ∃ C : SimpleGraph (Fin (2 * n - 1)), C.CliqueFree 3 ∧ ¬ G ⊑ Cᶜ) :
    f n ≤ q := by
  unfold f
  apply csSup_le'
  rintro k ⟨G, gc, rfl, good⟩
  by_contra! hlt
  obtain ⟨C, tr, no⟩ := h G gc hlt
  exact no (forces_copy hn G good C tr)

private lemma le_f_of_good {n q : ℕ} (G : SimpleGraph (Fin n)) (gc : G.Connected)
    (size : G.edgeSet.ncard = q) (good : IsTriangleGood G) : q ≤ f n := by
  classical
  unfold f
  apply le_csSup
  · refine ⟨n.choose 2, ?_⟩
    rintro k ⟨H, _, rfl, _⟩
    rw [edgeNumber]
    have h := SimpleGraph.card_edgeFinset_le_card_choose_two (G := H)
    simpa only [Fintype.card_fin] using h
  · exact ⟨G, gc, size, good⟩

private lemma triangle_free_of_all {h : ℕ} (C : SimpleGraph (Fin h))
    (ht : ∀ i j k, C.Adj i j → C.Adj i k → ¬ C.Adj j k) : C.CliqueFree 3 := by
  intro S hS
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
  exact ht a b c hab hac hbc

private lemma triangle_free_comap {h t : ℕ} (R : SimpleGraph (Fin t)) (group : Fin h → Fin t)
    (tr : ∀ i j k, R.Adj i j → R.Adj i k → ¬ R.Adj j k) : (R.comap group).CliqueFree 3 :=
  triangle_free_of_all _ fun a b c hab hac => tr (group a) (group b) (group c) hab hac

private lemma radius {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (ball : ∀ w, v = w ∨ G.Adj v w ∨ ∃ k, G.Adj v k ∧ G.Adj k w) : G.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
  refine ⟨v, fun w => ?_⟩
  rcases ball w with rfl | a | ⟨k, b, c⟩
  · exact Reachable.refl _
  · exact a.reachable
  · exact b.reachable.trans c.reachable

private lemma eraseTail {A : Type} [DecidableEq A] {x : A} {xs ys : List A}
    (h : (x :: xs).Subperm ys) : xs.Subperm (ys.erase x) := by
  apply List.subperm_iff_count.mpr
  intro a
  have ha := List.subperm_iff_count.mp h a
  by_cases he : a = x
  · subst a
    simp only [List.count_cons_self, List.count_erase_self] at *
    omega
  · simpa [List.count_cons, List.count_erase_of_ne he, he, Ne.symm he] using ha

private lemma search_complete {V A : Type} [DecidableEq A] (edge : V → V → Bool) (red : A → A → Bool)
    (colors : List A) (allColors : ∀ c, c ∈ colors) (label : V → A)
    (valid : ∀ v w, edge v w = true → red (label v) (label w) = false)
    (order : List V) (used : List (V × A)) (supply : List A)
    (prior : ∀ p ∈ used, p.2 = label p.1) (enough : (order.map label).Subperm supply) :
    (order.foldr (fun v cont seen stock => colors.any (fun c =>
      stock.contains c && (seen.all fun p => !(edge v p.1 && red c p.2)) &&
        cont ((v, c) :: seen) (stock.erase c))) (fun _ _ => true)) used supply = true := by
  induction order generalizing used supply with
  | nil => rfl
  | cons v vs ih =>
    apply List.any_eq_true.mpr
    refine ⟨label v, allColors _, ?_⟩
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply List.contains_iff_mem.mpr
      obtain ⟨l, hp, hs⟩ := enough
      exact hs.subset (hp.mem_iff.mpr (by simp))
    · apply List.all_eq_true.mpr
      intro p hp
      rw [prior p hp]
      cases he : edge v p.1 with
      | false => simp
      | true => simp [valid _ _ he]
    · apply ih _ _ _ (eraseTail enough)
      intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · rfl
      · exact prior p h

private lemma excludes {n h t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R : SimpleGraph (Fin t)) [DecidableRel R.Adj] (group : Fin h → Fin t)
    (check : ((List.finRange n).foldr (fun v cont seen stock => (List.finRange t).any (fun c =>
      stock.contains c && (seen.all fun p => !(decide (G.Adj v p.1) && decide (R.Adj c p.2))) &&
        cont ((v, c) :: seen) (stock.erase c))) (fun _ _ => true))
      ([] : List (Fin n × Fin t)) ((List.finRange h).map group) = false) :
    ¬ G ⊑ (R.comap group)ᶜ := by
  rintro ⟨e⟩
  let label (i : Fin n) := group (e i)
  have enoughVertices : ((List.finRange n).map (fun v => e v)).Subperm (List.finRange h) :=
    ((List.nodup_finRange _).map e.injective).subperm (by intro x _; simp)
  obtain ⟨l, hp, hs⟩ := enoughVertices
  have en : ((List.finRange n).map label).Subperm ((List.finRange h).map group) := by
    refine ⟨l.map group, ?_, hs.map group⟩
    simpa [List.map_map, label, Function.comp_def] using hp.map group
  have ok := search_complete (fun i j => decide (G.Adj i j)) (fun i j => decide (R.Adj i j))
    (List.finRange t) (by simp) label (by
      intro i j hij
      apply decide_eq_false
      exact (e.toHom.map_rel' (of_decide_eq_true hij)).2) (List.finRange n) [] _ (by simp) en
  exact Bool.noConfusion (ok.symm.trans check)

private lemma density {n h q : ℕ} (G : SimpleGraph (Fin n)) (C : SimpleGraph (Fin h))
    [DecidableRel C.Adj]
    (bounds : ∀ S ∈ (univ : Finset (Fin h)).powersetCard n,
      (Cᶜ.edgeFinset ∩ S.sym2).card ≤ q)
    (count : q < G.edgeSet.ncard) : ¬ G ⊑ Cᶜ := by
  classical
  rintro ⟨e⟩
  let f := e.toEmbedding
  let S := (univ : Finset (Fin n)).map f
  have hs : S ∈ (univ : Finset (Fin h)).powersetCard n := by simp [S]
  have inc : G.edgeFinset.map f.sym2Map ⊆ Cᶜ.edgeFinset ∩ S.sym2 := by
    apply Finset.subset_inter
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact SimpleGraph.mem_edgeFinset.mpr
        (e.mapEdgeSet ⟨y, SimpleGraph.mem_edgeFinset.mp hy⟩).property
    · change G.edgeFinset.map f.sym2Map ⊆ (univ.map f).sym2
      rw [Finset.sym2_map]
      exact Finset.map_subset_map.mpr (by simp)
  have bound := (Finset.card_le_card inc).trans (bounds S hs)
  rw [Finset.card_map] at bound
  rw [edgeNumber] at count
  omega

private lemma intermediate {n q : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (hq : n - 1 ≤ q) (hm : q ≤ G.edgeSet.ncard) :
    ∃ B : SimpleGraph (Fin n), B ≤ G ∧ B.Connected ∧ B.edgeSet.ncard = q := by
  classical
  obtain ⟨T, hTG, ht⟩ := hc.exists_isTree_le
  have hTcard : T.edgeFinset.card = n - 1 := by
    have h := ht.card_edgeFinset
    rw [Fintype.card_fin] at h
    omega
  have hsub : T.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hTG
  have hGcard : q ≤ G.edgeFinset.card := by rwa [← edgeNumber]
  obtain ⟨W, hTW, hWG, hw⟩ := Finset.exists_subsuperset_card_eq hsub (by omega) hGcard
  let B : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (W : Set (Sym2 (Fin n)))
  have hBedge : B.edgeSet = (W : Set (Sym2 (Fin n))) := by
    ext e
    simp only [B, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_diff, Finset.mem_coe, Set.mem_setOf_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, G.not_isDiag_of_mem_edgeFinset (hWG h)⟩⟩
  have hTB : T ≤ B := by
    rw [← SimpleGraph.edgeSet_subset_edgeSet, hBedge]
    intro e he
    exact hTW (SimpleGraph.mem_edgeFinset.mpr he)
  have hBG : B ≤ G := by
    rw [← SimpleGraph.edgeSet_subset_edgeSet, hBedge]
    intro e he
    exact SimpleGraph.mem_edgeFinset.mp (hWG he)
  refine ⟨B, hBG, ht.connected.mono hTB, ?_⟩
  rw [hBedge, Set.ncard_coe_finset, hw]

-- ==================== Order 2 ====================

private lemma two_good (G : SimpleGraph (Fin 2)) (hG : G.Connected) : IsTriangleGood G := by
  rw [good_iff (by decide) hG]
  change ∀ C : SimpleGraph (Fin 3), C.CliqueFree 3 → G ⊑ Cᶜ
  intro C ht
  have hne : ∃ a b : Fin 3, a ≠ b ∧ ¬ C.Adj a b := by
    by_contra! hall
    exact ht Finset.univ ⟨fun x _ y _ hxy => hall x y hxy, by decide⟩
  obtain ⟨a, b, hab, hnab⟩ := hne
  let e : Fin 2 ↪ Fin 3 :=
    ⟨![a, b], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩
  refine isContained_iff_exists_le_comap.mpr ⟨e, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij.ne rfl).elim
  · exact ⟨hab, hnab⟩
  · exact ⟨hab.symm, fun h => hnab h.symm⟩
  · exact (hij.ne rfl).elim

private lemma F_two : F 2 = 1 := by
  apply le_antisymm
  · unfold F
    apply csSup_le'
    rintro q ⟨hq, _⟩
    exact hq.trans (by decide : (2 : ℕ).choose 2 ≤ 1)
  · exact le_F (by decide) fun G hc _ => two_good G hc

private lemma f_two : f 2 = 1 := by
  apply le_antisymm
  · classical
    unfold f
    apply csSup_le'
    rintro q ⟨G, _, rfl, _⟩
    rw [edgeNumber]
    have h := SimpleGraph.card_edgeFinset_le_card_choose_two (G := G)
    rw [Fintype.card_fin] at h
    exact h.trans (by decide : (2 : ℕ).choose 2 ≤ 1)
  · have htop : (⊤ : SimpleGraph (Fin 2)).Connected := ⟨preconnected_top⟩
    refine le_f_of_good (⊤ : SimpleGraph (Fin 2)) htop ?_ (two_good _ htop)
    rw [edgeNumber, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide

-- ==================== Order 3 ====================

private lemma three_proper_good {G : SimpleGraph (Fin 3)} (hG : G.Connected)
    (he : G.edgeSet.ncard ≤ 2) : IsTriangleGood G := by
  classical
  rw [good_iff (by decide) hG]
  change ∀ C : SimpleGraph (Fin 5), C.CliqueFree 3 → G ⊑ Cᶜ
  intro C ht
  have hnot_top : G ≠ ⊤ := by
    rintro rfl
    rw [edgeNumber, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at he
    have h3 : (3 : ℕ).choose 2 = 3 := by decide
    omega
  obtain ⟨u, v, huv, hnuv⟩ : ∃ u v : Fin 3, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra! hall
    exact hnot_top (top_unique fun _ _ hne => hall _ _ hne)
  obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by
    have hrem : ((univ : Finset (Fin 3)) \ {u, v}).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair huv]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrem
    have hne := (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
    exact ⟨w, hne.1, hne.2⟩
  -- Find a vertex x in Fin 5 with two distinct non-neighbors y, z in C (i.e. P_3 in Cᶜ).
  have hp3 : ∃ x y z : Fin 5, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ¬ C.Adj x y ∧ ¬ C.Adj x z := by
    by_cases hd : ∃ a : Fin 5, 3 ≤ C.degree a
    · obtain ⟨a, ha⟩ := hd
      rw [← C.card_neighborFinset_eq_degree] at ha
      obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < (C.neighborFinset a).card)
      have hind := C.isIndepSet_neighborSet_of_triangleFree ht a
      exact ⟨x, y, z, hxy, hxz, hyz,
        hind ((C.mem_neighborFinset a x).mp hx) ((C.mem_neighborFinset a y).mp hy) hxy,
        hind ((C.mem_neighborFinset a x).mp hx) ((C.mem_neighborFinset a z).mp hz) hxz⟩
    · push_neg at hd
      have h0 : 2 ≤ (Cᶜ.neighborFinset (0 : Fin 5)).card := by
        rw [Cᶜ.card_neighborFinset_eq_degree, C.degree_compl, Fintype.card_fin]
        have := hd 0
        omega
      obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp (by omega : 1 < (Cᶜ.neighborFinset (0 : Fin 5)).card)
      have h0y := (Cᶜ.mem_neighborFinset 0 y).mp hy
      have h0z := (Cᶜ.mem_neighborFinset 0 z).mp hz
      exact ⟨0, y, z, h0y.1, h0z.1, hyz, h0y.2, h0z.2⟩
  obtain ⟨x, y, z, hxy, hxz, hyz, hnxy, hnxz⟩ := hp3
  let fn : Fin 3 → Fin 5 := fun i => if i = w then x else if i = u then y else z
  have hfn : Function.Injective fn := by
    intro i j hij
    have hcases (t : Fin 3) : t = w ∨ t = u ∨ t = v := by
      fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases t <;> simp_all
    rcases hcases i with rfl | rfl | rfl <;> rcases hcases j with rfl | rfl | rfl <;>
      simp_all [fn, huv, huv.symm, hwu, hwv, hwu.symm, hwv.symm, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  refine isContained_iff_exists_le_comap.mpr ⟨⟨fn, hfn⟩, ?_⟩
  intro i j hij
  have hcases (t : Fin 3) : t = w ∨ t = u ∨ t = v := by
    fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases t <;> simp_all
  refine ⟨fun h => hij.ne (hfn h), ?_⟩
  rcases hcases i with rfl | rfl | rfl <;> rcases hcases j with rfl | rfl | rfl
  · exact (hij.ne rfl).elim
  · simpa [fn, hwu.symm] using hnxy
  · simpa [fn, hwv.symm, huv.symm] using hnxz
  · simpa [fn, hwu.symm] using fun h => hnxy h.symm
  · exact (hij.ne rfl).elim
  · exact (hnuv hij).elim
  · simpa [fn, hwv.symm, huv.symm] using fun h => hnxz h.symm
  · exact (hnuv hij.symm).elim
  · exact (hij.ne rfl).elim

private lemma top3_not_good : ¬ IsTriangleGood (⊤ : SimpleGraph (Fin 3)) := by
  intro hg
  let C : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i + 1 = j ∨ j + 1 = i
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨by decide⟩ }
  have ht : C.CliqueFree 3 := triangle_free_of_all C (by decide)
  obtain ⟨e, he⟩ := isContained_iff_exists_le_comap.mp (forces_copy (by decide) _ hg C ht)
  have h01 := (he (show (0 : Fin 3) ≠ 1 by decide) : Cᶜ.Adj (e 0) (e 1))
  have h02 := (he (show (0 : Fin 3) ≠ 2 by decide) : Cᶜ.Adj (e 0) (e 2))
  have h12 := (he (show (1 : Fin 3) ≠ 2 by decide) : Cᶜ.Adj (e 1) (e 2))
  have test : ∀ a b c : Fin 5,
      ¬ (a ≠ b ∧ ¬ (a + 1 = b ∨ b + 1 = a) ∧
         a ≠ c ∧ ¬ (a + 1 = c ∨ c + 1 = a) ∧
         b ≠ c ∧ ¬ (b + 1 = c ∨ c + 1 = b)) := by decide
  exact test (e 0) (e 1) (e 2) ⟨h01.1, h01.2, h02.1, h02.2, h12.1, h12.2⟩

private lemma F_three : F 3 = 2 := by
  apply le_antisymm
  · unfold F
    apply csSup_le'
    rintro q ⟨_, hq⟩
    by_contra! hlt
    have hcard : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
      rw [edgeNumber, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
    exact top3_not_good (hq (⊤ : SimpleGraph (Fin 3)) ⟨preconnected_top⟩ (by omega))
  · exact le_F (by decide) fun G hc he => three_proper_good hc he

private lemma f_three : f 3 = 2 := by
  classical
  apply le_antisymm
  · unfold f
    apply csSup_le'
    rintro q ⟨G, _, rfl, hg⟩
    have hne : G ≠ ⊤ := by rintro rfl; exact top3_not_good hg
    have hlt : G.edgeSet ⊂ (⊤ : SimpleGraph (Fin 3)).edgeSet :=
      edgeSet_strict_mono (lt_of_le_of_ne le_top hne)
    have hc := Set.ncard_lt_ncard hlt
    have htop : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
      rw [edgeNumber, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
    omega
  · let P : SimpleGraph (Fin 3) :=
      { Adj := fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)
        symm := ⟨by intro i j h; rcases h with h | h | h | h <;> simp [h]⟩
        loopless := ⟨by decide⟩ }
    let _ : DecidableRel P.Adj := fun _ _ => inferInstanceAs (Decidable _)
    have hPc : P.Connected := radius P 0 (by decide)
    have hPcard : P.edgeSet.ncard = 2 := by rw [edgeNumber]; decide
    exact le_f_of_good P hPc hPcard (three_proper_good hPc hPcard.le)

-- ==================== Order 5 (pure human proof for lower bounds) ====================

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

private lemma embed_T5_from_indep4_and_ext (C : SimpleGraph (Fin 9)) [DecidableRel C.Adj]
    (I : Finset (Fin 9)) (hI : I.card = 4) (hind : C.IsIndepSet (I : Set (Fin 9)))
    (a : Fin 9) (ha : a ∉ I) (hdeg : (I.filter (C.Adj a)).card ≤ 2) :
    let T5 : SimpleGraph (Fin 5) :=
      { Adj := fun i j => i ≠ j ∧ ¬ (i = 0 ∧ j = 1) ∧ ¬ (i = 1 ∧ j = 0) ∧
          ¬ (i = 0 ∧ j = 2) ∧ ¬ (i = 2 ∧ j = 0)
        symm := ⟨by intro i j; aesop⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    T5 ⊑ Cᶜ := by
  intro T5
  classical
  have hnon : 2 ≤ (I.filter fun x => ¬ C.Adj a x).card := by
    have hp := Finset.card_filter_add_card_filter_not (s := I) (C.Adj a)
    omega
  obtain ⟨d, hd, e, he, hde⟩ := Finset.one_lt_card.mp (by omega : 1 < (I.filter fun x => ¬ C.Adj a x).card)
  have hdI : d ∈ I := (Finset.mem_filter.mp hd).1
  have heI : e ∈ I := (Finset.mem_filter.mp he).1
  have hnad : ¬ C.Adj a d := (Finset.mem_filter.mp hd).2
  have hnae : ¬ C.Adj a e := (Finset.mem_filter.mp he).2
  have hrem : (I \ {d, e}).card = 2 := by
    rw [Finset.card_sdiff_of_subset (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption),
      hI, Finset.card_pair hde]
  obtain ⟨b, c, hbc, hrem_eq⟩ := Finset.card_eq_two.mp hrem
  have hbI : b ∈ I := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self b {c})).1
  have hcI : c ∈ I := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c))).1
  have hb_ne : b ≠ d ∧ b ≠ e := by
    have h := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self b {c})).2
    simpa using h
  have hc_ne : c ≠ d ∧ c ≠ e := by
    have h := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c))).2
    simpa using h
  have hab : a ≠ b := fun h => ha (h ▸ hbI)
  have hac : a ≠ c := fun h => ha (h ▸ hcI)
  have had : a ≠ d := fun h => ha (h ▸ hdI)
  have hae : a ≠ e := fun h => ha (h ▸ heI)
  let fn : Fin 5 → Fin 9 := ![a, b, c, d, e]
  have hfn : Function.Injective fn := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [fn, hab, hac, had, hae, hbc, hb_ne.1, hb_ne.2, hc_ne.1, hc_ne.2, hde,
        hab.symm, hac.symm, had.symm, hae.symm, hbc.symm, hb_ne.1.symm, hb_ne.2.symm,
        hc_ne.1.symm, hc_ne.2.symm, hde.symm]
  refine isContained_iff_exists_le_comap.mpr ⟨⟨fn, hfn⟩, ?_⟩
  intro i j hij
  refine ⟨fun h => hij.1 (hfn h), ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [fn, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at *
  · exact (hij.1 rfl).elim
  · exact (hij.2.1 ⟨rfl, rfl⟩).elim
  · exact (hij.2.2.2.1 ⟨rfl, rfl⟩).elim
  · exact hnad
  · exact hnae
  · exact (hij.2.2.1 ⟨rfl, rfl⟩).elim
  · exact (hij.1 rfl).elim
  · exact hind hbI hcI hbc
  · exact hind hbI hdI hb_ne.1
  · exact hind hbI heI hb_ne.2
  · exact (hij.2.2.2.2 ⟨rfl, rfl⟩).elim
  · exact hind hcI hbI hbc.symm
  · exact (hij.1 rfl).elim
  · exact hind hcI hdI hc_ne.1
  · exact hind hcI heI hc_ne.2
  · exact fun h => hnad h.symm
  · exact hind hdI hbI hb_ne.1.symm
  · exact hind hdI hcI hc_ne.1.symm
  · exact (hij.1 rfl).elim
  · exact hind hdI heI hde
  · exact fun h => hnae h.symm
  · exact hind heI hbI hb_ne.2.symm
  · exact hind heI hcI hc_ne.2.symm
  · exact hind heI hdI hde.symm
  · exact (hij.1 rfl).elim

private lemma embed_T5_from_indep5 (C : SimpleGraph (Fin 9))
    (S : Finset (Fin 9)) (hS : 5 ≤ S.card) (hind : C.IsIndepSet (S : Set (Fin 9))) :
    let T5 : SimpleGraph (Fin 5) :=
      { Adj := fun i j => i ≠ j ∧ ¬ (i = 0 ∧ j = 1) ∧ ¬ (i = 1 ∧ j = 0) ∧
          ¬ (i = 0 ∧ j = 2) ∧ ¬ (i = 2 ∧ j = 0)
        symm := ⟨by intro i j; aesop⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    T5 ⊑ Cᶜ := by
  intro T5
  let e := S.orderEmbOfCardLe hS
  refine isContained_iff_exists_le_comap.mpr ⟨e.toEmbedding, ?_⟩
  intro i j hij
  exact ⟨fun h => hij.1 (e.injective h),
    hind (S.orderEmbOfCardLe_mem hS i) (S.orderEmbOfCardLe_mem hS j) (fun h => hij.1 (e.injective h))⟩

private lemma T5_universal (C : SimpleGraph (Fin 9)) (ht : C.CliqueFree 3) :
    let T5 : SimpleGraph (Fin 5) :=
      { Adj := fun i j => i ≠ j ∧ ¬ (i = 0 ∧ j = 1) ∧ ¬ (i = 1 ∧ j = 0) ∧
          ¬ (i = 0 ∧ j = 2) ∧ ¬ (i = 2 ∧ j = 0)
        symm := ⟨by intro i j; aesop⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    T5 ⊑ Cᶜ := by
  intro T5
  classical
  by_cases h5 : ∃ v : Fin 9, 5 ≤ C.degree v
  · obtain ⟨v, hv⟩ := h5
    rw [← C.card_neighborFinset_eq_degree] at hv
    exact embed_T5_from_indep5 C (C.neighborFinset v) hv
      (by simpa [SimpleGraph.coe_neighborFinset] using C.isIndepSet_neighborSet_of_triangleFree ht v)
  · push_neg at h5
    by_cases h4 : ∃ v : Fin 9, C.degree v = 4
    · obtain ⟨v, hv⟩ := h4
      let I := C.neighborFinset v
      have hI : I.card = 4 := by rw [C.card_neighborFinset_eq_degree, hv]
      have hindI : C.IsIndepSet (I : Set (Fin 9)) := by
        simpa [I, SimpleGraph.coe_neighborFinset] using C.isIndepSet_neighborSet_of_triangleFree ht v
      have hvI : v ∉ I := C.notMem_neighborFinset_self v
      let W := (univ : Finset (Fin 9)) \ insert v I
      have hW : W.card = 4 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_insert_of_notMem hvI, hI]
      by_cases hex : ∃ a ∈ W, (I.filter (C.Adj a)).card ≤ 2
      · obtain ⟨a, haW, hdeg⟩ := hex
        have haI : a ∉ I := fun h => (Finset.mem_sdiff.mp haW).2 (Finset.mem_insert_of_mem h)
        exact embed_T5_from_indep4_and_ext C I hI hindI a haI hdeg
      · push_neg at hex
        have hvW : v ∉ W := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v I)
        refine embed_T5_from_indep5 C (insert v W) (by rw [Finset.card_insert_of_notMem hvW, hW]) ?_
        intro x hx y hy hne hxy
        simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with rfl | hxW
        · rcases hy with rfl | hyW
          · exact hne rfl
          · exact (Finset.mem_sdiff.mp hyW).2 (Finset.mem_insert_of_mem ((C.mem_neighborFinset x y).mpr hxy))
        · rcases hy with rfl | hyW
          · exact (Finset.mem_sdiff.mp hxW).2 (Finset.mem_insert_of_mem ((C.mem_neighborFinset y x).mpr hxy.symm))
          · have hcx := hex x hxW
            have hcy := hex y hyW
            have hcommon : ((I.filter (C.Adj x)) ∩ (I.filter (C.Adj y))).Nonempty := by
              apply Finset.card_pos.mp
              have hu : ((I.filter (C.Adj x)) ∪ (I.filter (C.Adj y))).card ≤ I.card :=
                Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
              have hadd := Finset.card_union_add_card_inter (I.filter (C.Adj x)) (I.filter (C.Adj y))
              omega
            obtain ⟨z, hz⟩ := hcommon
            have hzx := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
            have hzy := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
            exact (C.isIndepSet_neighborSet_of_triangleFree ht z) hzx.symm hzy.symm hne hxy
    · have hle3 : ∀ v : Fin 9, C.degree v ≤ 3 := fun v => by
        have := h5 v
        have hne4 : C.degree v ≠ 4 := fun h => h4 ⟨v, h⟩
        omega
      have hex2 : ∃ v : Fin 9, C.degree v ≤ 2 := by
        by_contra! hge3
        have hall3 : ∀ v : Fin 9, C.degree v = 3 := fun v => le_antisymm (hle3 v) (hge3 v)
        have hsum := C.sum_degrees_eq_twice_card_edges
        have h27 : ∑ v : Fin 9, C.degree v = 27 := by
          simp [hall3]
        omega
      obtain ⟨v, hv2⟩ := hex2
      let U := (univ : Finset (Fin 9)) \ insert v (C.neighborFinset v)
      have hU : 6 ≤ U.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_insert_of_notMem (C.notMem_neighborFinset_self v), C.card_neighborFinset_eq_degree]
        omega
      obtain ⟨x, hxU, y, hyU, z, hzU, hxy, hxz, hyz, hnxy, hnxz, hnyz⟩ :=
        indep_triple_of_card_ge_six C ht U hU
      have hnv (u : Fin 9) (hu : u ∈ U) : v ≠ u ∧ ¬ C.Adj v u := by
        have h := (Finset.mem_sdiff.mp hu).2
        simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at h
        exact ⟨Ne.symm h.1, h.2⟩
      have hvx := hnv x hxU
      have hvy := hnv y hyU
      have hvz := hnv z hzU
      let I : Finset (Fin 9) := {v, x, y, z}
      have hI : I.card = 4 := by
        simp [I, hvx.1, hvy.1, hvz.1, hxy, hxz, hyz]
      have hindI : C.IsIndepSet (I : Set (Fin 9)) := by
        intro p hp q hq hne hpq
        simp only [I, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
          first | exact hne rfl | exact hvx.2 hpq | exact hvx.2 hpq.symm |
            exact hvy.2 hpq | exact hvy.2 hpq.symm | exact hvz.2 hpq | exact hvz.2 hpq.symm |
            exact hnxy hpq | exact hnxy hpq.symm | exact hnxz hpq | exact hnxz hpq.symm |
            exact hnyz hpq | exact hnyz hpq.symm
      let W := (univ : Finset (Fin 9)) \ I
      have hW : W.card = 5 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hI]
      have hsum_le : ∑ w ∈ W, (I.filter (C.Adj w)).card ≤ 11 := by
        have hswap : ∑ w ∈ W, (I.filter (C.Adj w)).card = ∑ u ∈ I, (W.filter (C.Adj u)).card := by
          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
          by_cases h : C.Adj w u
          · simp [h, h.symm]
          · have h' : ¬ C.Adj u w := fun h' => h h'.symm
            simp [h, h']
        rw [hswap]
        have hle_deg : ∑ u ∈ I, (W.filter (C.Adj u)).card ≤ ∑ u ∈ I, C.degree u := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [← C.card_neighborFinset_eq_degree]
          exact Finset.card_le_card fun w hw => (C.mem_neighborFinset u w).mpr (Finset.mem_filter.mp hw).2
        have hI_sum : ∑ u ∈ I, C.degree u = C.degree v + C.degree x + C.degree y + C.degree z := by
          simp [I, hvx.1, hvy.1, hvz.1, hxy, hxz, hyz, add_assoc]
        have hx3 := hle3 x
        have hy3 := hle3 y
        have hz3 := hle3 z
        omega
      have hexW : ∃ a ∈ W, (I.filter (C.Adj a)).card ≤ 2 := by
        by_contra! hall
        have hge : 15 ≤ ∑ w ∈ W, (I.filter (C.Adj w)).card := by
          calc 15 = ∑ _w ∈ W, 3 := by simp [hW]
            _ ≤ ∑ w ∈ W, (I.filter (C.Adj w)).card := Finset.sum_le_sum fun w hw => hall w hw
        omega
      obtain ⟨a, haW, hdeg⟩ := hexW
      exact embed_T5_from_indep4_and_ext C I hI hindI a (Finset.mem_sdiff.mp haW).2 hdeg

private lemma le7_embed_T5 (G : SimpleGraph (Fin 5)) (hG : G.edgeSet.ncard ≤ 7) :
    let T5 : SimpleGraph (Fin 5) :=
      { Adj := fun i j => i ≠ j ∧ ¬ (i = 0 ∧ j = 1) ∧ ¬ (i = 1 ∧ j = 0) ∧
          ¬ (i = 0 ∧ j = 2) ∧ ¬ (i = 2 ∧ j = 0)
        symm := ⟨by intro i j; aesop⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    G ⊑ T5 := by
  intro T5
  classical
  have hGc : 3 ≤ Gᶜ.edgeFinset.card := by
    have hsum : G.edgeFinset.card + Gᶜ.edgeFinset.card = 10 := by
      have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rw [SimpleGraph.mem_edgeFinset] at he1 he2
        induction e using Sym2.inductionOn with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet] at he1 he2
          exact ((G.compl_adj a b).mp he2).2 he1
      have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph (Fin 5)).edgeFinset := by
        ext e
        induction e using Sym2.inductionOn with
        | _ a b =>
          simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            SimpleGraph.compl_adj, SimpleGraph.top_adj]
          by_cases hab : a = b
          · subst hab; simp
          · tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two,
        Fintype.card_fin]
      decide
    rw [edgeNumber] at hG
    omega
  have hdeg2 : ∃ u : Fin 5, 2 ≤ Gᶜ.degree u := by
    by_contra! hall
    have hsum := Gᶜ.sum_degrees_eq_twice_card_edges
    have hle5 : ∑ u : Fin 5, Gᶜ.degree u ≤ 5 := by
      calc ∑ u : Fin 5, Gᶜ.degree u ≤ ∑ _u : Fin 5, 1 :=
            Finset.sum_le_sum fun u _ => by have := hall u; omega
        _ = 5 := by simp
    omega
  obtain ⟨u, hu⟩ := hdeg2
  rw [← Gᶜ.card_neighborFinset_eq_degree] at hu
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp (by omega : 1 < (Gᶜ.neighborFinset u).card)
  have huv := (Gᶜ.mem_neighborFinset u v).mp hv
  have huw := (Gᶜ.mem_neighborFinset u w).mp hw
  have hrem : ((univ : Finset (Fin 5)) \ {u, v, w}).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h3 : ({u, v, w} : Finset (Fin 5)).card = 3 := by
      simp [huv.1, huw.1, hvw]
    omega
  obtain ⟨x, y, hxy, hrem_eq⟩ := Finset.card_eq_two.mp hrem
  have hx_ne : x ≠ u ∧ x ≠ v ∧ x ≠ w := by
    have h := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self x {y})).2
    simpa using h
  have hy_ne : y ≠ u ∧ y ≠ v ∧ y ≠ w := by
    have h := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
    simpa using h
  let fn : Fin 5 → Fin 5 := ![u, v, w, x, y]
  have hfn : Function.Injective fn := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [fn, huv.1, huw.1, hx_ne.1, hx_ne.2.1, hx_ne.2.2,
        hy_ne.1, hy_ne.2.1, hy_ne.2.2, huv.1.symm, huw.1.symm, hvw.symm, hxy.symm,
        hx_ne.1.symm, hx_ne.2.1.symm, hx_ne.2.2.symm, hy_ne.1.symm, hy_ne.2.1.symm, hy_ne.2.2.symm]
  let σ : Fin 5 ≃ Fin 5 := Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hfn)
  have h0 : σ 0 = u := rfl
  have h1 : σ 1 = v := rfl
  have h2 : σ 2 = w := rfl
  refine isContained_iff_exists_le_comap.mpr ⟨σ.symm.toEmbedding, ?_⟩
  intro i j hij
  refine ⟨fun h => hij.ne (σ.symm.injective h), ?_, ?_, ?_, ?_⟩
  · rintro ⟨hi, hj⟩
    have hi' : i = u := by simpa [h0] using congrArg σ hi
    have hj' : j = v := by simpa [h1] using congrArg σ hj
    exact huv.2 (hi' ▸ hj' ▸ hij)
  · rintro ⟨hi, hj⟩
    have hi' : i = v := by simpa [h1] using congrArg σ hi
    have hj' : j = u := by simpa [h0] using congrArg σ hj
    exact huv.2 (hi' ▸ hj' ▸ hij.symm)
  · rintro ⟨hi, hj⟩
    have hi' : i = u := by simpa [h0] using congrArg σ hi
    have hj' : j = w := by simpa [h2] using congrArg σ hj
    exact huw.2 (hi' ▸ hj' ▸ hij)
  · rintro ⟨hi, hj⟩
    have hi' : i = w := by simpa [h2] using congrArg σ hi
    have hj' : j = u := by simpa [h0] using congrArg σ hj
    exact huw.2 (hi' ▸ hj' ▸ hij.symm)

private lemma F_five_ge : 7 ≤ F 5 := by
  refine le_F (by decide) fun G hGc hGe => ?_
  rw [good_iff (by decide) hGc]
  intro C ht
  exact (le7_embed_T5 G hGe).trans (T5_universal C ht)

private lemma f_five_ge : 8 ≤ f 5 := by
  let T5 : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i ≠ j ∧ ¬ (i = 0 ∧ j = 1) ∧ ¬ (i = 1 ∧ j = 0) ∧
        ¬ (i = 0 ∧ j = 2) ∧ ¬ (i = 2 ∧ j = 0)
      symm := ⟨by intro i j; aesop⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let _ : DecidableRel T5.Adj := fun _ _ => inferInstanceAs (Decidable _)
  have hT5c : T5.Connected := radius T5 3 (by decide)
  have hT5card : T5.edgeSet.ncard = 8 := by rw [edgeNumber]; decide
  have hT5good : IsTriangleGood T5 := (good_iff (by decide) hT5c).mpr (fun C ht => T5_universal C ht)
  exact le_f_of_good T5 hT5c hT5card hT5good

-- ==================== Upper bounds on F(n) for n = 5..12 ====================

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private lemma F_five_le : F 5 ≤ 7 := by
  let G : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i ≠ j ∧ (533150 : ℕ).testBit ((min i j).val * 5 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i ≠ j ∧ (532626 : ℕ).testBit ((min i j).val * 5 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 9 → Fin 5 := ![0, 1, 1, 2, 2, 3, 3, 4, 4]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide)
    (R.comap group) (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private lemma F_six_le : F 6 ≤ 8 := by
  let G : SimpleGraph (Fin 6) :=
    { Adj := fun i j => i ≠ j ∧ (545360154 : ℕ).testBit ((min i j).val * 6 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (649195563651347488628968623064480 : ℕ).testBit ((min i j).val * 11 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 11 → Fin 11 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide)
    (R.comap group) (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private lemma F_seven_le : F 7 ≤ 11 := by
  let G : SimpleGraph (Fin 7) :=
    { Adj := fun i j => i ≠ j ∧ (235277854 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 13) :=
    { Adj := fun i j => i ≠ j ∧ (45674713929892103111903021731849029443312095648 : ℕ).testBit ((min i j).val * 13 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  apply blocks_upper (by decide) G (radius G 3 (by decide)) (by rw [edgeNumber]; decide)
    (R.comap group) (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private lemma F_eight_le : F 8 ≤ 11 := by
  let G : SimpleGraph (Fin 8) :=
    { Adj := fun i j => i ≠ j ∧ (36099853235266634 : ℕ).testBit ((min i j).val * 8 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i ≠ j ∧ (532626 : ℕ).testBit ((min i j).val * 5 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 15 → Fin 5 := ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide)
    (R.comap group) (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private lemma F_nine_le : F 9 ≤ 16 := by
  let G : SimpleGraph (Fin 9) :=
    { Adj := fun i j => i ≠ j ∧ (2363493607849974646870 : ℕ).testBit ((min i j).val * 9 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i ≠ j ∧ (532626 : ℕ).testBit ((min i j).val * 5 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 17 → Fin 5 := ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide)
    (R.comap group) (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private lemma F_ten_le : F 10 ≤ 18 := by
  let G : SimpleGraph (Fin 10) :=
    { Adj := fun i j => i ≠ j ∧ (619272841609893681163702414 : ℕ).testBit ((min i j).val * 10 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i ≠ j ∧ (532626 : ℕ).testBit ((min i j).val * 5 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 19 → Fin 5 := ![0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide)
    (R.comap group) (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private lemma F_eleven_le : F 11 ≤ 23 := by
  let G : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (649354097366536385312813346898726 : ℕ).testBit ((min i j).val * 11 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i ≠ j ∧ (532626 : ℕ).testBit ((min i j).val * 5 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 21 → Fin 5 := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide)
    (R.comap group) (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private lemma F_twelve_le : F 12 ≤ 23 := by
  let G : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (2722923671064814990385729468407340106006 : ℕ).testBit ((min i j).val * 12 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i ≠ j ∧ (532626 : ℕ).testBit ((min i j).val * 5 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 23 → Fin 5 := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide)
    (R.comap group) (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

-- ==================== Upper bounds on f(5), f(6), f(7) ====================

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private lemma f_five_le : f 5 ≤ 8 := by
  apply f_le_of_blocked (by decide)
  intro G _ hc
  let C : SimpleGraph (Fin 9) :=
    { Adj := fun i j => i ≠ j ∧ (2365794947265971925092 : ℕ).testBit ((min i j).val * 9 + (max i j).val) = true
      symm := ⟨fun i j v => ⟨v.1.symm, by simpa [min_comm j i, max_comm j i] using v.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel C.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  refine ⟨C, triangle_free_of_all C (by decide), density G C ?_ hc⟩
  let candidates := (univ : Finset (Fin 9)).powersetCard 5
  have check : candidates.filter (fun S => 8 < (Cᶜ.edgeFinset ∩ S.sym2).card) = ∅ := by decide +kernel
  intro S hs
  exact le_of_not_gt fun bad => by
    have hmem : S ∈ candidates.filter (fun T => 8 < (Cᶜ.edgeFinset ∩ T.sym2).card) :=
      Finset.mem_filter.mpr ⟨hs, bad⟩
    simpa only [check, Finset.notMem_empty] using hmem

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private lemma f_six_le : f 6 ≤ 12 := by
  apply f_le_of_blocked (by decide)
  intro G _ hc
  let C : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (649195563651347488628968623064480 : ℕ).testBit ((min i j).val * 11 + (max i j).val) = true
      symm := ⟨fun i j v => ⟨v.1.symm, by simpa [min_comm j i, max_comm j i] using v.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel C.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  refine ⟨C, triangle_free_of_all C (by decide), density G C ?_ hc⟩
  let candidates := (univ : Finset (Fin 11)).powersetCard 6
  have check : candidates.filter (fun S => 12 < (Cᶜ.edgeFinset ∩ S.sym2).card) = ∅ := by decide +kernel
  intro S hs
  exact le_of_not_gt fun bad => by
    have hmem : S ∈ candidates.filter (fun T => 12 < (Cᶜ.edgeFinset ∩ T.sym2).card) :=
      Finset.mem_filter.mpr ⟨hs, bad⟩
    simpa only [check, Finset.notMem_empty] using hmem

private lemma saturated {n h q : ℕ} (G : SimpleGraph (Fin n)) (B : SimpleGraph (Fin h))
    [DecidableRel B.Adj] (e : G.Copy B) (gsize : G.edgeSet.ncard = q)
    (bound : ∀ S ∈ (univ : Finset (Fin h)).powersetCard n, (B.edgeFinset ∩ S.sym2).card ≤ q) :
    ∃ S ∈ (univ : Finset (Fin h)).powersetCard n, (B.edgeFinset ∩ S.sym2).card = q ∧
      Nonempty (G ≃g B.induce (S : Set (Fin h))) := by
  classical
  let f := e.toEmbedding
  let S := (univ : Finset (Fin n)).map f
  have hs : S ∈ (univ : Finset (Fin h)).powersetCard n := by simp [S]
  let fn (i : Fin n) : (S : Set (Fin h)) := ⟨f i, mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩
  have fb : Function.Bijective fn := by
    constructor
    · intro i j eq
      exact f.injective (congrArg Subtype.val eq)
    · intro v
      obtain ⟨i, _, eq⟩ := mem_map.mp v.prop
      exact ⟨i, Subtype.ext eq⟩
  let σ := Equiv.ofBijective fn fb
  let T := B.induce (S : Set (Fin h))
  let D := T.comap σ
  let iso : D ≃g T := SimpleGraph.Iso.comap σ T
  have dcard : D.edgeFinset.card = (B.edgeFinset ∩ S.sym2).card := by
    calc
      _ = T.edgeFinset.card := iso.card_edgeFinset_eq
      _ = _ := by rw [← B.filter_edgeFinset_toFinset_subset, B.card_filter_edgeFinset_toFinset_subset]
  have sub : G ≤ D := fun _ _ h => e.toHom.map_rel' h
  have gc : G.edgeFinset.card = q := by rw [← edgeNumber]; exact gsize
  have eql : G = D := SimpleGraph.edgeFinset_inj.mp <| Finset.eq_of_subset_of_card_le
    (edgeFinset_mono sub) (by rw [gc, dcard]; exact bound S hs)
  refine ⟨S, hs, ?_, ?_⟩
  · exact le_antisymm (bound S hs) (gc ▸ ((Finset.card_le_card (edgeFinset_mono sub)).trans_eq dcard))
  · exact ⟨eql ▸ iso⟩

private lemma sq_eq {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (B : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel B.Adj] (e : G ≃g B) :
    (∑ v, G.degree v ^ 2) = ∑ w, B.degree w ^ 2 := by
  calc
    _ = ∑ i, B.degree (e i) ^ 2 := by simp
    _ = _ := e.toEquiv.sum_comp (fun i => B.degree i ^ 2)

private lemma measures {h : ℕ} (B : SimpleGraph (Fin h)) [DecidableRel B.Adj] (S : Finset (Fin h)) :
    (∑ v ∈ S, (S.filter (B.Adj v)).card) = 2 * (B.edgeFinset ∩ S.sym2).card ∧
    (∑ v ∈ S, (S.filter (B.Adj v)).card ^ 2) = ∑ v : S, (B.induce (S : Set (Fin h))).degree v ^ 2 := by
  let D := B.induce (S : Set (Fin h))
  have degree (v : S) : D.degree v = (S.filter (B.Adj v.val)).card := by
    let eqv : D.neighborSet v ≃ {x // x ∈ S.filter (B.Adj v.val)} :=
      { toFun := fun w => ⟨w.1.1, Finset.mem_filter.mpr ⟨w.1.2, w.2⟩⟩
        invFun := fun w => ⟨⟨w.1, (Finset.mem_filter.mp w.2).1⟩, (Finset.mem_filter.mp w.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (D.card_neighborSet_eq_degree v).symm.trans ((Fintype.card_congr eqv).trans (Fintype.card_coe _))
  constructor
  · calc
      _ = ∑ v : S, (S.filter (B.Adj v.val)).card := (Finset.sum_coe_sort S _).symm
      _ = ∑ v : S, D.degree v := Finset.sum_congr rfl (fun v _ => (degree v).symm)
      _ = 2 * D.edgeFinset.card := D.sum_degrees_eq_twice_card_edges
      _ = _ := by rw [← B.filter_edgeFinset_toFinset_subset, B.card_filter_edgeFinset_toFinset_subset]
  · calc
      _ = ∑ v : S, (S.filter (B.Adj v.val)).card ^ 2 := (Finset.sum_coe_sort S _).symm
      _ = _ := Finset.sum_congr rfl (fun v _ => congrArg (· ^ 2) (degree v).symm)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private lemma leftData7 :
  let leftHost : SimpleGraph (Fin 13) :=
    { Adj := fun i j => i ≠ j ∧ (45674714610467219645711623535978988764196899492 : ℕ).testBit ((min i j).val * 13 + (max i j).val) = true
      symm := ⟨fun i j v => ⟨v.1.symm, by simpa [min_comm j i, max_comm j i] using v.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel leftHost.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let B := leftHostᶜ
  let bad (S : Finset (Fin 13)) :=
    let v := ∑ a ∈ S, (S.filter (B.Adj a)).card
    !(decide (v < 34 ∨ (v = 34 ∧ (∑ a ∈ S, (S.filter (B.Adj a)).card ^ 2) = 172)))
  ((univ : Finset (Fin 13)).powersetCard 7).filter (fun S => bad S = true) = ∅ := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private lemma rightData7 :
  let rightHost : SimpleGraph (Fin 13) :=
    { Adj := fun i j => i ≠ j ∧ (45677501523083455278743916298545253931614405028 : ℕ).testBit ((min i j).val * 13 + (max i j).val) = true
      symm := ⟨fun i j v => ⟨v.1.symm, by simpa [min_comm j i, max_comm j i] using v.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel rightHost.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let B := rightHostᶜ
  let bad (S : Finset (Fin 13)) :=
    let v := ∑ a ∈ S, (S.filter (B.Adj a)).card
    !(decide (v < 34 ∨ (v = 34 ∧ (∑ a ∈ S, (S.filter (B.Adj a)).card ^ 2) ≤ 170)))
  ((univ : Finset (Fin 13)).powersetCard 7).filter (fun S => bad S = true) = ∅ := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma f_seven_le : f 7 ≤ 16 := by
  apply f_le_of_blocked (by decide)
  intro G0 hGc hGe
  obtain ⟨G, hGG0, _, hg⟩ := intermediate hGc (by decide) (by omega : 17 ≤ G0.edgeSet.ncard)
  suffices ∃ C : SimpleGraph (Fin 13), C.CliqueFree 3 ∧ ¬ G ⊑ Cᶜ by
    obtain ⟨C, tr, no⟩ := this
    have hsub : G ⊑ G0 := isContained_iff_exists_le_comap.mpr ⟨Function.Embedding.refl _, fun _ _ h => hGG0 h⟩
    exact ⟨C, tr, fun h => no (hsub.trans h)⟩
  let leftHost : SimpleGraph (Fin 13) :=
    { Adj := fun i j => i ≠ j ∧ (45674714610467219645711623535978988764196899492 : ℕ).testBit ((min i j).val * 13 + (max i j).val) = true
      symm := ⟨fun i j v => ⟨v.1.symm, by simpa [min_comm j i, max_comm j i] using v.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel leftHost.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  have leftBound : ∀ S ∈ (univ : Finset (Fin 13)).powersetCard 7,
      let B := leftHostᶜ
      let v := (B.edgeFinset ∩ S.sym2).card
      v < 17 ∨ (v = 17 ∧ (∑ v, (B.induce (S : Set (Fin 13))).degree v ^ 2) = 172) := by
    let B := leftHostᶜ
    let bad (S : Finset (Fin 13)) :=
      let v := ∑ a ∈ S, (S.filter (B.Adj a)).card
      !(decide (v < 34 ∨ (v = 34 ∧ (∑ a ∈ S, (S.filter (B.Adj a)).card ^ 2) = 172)))
    have check : ((univ : Finset (Fin 13)).powersetCard 7).filter (fun S => bad S = true) = ∅ := leftData7
    intro S hs
    have allowed : bad S = false := by
      by_contra! hy
      have hx : S ∈ ((univ : Finset (Fin 13)).powersetCard 7).filter (fun T => bad T = true) :=
        Finset.mem_filter.mpr ⟨hs, by simpa using hy⟩
      simp [check] at hx
    have ⟨total, moment⟩ := measures B S
    simp only [bad, Bool.not_eq_false', decide_eq_true_eq, total, moment] at allowed
    rcases allowed with small | ⟨tight, hval⟩
    · left; change (B.edgeFinset ∩ S.sym2).card < 17; omega
    · right; exact ⟨by change (B.edgeFinset ∩ S.sym2).card = 17; omega, hval⟩
  let rightHost : SimpleGraph (Fin 13) :=
    { Adj := fun i j => i ≠ j ∧ (45677501523083455278743916298545253931614405028 : ℕ).testBit ((min i j).val * 13 + (max i j).val) = true
      symm := ⟨fun i j v => ⟨v.1.symm, by simpa [min_comm j i, max_comm j i] using v.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel rightHost.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  have rightBound : ∀ S ∈ (univ : Finset (Fin 13)).powersetCard 7,
      let B := rightHostᶜ
      let v := (B.edgeFinset ∩ S.sym2).card
      v < 17 ∨ (v = 17 ∧ (∑ v, (B.induce (S : Set (Fin 13))).degree v ^ 2) ≤ 170) := by
    let B := rightHostᶜ
    let bad (S : Finset (Fin 13)) :=
      let v := ∑ a ∈ S, (S.filter (B.Adj a)).card
      !(decide (v < 34 ∨ (v = 34 ∧ (∑ a ∈ S, (S.filter (B.Adj a)).card ^ 2) ≤ 170)))
    have check : ((univ : Finset (Fin 13)).powersetCard 7).filter (fun S => bad S = true) = ∅ := rightData7
    intro S hs
    have allowed : bad S = false := by
      by_contra! hy
      have hx : S ∈ ((univ : Finset (Fin 13)).powersetCard 7).filter (fun T => bad T = true) :=
        Finset.mem_filter.mpr ⟨hs, by simpa using hy⟩
      simp [check] at hx
    have ⟨total, moment⟩ := measures B S
    simp only [bad, Bool.not_eq_false', decide_eq_true_eq, total, moment] at allowed
    rcases allowed with small | ⟨tight, hval⟩
    · left; change (B.edgeFinset ∩ S.sym2).card < 17; omega
    · right; exact ⟨by change (B.edgeFinset ∩ S.sym2).card = 17; omega, hval⟩
  classical
  by_cases hl : G ⊑ leftHostᶜ
  · refine ⟨rightHost, triangle_free_of_all rightHost (by decide), ?_⟩
    rintro ⟨r⟩
    obtain ⟨l⟩ := hl
    obtain ⟨S, hs, sc, ⟨iso⟩⟩ := saturated G leftHostᶜ l hg
      (fun s h => (leftBound s h).elim Nat.le_of_lt (fun z => z.1.le))
    obtain ⟨T, ht, tc, ⟨iso'⟩⟩ := saturated G rightHostᶜ r hg
      (fun s h => (rightBound s h).elim Nat.le_of_lt (fun z => z.1.le))
    have h₁ := ((leftBound S hs).resolve_left (by omega)).2
    have h₂ := ((rightBound T ht).resolve_left (by omega)).2
    have x := sq_eq _ _ iso
    have y := sq_eq _ _ iso'
    omega
  · exact ⟨leftHost, triangle_free_of_all leftHost (by decide), hl⟩

/-- Lower bounds at order six. -/
def H1 : Prop := 8 ≤ Erdos1182.F 6 ∧ 12 ≤ Erdos1182.f 6

/-- Remaining bounds at orders seven and eight. -/
def H2 : Prop :=
  11 ≤ Erdos1182.F 7 ∧ 16 ≤ Erdos1182.f 7 ∧ 11 ≤ Erdos1182.F 8 ∧ Erdos1182.f 8 = 20

/-- Remaining bounds at orders nine and ten. -/
def H3 : Prop :=
  16 ≤ Erdos1182.F 9 ∧ Erdos1182.f 9 = 27 ∧ 18 ≤ Erdos1182.F 10 ∧ Erdos1182.f 10 = 33

/-- Remaining bounds at orders eleven and twelve. -/
def H4 : Prop :=
  23 ≤ Erdos1182.F 11 ∧ Erdos1182.f 11 = 41 ∧ 23 ≤ Erdos1182.F 12 ∧ Erdos1182.f 12 = 49

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R3.H2 := by
  rintro ⟨hF6, hf6⟩ ⟨hF7, hf7, hF8, hf8⟩ ⟨hF9, hf9, hF10, hf10⟩ ⟨hF11, hf11, hF12, hf12⟩
  refine ⟨⟨F_two, F_three, le_antisymm F_five_le F_five_ge, le_antisymm F_six_le hF6,
    le_antisymm F_seven_le hF7, le_antisymm F_eight_le hF8, le_antisymm F_nine_le hF9,
    le_antisymm F_ten_le hF10, le_antisymm F_eleven_le hF11, le_antisymm F_twelve_le hF12⟩,
    ⟨f_two, f_three, le_antisymm f_five_le f_five_ge, le_antisymm f_six_le hf6,
    le_antisymm f_seven_le hf7, hf8, hf9, hf10, hf11, hf12⟩⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1
