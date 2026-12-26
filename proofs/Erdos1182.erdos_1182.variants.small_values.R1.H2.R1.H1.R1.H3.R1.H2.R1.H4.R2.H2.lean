import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R2

-- Credit: @rpwr021, assisted by GPT-6.3 Astra and Claude Opus 5.6.
-- The Ramsey lemmas adapt @AmitPinchasi's earlier reduction cited below.
/-!
Choose an independent six with degree sum at most 29. Four private neighbors
already suffice. Otherwise use p private columns and 10-2p double columns,
plus one double or triple when p=0. Routes checks a finite covering argument:
every allowed next column sends the current row, up to relabeling and taking
a submultiset, into the next layer or a blocked row. The residual domains are
valid for every labeling. The partial-row proof splits on undecided edges and
checks a mask embedding or independent seven on every branch. Neither the
search that found the tables nor any external solver is trusted by the proof.
-/


namespace E1182Low
open SimpleGraph Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0a723747191a53c100bc8de114dc15dbe94e76e/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean#L118-L303
-- Ramsey recursion from Erdos1182OrderTenSplit; retain the low-degree vertex below.
private lemma ramsey_step {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) {U : Finset V} {k m : ℕ}
    (hk : 1 ≤ k) (hcard : k + m ≤ U.card)
    (prev : ∀ W : Finset V, m ≤ W.card → ∃ I ⊆ W, I.card = k - 1 ∧ C.IsIndepSet (I : Set V)) :
    ∃ I ⊆ U, I.card = k ∧ C.IsIndepSet (I : Set V) := by
  by_cases hhigh : ∃ u ∈ U, k ≤ (U.filter (C.Adj u)).card
  · obtain ⟨u, _, hdeg⟩ := hhigh
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hdeg
    refine ⟨I, hIsub.trans (Finset.filter_subset _ _), hIcard, ?_⟩
    intro x hx y hy hne hadj
    exact C.isIndepSet_neighborSet_of_triangleFree ht u
      (Finset.mem_filter.mp (hIsub hx)).2 (Finset.mem_filter.mp (hIsub hy)).2 hne hadj
  · push Not at hhigh
    obtain ⟨u, hu⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    let W := (U.erase u).filter fun x => ¬ C.Adj u x
    have hpart : (U.erase u).filter (C.Adj u) ∪ W = U.erase u := by
      ext x
      simp only [W, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdis : Disjoint ((U.erase u).filter (C.Adj u)) W :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hsum : ((U.erase u).filter (C.Adj u)).card + W.card = (U.erase u).card := by
      rw [← Finset.card_union_of_disjoint hdis, hpart]
    have hsub_deg : (U.erase u).filter (C.Adj u) ⊆ U.filter (C.Adj u) :=
      Finset.filter_subset_filter _ (Finset.erase_subset u U)
    have hdeg_lt : ((U.erase u).filter (C.Adj u)).card < k :=
      (Finset.card_le_card hsub_deg).trans_lt (hhigh u hu)
    have herase : (U.erase u).card + 1 = U.card := Finset.card_erase_add_one hu
    have hWcard : m ≤ W.card := by omega
    obtain ⟨J, hJW, hJcard, hJind⟩ := prev W hWcard
    have huJ : u ∉ J := by
      intro huJ
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hJW huJ)).1).1 rfl
    refine ⟨insert u J, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · exact hu
      · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hJW hxJ)).1
    · rw [Finset.card_insert_of_notMem huJ, hJcard, Nat.sub_add_cancel hk]
    · intro x hx y hy hne hadj
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · rcases Finset.mem_insert.mp hy with rfl | hyJ
        · exact hne rfl
        · exact (Finset.mem_filter.mp (hJW hyJ)).2 hadj
      · rcases Finset.mem_insert.mp hy with rfl | hyJ
        · exact (Finset.mem_filter.mp (hJW hxJ)).2 hadj.symm
        · exact hJind hxJ hyJ hne hadj

private lemma exists_indep_one {V : Type*} [DecidableEq V] (C : SimpleGraph V) :
    ∀ W : Finset V, 1 ≤ W.card → ∃ I ⊆ W, I.card = 1 ∧ C.IsIndepSet (I : Set V) := by
  intro W hW
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  refine ⟨{w}, Finset.singleton_subset_iff.mpr hw, Finset.card_singleton w, ?_⟩
  intro x hx y hy hne _
  rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
  exact (hne (hx.trans hy.symm)).elim

private lemma exists_indep_two {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 3 ≤ W.card → ∃ I ⊆ W, I.card = 2 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 2 + 1 ≤ W.card by omega) (exists_indep_one C)

private lemma exists_indep_three {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 6 ≤ W.card → ∃ I ⊆ W, I.card = 3 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 3 + 3 ≤ W.card by omega) (exists_indep_two C ht)

private lemma exists_indep_four {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 9 ≤ W.card → ∃ I ⊆ W, I.card = 4 ∧ C.IsIndepSet (I : Set V) := by
  intro W hW
  obtain ⟨U, hUW, hU9⟩ := Finset.exists_subset_card_eq hW
  let e : Fin 9 ≃ U := Fintype.equivOfCardEq (by simp [hU9])
  let emb : Fin 9 ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  let G : SimpleGraph (Fin 9) := C.comap emb
  have hGt : G.CliqueFree 3 := by
    intro S hS
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
    exact C.isIndepSet_neighborSet_of_triangleFree ht (emb a) hab hac
      (emb.injective.ne (SimpleGraph.Adj.ne hbc)) hbc
  by_cases hdeg4 : ∃ v : Fin 9, 4 ≤ G.degree v
  · obtain ⟨v, hv⟩ := hdeg4
    have hncard : 4 ≤ (G.neighborFinset v).card := by rwa [G.card_neighborFinset_eq_degree v]
    obtain ⟨J, hJn, hJ4⟩ := Finset.exists_subset_card_eq hncard
    refine ⟨J.map emb, ?_, by rw [Finset.card_map, hJ4], ?_⟩
    · intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
      exact hUW (e k).2
    · intro x hx y hy hne hadj
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have hva : C.Adj (emb v) (emb a) := (G.mem_neighborFinset v a).mp (hJn ha)
      have hvb : C.Adj (emb v) (emb b) := (G.mem_neighborFinset v b).mp (hJn hb)
      exact C.isIndepSet_neighborSet_of_triangleFree ht (emb v) hva hvb hne hadj
  · push Not at hdeg4
    have hnot_all3 : ¬ ∀ v : Fin 9, G.degree v = 3 := by
      intro hall3
      have hs := G.sum_degrees_eq_twice_card_edges
      simp only [hall3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      omega
    push Not at hnot_all3
    obtain ⟨v, hv_ne3⟩ := hnot_all3
    have hv_le2 : G.degree v ≤ 2 := by
      have hv_lt4 := hdeg4 v
      omega
    let Z : Finset (Fin 9) := (insert v (G.neighborFinset v))ᶜ
    have hvn : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
    have hZ6 : 6 ≤ Z.card := by
      rw [Finset.card_compl, Finset.card_insert_of_notMem hvn, Fintype.card_fin,
        G.card_neighborFinset_eq_degree v]
      omega
    obtain ⟨K, hKZ, hK3, hKind⟩ := exists_indep_three G hGt Z hZ6
    have hvK : v ∉ K := fun h => (Finset.mem_compl.mp (hKZ h)) (Finset.mem_insert_self _ _)
    let J : Finset (Fin 9) := insert v K
    have hJ4 : J.card = 4 := by rw [Finset.card_insert_of_notMem hvK, hK3]
    have hJind : G.IsIndepSet (J : Set (Fin 9)) := by
      intro a ha b hb hne hadj
      rcases Finset.mem_insert.mp ha with hav | haK
      · subst a
        rcases Finset.mem_insert.mp hb with hbv | hbK
        · exact hne hbv.symm
        · exact (Finset.mem_compl.mp (hKZ hbK))
            (Finset.mem_insert_of_mem ((G.mem_neighborFinset v b).mpr hadj))
      · rcases Finset.mem_insert.mp hb with hbv | hbK
        · subst b
          exact (Finset.mem_compl.mp (hKZ haK))
            (Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hadj.symm))
        · exact hKind haK hbK hne hadj
    refine ⟨J.map emb, ?_, by rw [Finset.card_map, hJ4], ?_⟩
    · intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
      exact hUW (e k).2
    · intro x hx y hy hne hadj
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact hJind ha hb (fun h => hne (congrArg emb h)) hadj

lemma exists_indep_five {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 14 ≤ W.card → ∃ I ⊆ W, I.card = 5 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 5 + 9 ≤ W.card by omega) (exists_indep_four C ht)
end E1182Low

namespace E1182Low
open SimpleGraph Finset
open scoped Classical

lemma low_six (C : SimpleGraph (Fin 19)) (tri : C.CliqueFree 3)
    (deg : ∀ v, C.degree v ≤ 5) :
    ∃ A : Finset (Fin 19), A.card = 6 ∧ C.IsIndepSet (A : Set (Fin 19)) ∧
      ∑ a ∈ A, C.degree a ≤ 29 := by
  have low : ∃ v, C.degree v ≤ 4 := by
    by_contra! h
    have reg (v) : C.degree v = 5 := by have := deg v; have := h v; omega
    have hs := C.sum_degrees_eq_twice_card_edges
    simp only [reg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    omega
  obtain ⟨v,hv⟩ := low
  let Z := (insert v (C.neighborFinset v))ᶜ
  have many : 14 ≤ Z.card := by
    rw [show Z = (insert v (C.neighborFinset v))ᶜ from rfl, card_compl,
      card_insert_of_notMem (C.notMem_neighborFinset_self v), Fintype.card_fin,
      C.card_neighborFinset_eq_degree]
    omega
  obtain ⟨K,sub,hk,ind⟩ := exists_indep_five C tri Z many
  have nv : v ∉ K := fun h => mem_compl.mp (sub h) (mem_insert_self _ _)
  have away (b) (hb : b ∈ K) (e : C.Adj v b) : False :=
    mem_compl.mp (sub hb) (mem_insert_of_mem ((C.mem_neighborFinset v b).mpr e))
  refine ⟨insert v K, by rw [card_insert_of_notMem nv, hk], ?_, ?_⟩
  · intro i hi j hj ne e
    rcases mem_insert.mp hi with rfl | hiK
    · rcases mem_insert.mp hj with rfl | hj
      · exact ne rfl
      · exact away _ hj e
    · rcases mem_insert.mp hj with rfl | hj
      · exact away _ hiK e.symm
      · exact ind hiK hj ne e
  · have bound : ∑ x ∈ K, C.degree x ≤ ∑ _x ∈ K, (5 : ℕ) := sum_le_sum fun x _ => deg x
    rw [sum_const, hk, smul_eq_mul] at bound
    rw [sum_insert nv]
    omega

noncomputable def count (C : SimpleGraph (Fin 19)) (A : Finset (Fin 19)) (k : ℕ) : ℕ :=
  (Aᶜ.filter (fun b => (A.filter (C.Adj b)).card = k)).card

lemma outside_count (C : SimpleGraph (Fin 19)) (A : Finset (Fin 19)) (ha : A.card = 6)
    (ind : C.IsIndepSet (A : Set (Fin 19)))
    (no7 : ∀ I : Finset (Fin 19), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 19)))
    (total : ∑ a ∈ A, C.degree a ≤ 29) :
    10 ≤ 2 * count C A 1 + count C A 2 ∧
    (count C A 1 = 0 → 11 ≤ count C A 2 + count C A 3) := by
  let d (b : Fin 19) := (A.filter (C.Adj b)).card
  have pos (b) (hb : b ∈ Aᶜ) : 1 ≤ d b := by
    by_contra! h
    have empty := card_eq_zero.mp (show (A.filter (C.Adj b)).card = 0 by change d b = 0; omega)
    have away (a) (h : a ∈ A) (e : C.Adj b a) : False := by
      have hm : a ∈ A.filter (C.Adj b) := mem_filter.mpr ⟨h,e⟩
      rw [empty] at hm
      exact notMem_empty _ hm
    apply no7 (insert b A) (by rw [card_insert_of_notMem (mem_compl.mp hb), ha])
    intro i hi j hj ne e
    rcases mem_insert.mp hi with rfl | hiA
    · rcases mem_insert.mp hj with rfl | hj
      · exact ne rfl
      · exact away _ hj e
    · rcases mem_insert.mp hj with rfl | hj
      · exact away _ hiA e.symm
      · exact ind hiA hj ne e
  have cut : ∑ b ∈ Aᶜ, d b ≤ 29 := by
    have hd (b) : d b = ∑ a ∈ A, if C.Adj b a then 1 else (0 : ℕ) := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    simp_rw [hd]
    rw [sum_comm]
    refine le_trans (sum_le_sum ?_) total
    intro a _
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← C.card_neighborFinset_eq_degree]
    exact card_le_card fun b h => (C.mem_neighborFinset a b).mpr (mem_filter.mp h).2.symm
  have ht : Aᶜ.card = 13 := by rw [card_compl, ha, Fintype.card_fin]
  have indicator (k : ℕ) : (∑ b ∈ Aᶜ, if d b = k then 1 else (0 : ℕ)) = count C A k := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; rfl
  have packed : (∑ _b ∈ Aᶜ, (3 : ℕ)) ≤ ∑ b ∈ Aᶜ,
      (d b + 2 * (if d b = 1 then 1 else 0) + (if d b = 2 then 1 else 0)) := by
    apply sum_le_sum
    intro b hb
    have := pos b hb
    split_ifs <;> omega
  rw [sum_const, ht, smul_eq_mul, sum_add_distrib, sum_add_distrib, ← mul_sum,
    indicator, indicator] at packed
  have extra : (∑ _b ∈ Aᶜ, (4 : ℕ)) ≤ ∑ b ∈ Aᶜ,
      (d b + 3 * (if d b = 1 then 1 else 0) + 2 * (if d b = 2 then 1 else 0) +
        (if d b = 3 then 1 else 0)) := by
    apply sum_le_sum
    intro b hb
    have := pos b hb
    split_ifs <;> omega
  rw [sum_const, ht, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, indicator, indicator, indicator] at extra
  have cap : count C A 2 ≤ 13 := (card_filter_le _ _).trans ht.le
  omega

end E1182Low

namespace E1182Private
open Finset SimpleGraph
open scoped Classical

/-- Index pairs that must be nonadjacent when 0–3 are private vertices, `k + 4` is the
owner of `k`, and 8, 9 are the other two members of `A`. `N` lists the nonedges among 0–3. -/
def Absent (N : List (Fin 10 × Fin 10)) (i j : Fin 10) : Prop :=
  (4 ≤ i.val ∧ 4 ≤ j.val) ∨ (i.val < 4 ∧ 4 ≤ j.val ∧ j.val ≠ i.val + 4) ∨
  (j.val < 4 ∧ 4 ≤ i.val ∧ i.val ≠ j.val + 4) ∨ (i, j) ∈ N ∨ (j, i) ∈ N

instance (N : List (Fin 10 × Fin 10)) (i j : Fin 10) : Decidable (Absent N i j) := by
  unfold Absent; infer_instance

/-- Positions (0,2,3,5) for the cycle and (1,7,4,6) for its owners. -/
def cycleMap : Fin 10 → Fin 10 := ![0,4,1,2,6,3,7,5,8,9]
/-- Positions (0,1,2,5) for the claw, centre first, and (4,3,7,6) for its owners. -/
def clawMap : Fin 10 → Fin 10 := ![0,1,2,5,4,3,7,6,8,9]

set_option maxRecDepth 8192 in
lemma cycle_mask : ∀ i j : Fin 10, i < j →
    (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
    Absent [(0,2),(1,3)] (cycleMap i) (cycleMap j) := by decide +kernel

set_option maxRecDepth 8192 in
lemma claw_mask : ∀ i j : Fin 10, i < j →
    (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
    Absent [(1,3),(2,3)] (clawMap i) (clawMap j) := by decide +kernel

/-- Four private vertices with distinct owners fit the mask as soon as two of the
pairs among them, disjoint or sharing a vertex, are nonadjacent. -/
lemma place (C : SimpleGraph (Fin 19)) (A : Finset (Fin 19)) (ha : A.card = 6)
    (indA : C.IsIndepSet (A : Set (Fin 19))) (b o : Fin 4 → Fin 19)
    (hb : Function.Injective b) (ho : Function.Injective o)
    (hbA : ∀ k, b k ∉ A) (hoA : ∀ k, o k ∈ A)
    (hp : ∀ k, ∀ i ∈ A, C.Adj (b k) i → i = o k)
    (h : (¬ C.Adj (b 0) (b 2) ∧ ¬ C.Adj (b 1) (b 3)) ∨
      (¬ C.Adj (b 1) (b 3) ∧ ¬ C.Adj (b 2) (b 3))) :
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
      ¬ C.Adj (f i) (f j) := by
  have hsub : univ.image o ⊆ A := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := mem_image.mp hx
    exact hoA k
  have hrest : (A \ univ.image o).card = 2 := by
    rw [card_sdiff_of_subset hsub, card_image_of_injective _ ho, ha]; rfl
  obtain ⟨v, w, hvw, hrest⟩ := card_eq_two.mp hrest
  have hv : v ∈ A \ univ.image o := by simp [hrest]
  have hw : w ∈ A \ univ.image o := by simp [hrest]
  obtain ⟨hvA, hvo⟩ := mem_sdiff.mp hv
  obtain ⟨hwA, hwo⟩ := mem_sdiff.mp hw
  replace hvo : ∀ k, o k ≠ v := fun k e => hvo (e ▸ mem_image_of_mem o (mem_univ k))
  replace hwo : ∀ k, o k ≠ w := fun k e => hwo (e ▸ mem_image_of_mem o (mem_univ k))
  have hne : ∀ k, ∀ x ∈ A, b k ≠ x := fun k x hx e => hbA k (e ▸ hx)
  let g : Fin 10 → Fin 19 := ![b 0, b 1, b 2, b 3, o 0, o 1, o 2, o 3, v, w]
  have nd : [b 0, b 1, b 2, b 3, o 0, o 1, o 2, o 3, v, w].Nodup := by
    simp [hb.eq_iff, ho.eq_iff, hvo, hwo, hvw, hne _ _ (hoA _), hne _ _ hvA, hne _ _ hwA]
  have hg : Function.Injective g := by
    have := List.nodup_iff_injective_get.mp nd
    intro i j hij
    apply this
    revert hij
    fin_cases i <;> fin_cases j <;> exact id
  have gA : ∀ i : Fin 10, 4 ≤ i.val → g i ∈ A := by
    intro i hi
    fin_cases i <;> first | (exact absurd hi (by decide)) | exact hoA _ | exact hvA | exact hwA
  have cross : ∀ i j : Fin 10, i.val < 4 → 4 ≤ j.val → C.Adj (g i) (g j) →
      j.val = i.val + 4 := by
    intro i j hi hj hadj
    have key : ∀ k : Fin 10, k.val = i.val + 4 → g j = g k → j.val = i.val + 4 :=
      fun k hk e => hg e ▸ hk
    have hjA := gA j hj
    fin_cases i
    · exact key 4 rfl (hp 0 _ hjA hadj)
    · exact key 5 rfl (hp 1 _ hjA hadj)
    · exact key 6 rfl (hp 2 _ hjA hadj)
    · exact key 7 rfl (hp 3 _ hjA hadj)
    all_goals exact absurd hi (by decide)
  have absent : ∀ N : List (Fin 10 × Fin 10), (∀ e ∈ N, ¬ C.Adj (g e.1) (g e.2)) →
      ∀ i j, Absent N i j → ¬ C.Adj (g i) (g j) := by
    rintro N hN i j (⟨hi, hj⟩ | ⟨hi, hj, hij⟩ | ⟨hj, hi, hij⟩ | hm | hm) hadj
    · exact indA (gA i hi) (gA j hj) hadj.ne hadj
    · exact hij (cross i j hi hj hadj)
    · exact hij (cross j i hj hi hadj.symm)
    · exact hN _ hm hadj
    · exact hN _ hm hadj.symm
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨⟨g ∘ cycleMap, hg.comp (by decide)⟩, fun i j hij hbit => ?_⟩
    refine absent [(0,2),(1,3)] ?_ _ _ (cycle_mask i j hij hbit)
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact h1
    · exact h2
  · refine ⟨⟨g ∘ clawMap, hg.comp (by decide)⟩, fun i j hij hbit => ?_⟩
    refine absent [(1,3),(2,3)] ?_ _ _ (claw_mask i j hij hbit)
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact h1
    · exact h2

lemma triple (C : SimpleGraph (Fin 19)) (tri : C.CliqueFree 3) (x y z : Fin 19) :
    ¬ C.Adj x y ∨ ¬ C.Adj x z ∨ ¬ C.Adj y z := by
  by_contra! h
  exact tri {x, y, z} (is3Clique_triple_iff.mpr h)

/-- A triangle-free graph on four vertices lies in a four-cycle or a claw plus one edge. -/
lemma four_cycle_or_claw (C : SimpleGraph (Fin 19)) (tri : C.CliqueFree 3)
    (b : Fin 4 → Fin 19) : ∃ s : Fin 4 → Fin 4, Function.Injective s ∧
      ((¬ C.Adj (b (s 0)) (b (s 2)) ∧ ¬ C.Adj (b (s 1)) (b (s 3))) ∨
       (¬ C.Adj (b (s 1)) (b (s 3)) ∧ ¬ C.Adj (b (s 2)) (b (s 3)))) := by
  have aux : ∀ x y z w : Fin 4, Function.Injective ![x,z,y,w] →
      Function.Injective ![w,y,z,x] → Function.Injective ![z,y,w,x] →
      ¬ C.Adj (b x) (b y) → ∃ s : Fin 4 → Fin 4, Function.Injective s ∧
      ((¬ C.Adj (b (s 0)) (b (s 2)) ∧ ¬ C.Adj (b (s 1)) (b (s 3))) ∨
       (¬ C.Adj (b (s 1)) (b (s 3)) ∧ ¬ C.Adj (b (s 2)) (b (s 3)))) := by
    intro x y z w i1 i2 i3 hxy
    have hyx : ¬ C.Adj (b y) (b x) := fun h => hxy h.symm
    rcases triple C tri (b x) (b z) (b w) with h | h | h
    · exact ⟨_, i2, Or.inr ⟨hyx, fun e => h e.symm⟩⟩
    · exact ⟨_, i3, Or.inr ⟨hyx, fun e => h e.symm⟩⟩
    · exact ⟨_, i1, Or.inl ⟨hxy, h⟩⟩
  rcases triple C tri (b 0) (b 1) (b 2) with h | h | h
  · exact aux 0 1 2 3 (by decide) (by decide) (by decide) h
  · exact aux 0 2 1 3 (by decide) (by decide) (by decide) h
  · exact aux 1 2 0 3 (by decide) (by decide) (by decide) h

/-- Distinct private vertices have distinct owners, since otherwise replacing the common
owner by both of them gives seven independent vertices. -/
lemma owner_ne (C : SimpleGraph (Fin 19)) (A : Finset (Fin 19)) (ha : A.card = 6)
    (tri : C.CliqueFree 3)
    (no7 : ∀ I : Finset (Fin 19), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 19)))
    (indA : C.IsIndepSet (A : Set (Fin 19))) (x y a : Fin 19) (hxy : x ≠ y)
    (hx : x ∉ A) (hy : y ∉ A) (haA : a ∈ A) (hxa : C.Adj x a) (hya : C.Adj y a)
    (px : ∀ i ∈ A, C.Adj x i → i = a) (py : ∀ i ∈ A, C.Adj y i → i = a) : False := by
  have nxy : ¬ C.Adj x y := fun h => tri {x, y, a} (is3Clique_triple_iff.mpr ⟨h, hxa, hya⟩)
  refine no7 (insert x (insert y (A.erase a))) ?_ ?_
  · rw [card_insert_of_notMem (by simp [hxy, hx]), card_insert_of_notMem (by simp [hy]),
      card_erase_of_mem haA, ha]
  · have nx : ∀ i ∈ A.erase a, ¬ C.Adj x i := fun i hi h =>
      (mem_erase.mp hi).1 (px i (mem_erase.mp hi).2 h)
    have ny : ∀ i ∈ A.erase a, ¬ C.Adj y i := fun i hi h =>
      (mem_erase.mp hi).1 (py i (mem_erase.mp hi).2 h)
    intro i hi j hj hij hadj
    rw [mem_coe, mem_insert, mem_insert] at hi hj
    rcases hi with rfl | rfl | hi <;> rcases hj with rfl | rfl | hj
    · exact hij rfl
    · exact nxy hadj
    · exact nx j hj hadj
    · exact nxy hadj.symm
    · exact hij rfl
    · exact ny j hj hadj
    · exact nx i hi hadj.symm
    · exact ny i hi hadj.symm
    · exact indA (mem_of_mem_erase hi) (mem_of_mem_erase hj) hij hadj

theorem four_private (C : SimpleGraph (Fin 19)) (A : Finset (Fin 19)) (ha : A.card = 6)
    (tri : C.CliqueFree 3)
    (no7 : ∀ I : Finset (Fin 19), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 19)))
    (indA : C.IsIndepSet (A : Set (Fin 19)))
    (many : 4 ≤ (Aᶜ.filter (fun b => (A.filter (C.Adj b)).card = 1)).card) :
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
      ¬ C.Adj (f i) (f j) := by
  obtain ⟨B, hBs, hB⟩ := exists_subset_card_eq many
  let b : Fin 4 → Fin 19 := B.orderEmbOfFin hB
  have hb : Function.Injective b := (B.orderEmbOfFin hB).injective
  have hbm : ∀ k, b k ∉ A ∧ (A.filter (C.Adj (b k))).card = 1 := by
    intro k
    simpa using hBs (B.orderEmbOfFin_mem hB k)
  choose o ho using fun k => card_eq_one.mp (hbm k).2
  have hoA : ∀ k, o k ∈ A ∧ C.Adj (b k) (o k) := fun k =>
    mem_filter.mp (by rw [ho k]; exact mem_singleton_self _)
  have hp : ∀ k, ∀ i ∈ A, C.Adj (b k) i → i = o k := fun k i hi h =>
    mem_singleton.mp (ho k ▸ mem_filter.mpr ⟨hi, h⟩)
  have hoi : Function.Injective o := by
    intro k l hkl
    by_contra hne
    exact owner_ne C A ha tri no7 indA (b k) (b l) (o k) (hb.ne hne) (hbm k).1 (hbm l).1
      (hoA k).1 (hoA k).2 (hkl ▸ (hoA l).2) (hp k) (hkl ▸ hp l)
  obtain ⟨s, hs, h⟩ := four_cycle_or_claw C tri b
  exact place C A ha indA (b ∘ s) (o ∘ s) (hb.comp hs) (hoi.comp hs)
    (fun k => (hbm _).1) (fun k => (hoA _).1) (fun k => hp _) h

end E1182Private

namespace E1182Low
open SimpleGraph Finset
open scoped Classical

/-- Maximum degree five reduces to `closeCore`. There `P` and `Q` are only some of the
vertices with one and two neighbors in `A`; neither is assumed to contain all of them. -/
theorem low_bridge (C : SimpleGraph (Fin 19)) (tri : C.CliqueFree 3)
    (deg : ∀ v, C.degree v ≤ 5)
    (no7 : ∀ I : Finset (Fin 19), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 19)))
    (closeCore : ∀ A : Finset (Fin 19), A.card = 6 → C.IsIndepSet (A : Set (Fin 19)) →
      ∀ p : ℕ, p ≤ 3 → ∀ P Q : Finset (Fin 19), P.card = p → Q.card = 10 - 2 * p →
      (∀ b ∈ P, b ∉ A ∧ (A.filter (C.Adj b)).card = 1) →
      (∀ b ∈ Q, b ∉ A ∧ (A.filter (C.Adj b)).card = 2) →
      (p = 0 → ∃ x, x ∉ A ∧ x ∉ Q ∧
        ((A.filter (C.Adj x)).card = 2 ∨ (A.filter (C.Adj x)).card = 3)) →
      ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
        (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
        ¬ C.Adj (f i) (f j)) :
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
      ¬ C.Adj (f i) (f j) := by
  obtain ⟨A, ha, ind, total⟩ := low_six C tri deg
  obtain ⟨enough, extra⟩ := outside_count C A ha ind no7 total
  by_cases many : 4 ≤ count C A 1
  · exact E1182Private.four_private C A ha tri no7 ind many
  let D (k : ℕ) := Aᶜ.filter (fun b => (A.filter (C.Adj b)).card = k)
  have mem (k : ℕ) (b) (h : b ∈ D k) : b ∉ A ∧ (A.filter (C.Adj b)).card = k :=
    ⟨mem_compl.mp (mem_filter.mp h).1, (mem_filter.mp h).2⟩
  have hD (k : ℕ) : (D k).card = count C A k := rfl
  obtain ⟨Q, sub, hQ⟩ := exists_subset_card_eq
    (show 10 - 2 * count C A 1 ≤ (D 2).card by rw [hD]; omega)
  refine closeCore A ha ind (count C A 1) (by omega) (D 1) Q (hD 1) hQ (mem 1)
    (fun b hb => mem 2 b (sub hb)) fun zero => ?_
  have disj : Disjoint (D 2) (D 3) := disjoint_left.mpr fun b h2 h3 => by
    have := (mem 2 b h2).2
    have := (mem 3 b h3).2
    omega
  have more : Q.card < (D 2 ∪ D 3).card := by
    have := extra zero
    rw [card_union_of_disjoint disj, hD, hD, hQ]
    omega
  obtain ⟨x, hx, hxQ⟩ := exists_mem_notMem_of_card_lt_card more
  rcases mem_union.mp hx with h | h
  · exact ⟨x, (mem 2 x h).1, hxQ, Or.inl (mem 2 x h).2⟩
  · exact ⟨x, (mem 3 x h).1, hxQ, Or.inr (mem 3 x h).2⟩

end E1182Low

namespace E1182Low
open SimpleGraph Finset
open scoped Classical

/-- The neighbors of `b` among the six labels `a`, as a mask with bit `i` for `a i`. -/
noncomputable def code (C : SimpleGraph (Fin 19)) (a : Fin 6 ↪ Fin 19) (b : Fin 19) : ℕ :=
  ∑ i : Fin 6, if C.Adj (a i) b then 2 ^ i.val else 0

/-- Masks below 64 with one, two and three bits set. -/
def singles : List ℕ := [1,2,4,8,16,32]
def doubles : List ℕ := [3,5,6,9,10,12,17,18,20,24,33,34,36,40,48]
def triples : List ℕ := [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56]

def domains (p : ℕ) : List (List ℕ) :=
  List.replicate p singles ++ List.replicate (10 - 2 * p) doubles ++
    (if p = 0 then [doubles ++ triples] else [])

/-- All facts about six-bit masks used below, checked over the 64 Boolean vectors. -/
private lemma mask_facts : ∀ g : Fin 6 → Bool,
    (∑ i : Fin 6, if g i = true then 2 ^ i.val else 0) < 64 ∧
    (∀ i : Fin 6, (∑ i : Fin 6, if g i = true then 2 ^ i.val else 0).testBit i.val = g i) ∧
    ((univ.filter fun i => g i = true).card = 1 →
      (∑ i : Fin 6, if g i = true then 2 ^ i.val else 0) ∈ singles) ∧
    ((univ.filter fun i => g i = true).card = 2 →
      (∑ i : Fin 6, if g i = true then 2 ^ i.val else 0) ∈ doubles) ∧
    ((univ.filter fun i => g i = true).card = 3 →
      (∑ i : Fin 6, if g i = true then 2 ^ i.val else 0) ∈ triples) := by
  decide +kernel

private lemma code_eq (C : SimpleGraph (Fin 19)) (a : Fin 6 ↪ Fin 19) (b : Fin 19) :
    code C a b = ∑ i : Fin 6, if decide (C.Adj (a i) b) = true then 2 ^ i.val else 0 := by
  simp only [code, decide_eq_true_eq]

lemma code_lt (C : SimpleGraph (Fin 19)) (a : Fin 6 ↪ Fin 19) (b : Fin 19) :
    code C a b < 64 := by
  rw [code_eq]
  exact (mask_facts fun i => decide (C.Adj (a i) b)).1

lemma code_bit (C : SimpleGraph (Fin 19)) (a : Fin 6 ↪ Fin 19) (b : Fin 19) (i : Fin 6) :
    (code C a b).testBit i.val = true ↔ C.Adj (a i) b := by
  rw [code_eq, (mask_facts fun i => decide (C.Adj (a i) b)).2.1 i, decide_eq_true_eq]

/-- The number of neighbors of `b` in `A` determines which list contains its mask. -/
lemma code_mem (C : SimpleGraph (Fin 19)) (A : Finset (Fin 19)) (a : Fin 6 ↪ Fin 19)
    (hA : univ.map a = A) (b : Fin 19) :
    ((A.filter (C.Adj b)).card = 1 → code C a b ∈ singles) ∧
    ((A.filter (C.Adj b)).card = 2 → code C a b ∈ doubles) ∧
    ((A.filter (C.Adj b)).card = 3 → code C a b ∈ triples) := by
  have size : (A.filter (C.Adj b)).card =
      (univ.filter fun i => decide (C.Adj (a i) b) = true).card := by
    rw [← hA, filter_map, card_map]
    congr 1
    ext i
    simp [C.adj_comm b]
  rw [size, code_eq]
  exact (mask_facts fun i => decide (C.Adj (a i) b)).2.2

private lemma forall₂_replicate {α β : Type*} (R : α → β → Prop) (d : β) :
    ∀ l : List α, (∀ x ∈ l, R x d) → List.Forall₂ R l (List.replicate l.length d)
  | [], _ => List.Forall₂.nil
  | x :: l, h => List.Forall₂.cons (h x List.mem_cons_self)
      (forall₂_replicate R d l fun y hy => h y (List.mem_cons_of_mem x hy))

private lemma forall₂_append {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α}
    {m₁ m₂ : List β} (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) :
    List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact List.Forall₂.cons h ih

/-- The columns `bs` are chosen before the labelling `a` of `A`, so `a` may be permuted freely. -/
theorem encode (C : SimpleGraph (Fin 19)) (A : Finset (Fin 19)) (ha : A.card = 6)
    (p : ℕ) (P Q : Finset (Fin 19)) (hP : P.card = p) (hQ : Q.card = 10 - 2 * p)
    (one : ∀ b ∈ P, b ∉ A ∧ (A.filter (C.Adj b)).card = 1)
    (two : ∀ b ∈ Q, b ∉ A ∧ (A.filter (C.Adj b)).card = 2)
    (extra : p = 0 → ∃ x, x ∉ A ∧ x ∉ Q ∧
      ((A.filter (C.Adj x)).card = 2 ∨ (A.filter (C.Adj x)).card = 3)) :
    ∃ bs : List (Fin 19), bs.Nodup ∧ (∀ b ∈ bs, b ∉ A) ∧
      ∀ a : Fin 6 ↪ Fin 19, (∀ i, a i ∈ A) →
        List.Forall₂ (fun b dom => code C a b ∈ dom) bs (domains p) := by
  have onto (a : Fin 6 ↪ Fin 19) (inA : ∀ i, a i ∈ A) : univ.map a = A := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_map, ha]; rfl)
    obtain ⟨i, -, rfl⟩ := mem_map.mp hx
    exact inA i
  have fP (a : Fin 6 ↪ Fin 19) (hA : univ.map a = A) : List.Forall₂ (fun b dom => code C a b ∈ dom) P.toList
      (List.replicate p singles) := by
    have := forall₂_replicate (fun b dom => code C a b ∈ dom) singles P.toList
      fun b hb => (code_mem C A a hA b).1 (one b (mem_toList.mp hb)).2
    rwa [length_toList, hP] at this
  have fQ (a : Fin 6 ↪ Fin 19) (hA : univ.map a = A) : List.Forall₂ (fun b dom => code C a b ∈ dom) Q.toList
      (List.replicate (10 - 2 * p) doubles) := by
    have := forall₂_replicate (fun b dom => code C a b ∈ dom) doubles Q.toList
      fun b hb => (code_mem C A a hA b).2.1 (two b (mem_toList.mp hb)).2
    rwa [length_toList, hQ] at this
  by_cases zero : p = 0
  · obtain ⟨x, hxA, hxQ, hx⟩ := extra zero
    have hP0 : P = ∅ := card_eq_zero.mp (hP.trans zero)
    refine ⟨P.toList ++ Q.toList ++ [x], ?_, ?_, fun a inA => ?_⟩
    · have : (Q.toList ++ [x]).Nodup :=
        List.nodup_append.mpr ⟨Q.nodup_toList, List.nodup_singleton x, fun b hb c hc e =>
          hxQ (List.mem_singleton.mp hc ▸ e ▸ mem_toList.mp hb)⟩
      simpa [hP0] using this
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_append.mp hb with hb | hb
        · exact (one b (mem_toList.mp hb)).1
        · exact (two b (mem_toList.mp hb)).1
      · exact List.mem_singleton.mp hb ▸ hxA
    · have hA := onto a inA
      rw [domains, if_pos zero]
      refine forall₂_append (forall₂_append (fP a hA) (fQ a hA)) (List.Forall₂.cons ?_ List.Forall₂.nil)
      rcases hx with h | h
      · exact List.mem_append_left _ ((code_mem C A a hA x).2.1 h)
      · exact List.mem_append_right _ ((code_mem C A a hA x).2.2 h)
  · refine ⟨P.toList ++ Q.toList, ?_, ?_, fun a inA => ?_⟩
    · refine List.nodup_append.mpr ⟨P.nodup_toList, Q.nodup_toList, fun b hb c hc e => ?_⟩
      have h1 := (one b (mem_toList.mp hb)).2
      have h2 := (two c (mem_toList.mp hc)).2
      rw [e] at h1
      omega
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact (one b (mem_toList.mp hb)).1
      · exact (two b (mem_toList.mp hb)).1
    · rw [domains, if_neg zero, List.append_nil]
      exact forall₂_append (fP a (onto a inA)) (fQ a (onto a inA))

end E1182Low

namespace E1182Low
open SimpleGraph Finset
open scoped Classical

/-- A sublist up to order of mapped values comes from distinct columns, in the order of `r`. -/
private lemma subperm_columns (f : Fin 19 → ℕ) (bs : List (Fin 19)) (nd : bs.Nodup)
    (r : List ℕ) (sub : List.Subperm r (bs.map f)) :
    ∃ cs : List (Fin 19), cs.Nodup ∧ (∀ b ∈ cs, b ∈ bs) ∧ r = cs.map f := by
  obtain ⟨l, hl, hs⟩ := sub
  obtain ⟨ds, hds, rfl⟩ := List.sublist_map_iff.mp hs
  have h : Relation.Comp (fun x y => x = List.map f y) (fun x y => x.Perm y) r ds := by
    rw [List.eq_map_comp_perm]
    exact hl.symm
  obtain ⟨cs, hr, hc⟩ := h
  exact ⟨cs, hc.nodup_iff.mpr (hds.nodup nd), fun b hb => hds.subset (hc.mem_iff.mp hb), hr⟩

/-- Label `A` by 0–5 and columns with codes `r` by the next `r.length` positions. -/
theorem realize (C : SimpleGraph (Fin 19)) (A : Finset (Fin 19))
    (indA : C.IsIndepSet (A : Set (Fin 19))) (a : Fin 6 ↪ Fin 19) (ha : ∀ i, a i ∈ A)
    (bs : List (Fin 19)) (nd : bs.Nodup) (out : ∀ b ∈ bs, b ∉ A) (r : List ℕ)
    (sub : List.Subperm r (bs.map (code C a))) :
    ∃ lab : Fin 19 ↪ Fin 19,
      (∀ i j : Fin 19, i.val < 6 → j.val < 6 → ¬ C.Adj (lab i) (lab j)) ∧
      (∀ i j : Fin 19, i.val < 6 → 6 ≤ j.val → j.val < 6 + r.length →
        (C.Adj (lab i) (lab j) ↔ (r[j.val - 6]?.getD 0).testBit i.val = true)) := by
  obtain ⟨cs, hcs, mem, rfl⟩ := subperm_columns (code C a) bs nd r sub
  let L : List (Fin 19) := List.ofFn a ++ cs
  have hL : L.length = 6 + cs.length := by
    rw [List.length_append, List.length_ofFn]
  have ndL : L.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_ofFn.mpr a.injective, hcs, fun x hx y hy e => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact out y (mem y hy) (e ▸ ha i)
  let s : Finset (Fin 19) := univ.filter fun i => i.val < L.length
  have inj : Set.InjOn (fun i : Fin 19 => L.getD i.val 0) s := by
    intro i hi j hj e
    have hi' : i.val < L.length := (mem_filter.mp hi).2
    have hj' : j.val < L.length := (mem_filter.mp hj).2
    simp only [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at e
    exact Fin.ext ((ndL.getElem_inj_iff).mp e)
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq
    (t := (univ : Finset (Fin 19))) (by simp) (subset_univ _) inj
  let lab : Fin 19 ↪ Fin 19 := g.toEmbedding.trans (Function.Embedding.subtype _)
  have left (i : Fin 19) (hi : i.val < 6) : lab i = a ⟨i.val, hi⟩ := by
    have hiL : i.val < L.length := by omega
    refine (hg i (mem_filter.mpr ⟨mem_univ _, hiL⟩)).trans ?_
    have hi' : i.val < (List.ofFn a).length := by rwa [List.length_ofFn]
    rw [List.getD_eq_getElem _ _ hiL, List.getElem_append_left hi', List.getElem_ofFn]
  have right (j : Fin 19) (hj : 6 ≤ j.val) (hj' : j.val - 6 < cs.length) :
      lab j = cs[j.val - 6] := by
    have hjL : j.val < L.length := by omega
    refine (hg j (mem_filter.mpr ⟨mem_univ _, hjL⟩)).trans ?_
    have hj6 : (List.ofFn a).length ≤ j.val := by rwa [List.length_ofFn]
    rw [List.getD_eq_getElem _ _ hjL, List.getElem_append_right hj6]
    simp only [List.length_ofFn]
  refine ⟨lab, fun i j hi hj hadj => ?_, fun i j hi hj hj' => ?_⟩
  · rw [left i hi, left j hj] at hadj
    exact indA (ha _) (ha _) hadj.ne hadj
  · rw [List.length_map] at hj'
    have hk : j.val - 6 < cs.length := by omega
    rw [left i hi, right j hj hk, List.getElem?_map, List.getElem?_eq_getElem hk]
    exact (code_bit C a cs[j.val - 6] ⟨i.val, hi⟩).symm

end E1182Low

namespace Routes
abbrev Row := List ℕ
abbrev Layer := List (Row × ℕ)

def pick (p i : ℕ) := ((p >>> (3*i)) % 8) % 6

def valid (p : ℕ) : Bool :=
  (List.range 6).all fun i => (List.range i).all fun j => pick p i != pick p j

def renameCol (p m : ℕ) : ℕ :=
  ((m >>> pick p 0) % 2) + ((m >>> pick p 1) % 2) * 2 + ((m >>> pick p 2) % 2) * 4 +
  ((m >>> pick p 3) % 2) * 8 + ((m >>> pick p 4) % 2) * 16 + ((m >>> pick p 5) % 2) * 32

def sub : Row → Row → Bool
  | [], _ => true
  | x::xs, ys => ys.contains x && sub xs (ys.erase x)

def jump (targets : List Row) (r : Row) (w : ℕ) : Bool :=
  let p := (w >>> 8) % 262144
  valid p && match targets[w % 256]? with
  | none => false
  | some t => sub t (r.map (renameCol p))

def route (targets : List Row) (r : Row) : Row → ℕ → Bool
  | [], _ => true
  | d::ds, w => jump targets (d::r) w && route targets r ds (w >>> 26)

def checkLayer (xs : List Row) (here next : Layer) (d : Row) : Bool :=
  here.all fun r => route (next.map Prod.fst ++ xs) r.1 d r.2

end Routes

namespace Routes
open E1182Low
open scoped Classical
abbrev V := Fin 19
abbrev Six := Fin 6 ↪ V

def Reach (C : SimpleGraph V) (A : Finset V) (l : List V) (r : Row) : Prop :=
  ∃ a : Six, (∀ i, a i ∈ A) ∧ List.Subperm r (l.map (code C a))

lemma sub_sound (x y : Row) (h : sub x y = true) : List.Subperm x y := by
  induction x generalizing y with
  | nil => exact (List.nil_sublist _).subperm
  | cons a xs ih =>
    rw [sub, Bool.and_eq_true, List.contains_iff_mem] at h
    exact ((List.subperm_cons a).mpr (ih _ h.2)).trans (List.perm_cons_erase h.1).symm.subperm

def idx (p : ℕ) (i : Fin 6) : Fin 6 := ⟨pick p i.val, Nat.mod_lt _ (by decide)⟩

lemma inj (p : ℕ) (h : valid p = true) : Function.Injective (idx p) := by
  have aux (i j : Fin 6) (lt : j < i) : idx p i ≠ idx p j := by
    have hn := List.all_eq_true.mp (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)) j.val
      (List.mem_range.mpr lt)
    exact fun he => bne_iff_ne.mp hn (congrArg Fin.val he)
  intro i j e
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (aux j i lt e.symm).elim
  · exact eq
  · exact (aux i j gt e).elim

lemma rename_code (C : SimpleGraph V) (a : Six) (p : ℕ) (h : valid p = true) (b : V) :
    renameCol p (code C a b) = code C ((⟨idx p,inj p h⟩ : Fin 6 ↪ Fin 6).trans a) b := by
  have aux (i : Fin 6) : (code C a b >>> pick p i.val) % 2 =
      if C.Adj (a (idx p i)) b then 1 else 0 := by
    rw [Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit]
    change ((code C a b).testBit (idx p i).val).toNat = _
    split
    · rename_i hp; rw [(code_bit _ _ _ _).mpr hp]; rfl
    · rename_i hn; rw [Bool.eq_false_iff.mpr (fun he => hn ((code_bit _ _ _ _).mp he))]; rfl
  have sum : code C ((⟨idx p,inj p h⟩ : Fin 6 ↪ Fin 6).trans a) b =
      ∑ i : Fin 6, ((code C a b >>> pick p i.val) % 2) * 2 ^ i.val := by
    unfold code at *
    apply Finset.sum_congr rfl
    intro i _
    rw [aux i]
    change (if C.Adj (a (idx p i)) b then _ else _) = _
    split <;> simp
  rw [sum]
  simp [Fin.sum_univ_succ, renameCol, add_assoc]

lemma map_sub {x y : Row} (h : List.Subperm x y) (p : ℕ) :
    List.Subperm (x.map (renameCol p)) (y.map (renameCol p)) := by
  obtain ⟨z, hz, hs⟩ := List.subperm_iff.mp h
  exact List.subperm_iff.mpr ⟨_, hz.map _, hs.map _⟩

lemma jump_sound {C : SimpleGraph V} {A : Finset V} {l : List V} {r : Row} {w : ℕ}
    {targets : List Row} (hr : Reach C A l r) (h : jump targets r w = true) :
    ∃ t ∈ targets, Reach C A l t := by
  obtain ⟨a,ha,subr⟩ := hr
  unfold jump at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  let p := (w >>> 8) % 262144
  have hv : valid p = true := h.1
  have hc := h.2
  split at hc
  · contradiction
  · rename_i t ht
    refine ⟨t,List.mem_of_getElem? ht,(⟨idx p,inj p hv⟩ : Fin 6 ↪ Fin 6).trans a,
      fun i => ha _, ?_⟩
    have hh := (sub_sound _ _ hc).trans (map_sub subr p)
    rw [List.map_map] at hh
    have he : renameCol p ∘ code C a = code C ((⟨idx p,inj p hv⟩ : Fin 6 ↪ Fin 6).trans a) :=
      funext (rename_code C a p hv)
    rwa [he] at hh

lemma route_sound {targets : List Row} {r ds : Row} {w d : ℕ}
    (h : route targets r ds w = true) (hd : d ∈ ds) : ∃ k, jump targets (d::r) k = true := by
  induction ds generalizing w with
  | nil => contradiction
  | cons x xs ih =>
    rw [route, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hd with rfl | ht
    · exact ⟨_, h.1⟩
    · exact ih h.2 ht

inductive Walk (ban : List Row) : List Row → List Row → Prop
  | nil : Walk ban [] []
  | more (here next : Layer) (d : Row) {ds : List Row}
      (ok : checkLayer ban here next d = true) (rest : Walk ban (next.map Prod.fst) ds) :
      Walk ban (here.map Prod.fst) (d::ds)

lemma walk_sound {ban rs ds : List Row} (walk : Walk ban rs ds) (C : SimpleGraph V)
    (A : Finset V) (l bs : List V)
    (allowed : ∀ a : Six, (∀ i, a i ∈ A) → List.Forall₂ (fun b dom => code C a b ∈ dom) bs ds)
    (start : ∃ r ∈ rs, Reach C A l r) :
    ∃ t ∈ ban, Reach C A (bs.reverse ++ l) t := by
  induction walk generalizing l bs with
  | nil => obtain ⟨r,h,_⟩ := start; contradiction
  | more here next d ok _ ih =>
    obtain ⟨r,h, a, ha, subr⟩ := start
    obtain ⟨⟨r,w⟩,hw,rfl⟩ := List.mem_map.mp h
    cases bs with
    | nil => cases allowed a ha
    | cons b bs =>
      have hd := (List.forall₂_cons.mp (allowed a ha)).1
      have rr : Reach C A (b::l) (code C a b :: r) := ⟨a,ha,(List.subperm_cons _).mpr subr⟩
      obtain ⟨k,hk⟩ := route_sound (List.all_eq_true.mp ok _ hw) hd
      obtain ⟨t,ht,hrt⟩ := jump_sound rr hk
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      rcases List.mem_append.mp ht with mem|bad
      · exact ih _ bs (fun a h => (List.forall₂_cons.mp (allowed a h)).2) ⟨t,mem,hrt⟩
      · obtain ⟨e,he,hs⟩ := hrt
        refine ⟨t,bad,e,he, ?_⟩
        rw [List.map_append]
        exact hs.trans (List.sublist_append_right _ _).subperm
end Routes

namespace Routes
def blocked : List Row := [[1,1],
[1,3,3],
[3,3,3],
[1,2,3,4],
[1,2,3,5],
[1,2,4,9],
[1,2,5,9],
[1,3,5,9],
[3,3,5,5],
[3,3,5,6],
[3,3,5,9],
[1,2,4,24,24],
[1,2,5,12,12],
[1,2,12,12,20],
[1,3,5,10,10],
[1,6,6,10,20],
[3,5,9,17,33],
[1,2,5,6,12,24,40],
[1,2,5,6,12,48,48],
[1,2,5,10,12,20,36],
[1,2,5,10,12,20,40],
[1,2,5,10,12,48,48],
[1,2,5,10,20,24,36],
[1,2,5,10,20,24,48],
[1,3,5,6,10,12,18],
[1,3,5,6,10,18,36],
[1,3,5,10,12,18,34],
[1,3,5,10,12,18,36],
[1,3,5,10,12,18,40],
[1,3,6,10,12,20,36],
[1,3,6,10,12,20,40],
[1,2,3,12,20,24,36,40],
[1,2,5,6,12,20,40,48],
[1,2,5,12,20,24,36,40],
[1,2,5,12,20,24,40,48],
[1,2,12,20,24,36,40,48],
[1,3,5,6,10,18,24,40],
[1,3,5,6,10,18,40,40],
[1,3,5,6,10,18,40,48],
[1,3,5,6,10,20,24,40],
[1,3,5,6,10,20,40,40],
[1,3,5,6,10,24,48,48],
[1,3,5,10,12,18,20,24],
[1,3,5,10,12,18,48,48],
[1,3,5,10,12,24,40,48],
[1,3,5,10,12,24,48,48],
[1,3,5,10,18,24,34,40],
[1,3,5,10,18,24,36,40],
[1,3,5,10,18,24,40,48],
[1,3,5,10,18,36,40,48],
[1,3,5,10,20,24,40,48],
[1,3,6,10,12,18,36,48],
[1,3,6,10,12,18,48,48],
[1,3,6,10,18,36,40,48],
[1,3,6,10,20,24,36,40],
[1,3,6,12,20,24,36,40],
[1,6,10,12,18,20,34,36],
[1,6,10,12,18,20,34,40],
[3,3,5,10,12,20,24,36],
[3,3,5,12,20,24,36,40],
[3,5,6,9,10,12,17,34],
[3,5,6,9,10,17,18,36],
[3,5,6,9,10,17,20,34],
[3,5,6,9,10,17,34,48],
[3,5,6,9,10,17,36,48],
[3,5,6,9,17,34,40,48],
[3,3,5,10,20,20,40,40,48],
[3,5,9,18,20,24,34,36,40],
[3,5,6,9,10,12,17,18,20,24,3],
[3,5,6,9,10,12,17,18,20,24,33],
[3,5,6,9,10,12,17,18,20,24,7],
[3,5,6,9,10,12,17,18,20,24,35]]
def moves1 : Row := [1,2,4,8,16,32]
def moves2 : Row := [3,5,6,9,10,12,17,18,20,24,33,34,36,40,48]
def moves4 : Row := [3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56]
def layer0_0 : Layer := [([],0x1a22c00888ac02322a008d0a402346800a888c02b22200ad08402b46000b086802c41900b116002c61100b194002c68800)]
def layer0_1 : Layer := [([3],0x1ab08028ab200a3a88028d50406354801aa3200ab88802ad40406b50801b1a200ac4c101b132006c68101b1a2006c68800)]
def layer0_2 : Layer := [([3,3],0x1ab08018ab20063a88018d50402354800aa32006b88801ad40402b50800b1a2006c4c100b132002c68100b1a2002c68809),
([3,5],0x1d8880595a20163a50048ea20123a8803b1a2016b85004ae22012b88803b194012c68804b1a200ec68802b194002c68800),
([3,12],0x2c688068454c16115a058d50416354805a444c16911a05ad40416b50805b086806c41904b116012c61104b194012c68801)]
def layer0_3 : Layer := [([3,3,5],0x1d8880295a200a3a88018ea20023a8819b1a200ab88801ae22002b88819b1a2006c68800b1a2066c68818b1a205ec68811),
([3,3,12],0x2c6880595320125688048d5040a354802b132012c68804ad4040ab50802b1a200ec4c101b132006c68101b1a2006c68811),
([3,5,6],0x1d8880795a201e3a42068ea041a3a8806b1a201eb84206ae2041ab88806b19081ac68106b1a201ac61118b194062c68818),
([3,5,9],0x2c6880a951602656500995a2026568808b116026c65009b1a2026c68808b0b401ac4c806b116066c68806b194066c68819),
([3,5,10],0x2c6880d953043256880c8ab04263a8809b130432c6880caa30426b88809b1a202ec41901b13201ac68106b194006c68800),
([3,5,24],0x2b8880eb1a203a3a500d8ea20363a880aa888c12b3020cad40432b46009b0b0832c4c10cb116026c68807b19400ac68802),
([3,12,48],0x1a22c05222ac3488ea0d6a0a435a8680d22a8c348ae20d6a88435aa600db086816c4190db116036c6110db194036c68805)]
def layer0_4 : Layer := [([3,3,5,10],0x2c6880295304065688018ab04963a8825b130406c68801aa30496b88825b1a2002c4c123b132092c68125b1a208ec6881d),
([3,3,5,12],0x2c6880695a20165688048ea20063a8825b1a2016c68804ae22006b88825b1a200ec68800b1a2096c68824b1a208ec6881d),
([3,3,5,24],0x2b88808b1a20223a88068ea200a3a8825b1a201eb88805ad40406b88825b1a2016c4c101b1a2096c68824b1a208ec6881d),
([3,3,12,12],0x2c688098454c1e115a078d5041e354807a444c1e911a07ad4041eb50807b086876c4c103b13200ec68103b1a200ec6881d),
([3,3,12,20],0x2b8880cb1a2032c6880b8d50422354808b1a202a90e207ad40416b50805a44681ec4c105b132016c68104b1a2012c6881d),
([3,3,12,48],0x1ab08098ab20323a880c6a50419a94806aa32032b8880c6ac0419ab0806b1a2026c4c106b13201ac68106b1a201ac6881d),
([3,5,6,9],0x2c6881195a204256500f95a203e56880eb1a2042c6500fb1a203ec6880eb194036c6880db116096c61124b194096c68825),
([3,5,6,24],0x2b88812b1a204a3a42118ea04463a8811a888c2ab84210ae20442b88810b190842c68110b1a2042c61124b194092c68824),
([3,5,9,17],0x2b46013b11604ec65013b1a204ec6882ba8c603ab3100ead4203a96a025b0b403ac4c80ea626096c6880ea634096a8c825),
([3,5,9,18],0x2c68817b13205ac68816b1a2056568813b132052c68814ad08412b5080eb0b4042c4c80fb116096c6880fb194096c68825),
([3,5,9,48],0x1a22c0b951605e56501795a205e346813b11605ec65017b1a205eb46013b0b4046c4c811b116096c68811b194096c68825),
([3,5,10,12],0x2c6881882a2c521ac2148ab04523a8814a222c5298c214aa30452b88814b086802c41900b116036c6110db194002c68800),
([3,5,10,20],0x2b8501ab1a20699b02178ab045e3a8816b1a2066b22205a9c0452b31010a630852c41905b132042c6110fae14006c68801),
([3,5,10,48],0x1a22c0c8a8646a3a501a89d045a354816aa0646ab8501aa9c045ab50816b1a2062c41906b132046c68111b19401ac68802),
([3,5,24,40],0x1116312444ac22162a1a898a46a3468174458c2296221aa98846ab4601722c4c5d0b0b17b116056c68812b194022c68808)]
def layer0_5 : Layer := [([3,3,5,10,12],0x2c6880295304065688018ab04d23a8834b130406c68801aa304d2b88834b1a2002c4c132b1320cec68134b1a20cac6882c),
([3,3,5,10,20],0x2c68807b1a201ac688058ab04d23a8834b1a2012c68803aa304d2b88834b1a2006c4c132b1320cec68134b1a20cac6882c),
([3,3,5,10,48],0x2c68808953041e5688078ab04d23a8834b13041ec68807aa304d2b88834b1a200ac4c132b1320cec68134b1a20cac6882c),
([3,3,5,12,12],0x2c68809868680e1a1a348ea200e3a8834a60680e981a34ae2200eb88834b0868b2c68800b0868cec21a34b0b08cac6882c),
([3,3,5,12,20],0x2b8880cb1a2032c6880b8ea20163a8834b1a202a962234ae22006b88834a6068d2c68801b1a20d2c68833a6308d2c6882c),
([3,3,5,12,24],0x2c6880fb1a203a56880c8ea201e3a8834b1a2036c6880aae22012b88834a60680ec4c101b1a20d2c68833b1a20cac6882c),
([3,3,5,12,48],0x2c6881095a203e3a880c8ea201a3a8834b1a203eb8880cae2201ab88834b1a2026c68802b1a20d2c68833b1a20cac6882c),
([3,3,5,24,24],0x2b88811b1a20463a88108ea20223a8834a888cb2b8880dad4040eb88834b1a2036c4c103b1a20d2c68833b1a20cac6882c),
([3,3,5,24,40],0x2c6881295a20463a880f8d5041e3a8834b1a2046b8880fad4041eb88834b1a203ac4c105b1a20d2c68833b1a20cac6882c),
([3,3,12,12,48],0x2c688132254c40895a106a50441a9481022c4c408b1a106ac0441ab0810b0868b2c4c109b132026c68109b1a2026c6882c),
([3,3,12,20,24],0x2b50814b132052c688148d5044a354812a428cce90e233ad4042ab5080aa4468cec4c10ab13202ac6810ab1a202ac6882c),
([3,3,12,20,36],0x1d8881495a205088ea348d5043a35480eb1a20508ae234ad4043ab5080e22c68d2c4c10eb13203ac6810bb1a202ec6882c),
([3,3,12,20,40],0x2c68815222ac4256881489d043e27480fb1320508ae210ad4043eb5080f22c682254c10c9532032c6810cb1a2032c6882c),
([3,5,6,9,10],0x2c68819953206256881895a045e568817b132062c68818b1a045ec68817b1a205ac41933b1160cec61134b1940d2c4c833),
([3,5,6,9,17],0x2b8881cb1a2072c6501bb1a206ec6883ab1a206ab85017ae2205e96a034b19405ec68817a6260d2c61133a6340d2a8c834),
([3,5,6,9,18],0x2b8811fb1a207ec6881e762046e56881bb1a2076b81118ad084d2b88817b194062c68117b1160d2b81134b1940d2b88134),
([3,5,6,9,24],0x2c68821b1a208256501f95a207e56881ca888c2ac6501db1a2076c6881ab0b4062c4c818b1160d2c61133b1940d2c68834),
([3,5,6,9,48],0x1a22c1495a20863a421f8ea047e3a881cb1a2086b8421fae2047eb8881cb194066c68819b1160d2c61133b1940d2c68834),
([3,5,6,24,40],0x2c68822444ac4a3a42218ea04863a88214458c4ab84221ae20486b88821b190882c68120b1a2082c61133b1940cec68833),
([3,5,9,17,34],0x2b50823b13208ec688238d0a42ec6883aa8c6072b3101cad4206e96a034b0b4072c4c81ba6260d2c6881ba6340d2a8c834),
([3,5,9,18,20],0x2c68827b1a209ac65025b1a2096568823b1a2092b22201ad08406b46017b0b4076c4c81db1160d2b81118b1940d2c68834),
([3,5,9,18,34],0x1a1612095320965688256a0a4d235481bb132096c688256a884d2b5081bb0b408158c11bb1160d1d8811bb1940d1ab0134),
([3,5,9,18,36],0x2c6882894b409a322a0c95a209633501cb13209ac65025ad08432b5081c94b407ec4c81fb1160d2c6881eb1940d2c68834),
([3,5,9,18,48],0x1a06c0eb1320a2c688286858482354823b13209ec688276a88416b4601bb0b4086a8c11fb1160d2b8811fb1940d2c68834),
([3,5,10,12,48],0x1a22c1582a2c9a1ac2268ab049a3a8826a222c9a98c226aa3049ab88826b08680ac41902b116066c61119b19400ac68802),
([3,5,10,20,24],0x8ad42842c2ca19b02288ab04a23a8828a118c12962204a838476b2a01da446876a81904b116076c6111dae14012c68804),
([3,5,10,20,40],0x2c68829881ac3d994228885648635482642c2ca2b2220fa9c049ab31021a6068962a1907951607ec6111fae1401ec68806)]
def layer0_6 : Layer := [([3,3,5,10,12,12],0x2c688008294cda1a1a368ab04da3a8836a214cda981a36aa304dab88836b0868bac08b34b084cdac05a35b0b08d2c6882e),
([3,3,5,10,12,20],0x2c68804b1a200ec688028ab04da3a8836b1a2006962236aa304dab88836a6068dac4c134b1320d6c68136a6308dac6882e),
([3,3,5,10,12,48],0x2c6880595304125688048ab04da3a8836b130412c68804aa304dab88836b1a2002c4c134b1320d6c68136b1a20d2c6882e),
([3,3,5,10,20,20],0x2c68808b1a201d9a22368ab04da3a8836b1a201ab2222eaa304dab22235a5888dac4c134b1320d6b22236acc08d2c6882e),
([3,3,5,10,20,24],0x2c6880ab130426c688098ab04da3a8836b13041ac68806aa304dab88836b1a2006c4c134b1320d6c68136b1a20d2c6882e),
([3,3,5,10,20,36],0x2c6880b95a2025982a368ab04da3a8836b1a20259a2236aa304dab88836b1a200ac4c134b1320d6c6813666c08dac6882e),
([3,3,5,10,20,40],0x2c6880c953041e5688098ab04da3a8836b130426c68807aa304dab88836b1a200ec4c134b1320d6c68136b1a20d2c6882e),
([3,3,5,10,20,48],0x2c6880db1a2032c6880b8ab04da3a8836b1a202ac68808aa304dab88836b1a2012c4c134b1320d6c68136b1a20d2c6882e),
([3,3,5,10,48,48],0x1a22c2e953043656880d8ab04da3a8836b130436c6880daa304dab88836b1a2016c4c134b1320d6c68136b1a20d2c6882e),
([3,3,5,12,12,48],0x2c6880e868681e1a1a368ea201e3a8836a60681e981a36ae2201eb88836b0868bac68800b0868d6c21a36b0b08d2c6882e),
([3,3,5,12,20,24],0x2b88810b1a2042c6880f8ea202e3a8836a428cd690e235ae22006b88836a4468d6c68801b1a20dac68835a6308dac6882e),
([3,3,5,12,20,36],0x1d8880f95a203c88ea368ea200a3a8836b1a203c8ae236ae2200ab8883622c68dac68802b1a20dac6423c66c08dac6882e),
([3,3,5,12,20,40],0x2c68812b1a204656880f8ea20263a8836b1a2042962236ae22012b88836a6068dac68803b1a20dac68835a6308dac6882e),
([3,3,5,12,24,24],0x8aa30d22a8cda5688118ea20363a8836a888cba90a335ad4041ab88836a444cd2846336a508cdac68835b1a20d2c6882e),
([3,3,5,12,24,40],0x2c68813222acda5688108ea202a3a883622a8cdac68810ae2202ab8883622c4cdac4c102b1a20dac68835b1a20d2c6882e),
([3,3,5,12,24,48],0x2c68814b1a204e5688128ea20323a883622a8c36b88810ad40426b88836a60681ec4c104b1a20dac68835b1a20d2c6882e),
([3,3,5,12,48,48],0x1a22c2e95a20523a8811715041e3a8836b1a2052b88811754041eb88836b1a203ac68805b1a20dac68835b1a20d2c6882e),
([3,3,5,24,24,40],0x11163354458cd23a88148d504363a8836a888cb88a9c0dad40422b8883622a8cd90a63364688cdac68835b1a20d2c6882e),
([3,3,5,24,40,48],0x110ec35444acd63a88138d5042e3a88364458cd6b88813ad4042eb88836b1a204ec4c10bb1a20dac68835b1a20d2c6882e),
([3,3,12,12,48,48],0x1a22c2e2254c38895a0e6a50439a9480e22c4c388b1a0e6ac0439ab080eb0868bac4c10eb13203ac6810eb1a203ac6882e),
([3,3,12,20,24,36],0x2b88815b1a205488ea368d5044e354813a428cd48ae236ad40442b5081022c68dac4c110b132042c6810fb1a203ec6882e),
([3,3,12,20,40,48],0x86ac05222ac163a881551d0449474812aa320548ae2057540449d5081222c681654c112953204ac68112b1a204ac6882e),
([3,5,6,9,10,12],0x2c688179510c5a56421695a045a568816b110c5ac64216b1a045ac68816b084cdac40b36b110cdac0d135b0b40d6c4c835),
([3,5,6,9,10,17],0x2c6881cb13206ec6881bb1a206ac6883cb132066c68819b1a206296a036b1a205ac41935a6260dac61136a6340daa8c836),
([3,5,6,9,10,20],0x2c68820b1a207ec6881e95a046e56881bb1a2076b22236b1a0466c68819b19085ac41935b1160d6b80a36ae108dac4c835),
([3,5,6,9,10,48],0x1a22c15953208256882095a047256881cb132082c68820b1a0472c6881cb1a205ec41935b1160d6c61136b1940dac4c835),
([3,5,6,9,17,24],0x2a2e021a8c6086c65021b1a2086c6883ca888cd6b31019ad42066a2e035b0b4066c4c819a8c60d6c61135a6340daa8c836),
([3,5,6,9,17,34],0x2b88822b1a208a3a111e8d0a4dac6883cb1a2086b8501bae2206a96a036b19406ec6881aa6260da3a1136a6340daa8c836),
([3,5,6,9,17,40],0x2c68823888ac3ec65022b1a208ac6883ca8c6086b8501cae2207296a036b0b406ec4c81ba6260dac61135a6340daa8c836),
([3,5,6,9,18,24],0x2b88125b1a2096c68824762048a568822a888c06b8111dad084dab50819b194076c4c119b1160dab81136b1940dab88136),
([3,5,6,9,18,36],0x1d811249594092322a36728446e3a501bb1a2091d80a1bad084dab8881b959086ec6811bb1160da3a0a368e908dab88136),
([3,5,6,9,18,40],0x2c68826888ac4256502472a048a568821b1a2096b81120ad084dab8881cb19407ec4c11bb1160dab81136b1940dab88136),
([3,5,6,9,24,40],0x2c68827460acda56502595a20962358214688cdac65025b1a2096a31821b0b407ac4c81e46c0cdac61135b1940dac68836),
([3,5,6,9,24,48],0x110ec13b1a209e56502695a209a5688234688c2eb84225ae20496a2e021b0b4082c4c820b1160dac61135b1940dac68836),
([3,5,6,24,40,48],0x110ec35444acd63a42278ea049e3a88274458cd6b84227ae2049eb88827b19089ec68127b1a209ec61135b1940d6c68835),
([3,5,9,17,34,36],0x2b88828b1a20a2322a028d0a40ac6883ca8c608eb31022ad4208a96a036b0b408ac4c822a6260da3a111ea6340daa8c836),
([3,5,9,18,20,24],0x568c28b1160a6c65029b1a20a6568828a1170da865436a1a30dab46018a606876a8191db1160dab8111db1940dac68836),
([3,5,9,18,20,34],0x1a16125b1a20a9ab01296a0a4da354822b1a20a6b222036a884dab4601bb0b409558c122b1160d9d8111bb1940d9ab0136),
([3,5,9,18,20,40],0x2c6882b888ac4ac6502ab1a20aa235823b1160a6b22204ad08412b4601cb0b4092c4c824b1160dab81120b1940dac68836),
([3,5,9,18,20,48],0x1846c36b1a20ad91622568584963a882815a30a18a543662a30dab4601aa630896a8c125b1160dab8111fb1940dac68836),
([3,5,9,18,36,48],0x1846c0a94b40ad982a09684a49632a822b1320ad9162256a88426b4602294b409ac4c826b1160d9d81124b1940dac68836),
([3,5,10,20,40,48],0x86ac0c421ac30b12a26503a49a34682a08d8c999a220ca9884a9d2a026a6068aa2a190c951609ac61126ae14032c6880c)]
def layer0_7 : Layer := [([3,3,5,10,12,12,48],0x2c688008294c961a1a258ab04963a8825a214c96981a25aa30496b88825b086876c08b23b084c96c05a24b0b088ec6881d),
([3,3,5,10,12,20,24],0x2c68801b130556c688558ab04963a8825a428c9290e224aa30496b88825a446892888b25b132092c68125a630896c6881d),
([3,3,5,10,12,20,36],0x2c6880295a215488ea258ab04963a8825b1a21548ae225aa30496b8882522c6896c4c123b132092c6422b66c0896c6881d),
([3,3,5,10,12,20,40],0x2c68803811ac965688558ab04963a8825b130556962225aa30496b888258294c960a8b25b132092c68125a630896c6881d),
([3,3,5,10,12,20,48],0x2c68804b1a200ec688028ab04963a8825b1a2006962225aa30496b88825a606896c4c123b132092c68125a630896c6881d),
([3,3,5,10,12,48,48],0x1a22c1d95304125688048ab04963a8825b130412c68804aa30496b88825b1a2002c4c123b132092c68125b1a208ec6881d),
([3,3,5,10,20,20,24],0x8ad425b1a20159a22258ab04963a8825a43508eb2221da195096961425a438892c4c123b132092b22225acc088ec6881d),
([3,3,5,10,20,20,40],0x2c68807b1a20199a22258ab04963a8825b1a2016b2221daa30496b22224a588896c4c123b132092b22225acc088ec6881d),
([3,3,5,10,20,20,48],0x1915423b1a201d9162248ab04963a882522b5096b2221d62950959a1425a588896c4c123b132092b22225acc088ec6881d),
([3,3,5,10,20,24,36],0x2c68809b1a2021982a258ab04963a8825b1304159a2225aa30496b88825b1a2156c4c123b132092c6812566c0896c6881d),
([3,3,5,10,20,24,48],0x86ac25b130426c688098ab04963a882522a70948ad425aa30496b88825b1a2006c4c123b132092c68125b1a208ec6881d),
([3,3,5,10,20,36,48],0x190ac2495a2025912a248ab04963a8825b1a2025916224aa30496b88825b1a200ac4c123b132092c6812566c0896c6881d),
([3,3,5,10,20,40,48],0x2c6880a953041e5688098ab04963a8825b130426c68807aa30496b88825b1a200ec4c123b132092c68125b1a208ec6881d),
([3,3,5,10,20,48,48],0x1a22c1db1a202990ac248ab04963a882521ab095915423611b095942c25b1a2012c4c123b132092c68125b1a208ec6881d),
([3,3,5,12,12,48,48],0x1a22c1d868681a1a1a258ea201a3a8825a60681a981a25ae2201ab88825b086876c68800b086892c21a25b0b088ec6881d),
([3,3,5,12,20,24,36],0x2b88856b1a215888ea258ea200a3a8825a428c908ae225ae22156b8882522c6896c68855b1a2096c6422b66c0896c6881d),
([3,3,5,12,20,24,40],0x2c6880b222ac96c688568ea20263a882522a8c9690e224ae22006b8882522c4c96c4c155b1a2096c68824a630896c6881d),
([3,3,5,12,20,40,40],0x88ab04888ac7610ab248d504163a8825222ac96962225ae22012b888258454c8e046b25850ac96c68824a630896c6881d),
([3,3,5,12,20,40,48],0x86ac04222ac123a88568ea20223a8825b1a202e962225ae2200eb88825a606896c68803b1a2096c68824a630896c6881d),
([3,3,5,12,24,40,48],0x110ec24444ac9256880b8d504263a88254458c92c6880bad40426b8882522c4c96c4c102b1a2096c68824b1a208ec6881d),
([3,3,5,12,24,48,48],0x1a22c1d443b09086a504715041e3a8825445708c86ac25419b095162c25a60681ac4c104b1a2096c68824b1a208ec6881d),
([3,3,12,20,24,36,40],0x2c6880c842ac9210ea248d5042e35480b22a8c948ae225ad4042eb5080b8456892c4c156b13215ac68156b1a215ac6881d),
([3,5,6,9,10,12,17],0x2c6880eb11615ec65057b1a215ec6882bb116036c6500db1a203696a025b084c96c40b25b110c96c0d124a634096a8c825),
([3,5,6,9,10,12,48],0x1a22c0c9510c3a56420e95a043a56880eb110c3ac6420eb1a043ac6880eb084c96c40b25b110c96c0d124b0b4092c4c824),
([3,5,6,9,10,17,18],0x2b50858b132162c68858b1a04aec6882baa32036b8880da1a849696a025b1a2036889925a62609688d125a634096b50824),
([3,5,6,9,10,17,20],0x2b85010b1a2042b85059b1a2166c6882bb1a203eb22224ae22036b2a024b194036c41924a626096b80a25acc4092a8c825),
([3,5,6,9,10,17,34],0x2c6885a953056656815981aa496c6882bb132166c68859b1a04ae96a025b1a215e0a9925a6260960ad125a6340962ac125),
([3,5,6,9,10,17,36],0x2c6885bb1a2046322a2595a0566c6882bb132042b85059b1a216296a025b19415ec41924a6260963a0a25a634096a8c825),
([3,5,6,9,10,17,48],0x1a22c56b13216ec6885bb1a216ac6882baa16042b85010ad4216296a025b1a203ac41924a626096c61125a634096a8c825),
([3,5,6,9,10,20,24],0x2c68813b13204ac6881295a0446568811a888c96b22225b1a043ec6880fb086836a80b25aa10c96b80a25ae10896c4c824),
([3,5,6,9,10,20,36],0x2c6881495a2049886a258e845663a5059b1a20498a6225ae04566b85059b1908aec41924b1160918b0a2566c0896c4c824),
([3,5,6,9,10,20,40],0x2c68815888ac96568812953044254c810b13204ab22225b1a0442c68810b08695e2a0b258a90c96b80a25ae10896c4c824),
([3,5,6,9,10,20,48],0x190ac0bb1a2056c6881495a056e56885bb1a204eb22225ae04442b85010b19083ac41924b116092b80a25ae10896c4c824),
([3,5,6,9,17,24,34],0x2b88816b1a205a3a11148d0a496c6882ba888c92b31010ad42166a2e024b0b4042c4c859a8c60923a1125a634096a8c825),
([3,5,6,9,17,34,40],0x2c6885c888ad563a11128d0a496c6882bb1a205ab8505bae2216a96a025b19404654c159a6260963a1125a634096a8c825),
([3,5,6,9,17,40,48],0x1162c02460ac0ac6505cb1a2172c6882b4688c52b3105bad4216e96a025b0b416ec4c85ba626096c61124a634096a8c825),
([3,5,6,9,18,24,36],0x2b88117b1a205e322a25728456e3a505ba888c05d80a11ad08496b508109590846c4c110b1160963a0a258e90896b88125),
([3,5,6,9,18,24,40],0x2c68818460ac96c6881776205725688164688c96b81113ad08496a66010b0b404aa8195946c0c96b81125b194096b88125),
([3,5,6,9,18,40,48],0x1066c09460ac263a421772a045a3a8816b1a2062b81115ad08496b5085bb194056c4c15bb116096b81125b194096b88125),
([3,5,6,9,24,40,48],0x110ec24444ac9256501895a2061182b144458c92c65018b1a20611a2314b0b4052c4c81446c0c96c61124b194096c68825),
([3,5,9,17,34,36,40],0x2c68819811749606552581a3496c6882ba8c6172b3105cad4217296a025868684a2a1912a6260963a1112a634096a8c825),
([3,5,9,18,20,24,34],0x354c5cb13206ac6881a6a0a49635485ca117096865425a1a3096b46058a60684d581911b116095d81111b194095ab0125),
([3,5,9,18,20,34,40],0x1a16117888ac0e56881a6a0a49626685bb13206ab222036a88496b4605bb0b405d4a195bb116095d8115bb194095ab0125),
([3,5,9,18,20,40,48],0x1846c25460ac21916217685845e22e85c08d71718a542562a3096b4605aa63085ea8c117b116096b81115b194096c68825)]
def layer0_8 : Layer := [([3,3,5,10,12,12,48,48],0x1a22c068294c3a1a1a0e8ab043a3a880ea214c3a981a0eaa3043ab8880eb08681ac08b0cb084c3ac05a0db0b0832c68806),
([3,3,5,10,12,20,24,48],0x86ac0e06a8d108ae2448ab043a3a880e22a70388ad40eaa3043aa7083ea446836888b0eb132036c6810ea63083ac68806),
([3,3,5,10,12,20,36,48],0x190ac0d223a911912a0d2c4a914b82a4422b891191620d2c58914ba224422c683ac4c10cb132036c6421466c083ac68806),
([3,3,5,10,12,20,40,48],0x2c68800811ac3888ea448ab043a3a880e06a8d1296220eaa3043ab8880e8294c3a0a8b0e94a0d12c0ca44a63083ac68806),
([3,3,5,10,12,20,48,48],0x1a22c06b1a200190ac0d8ab043a3a880e21ab03991540c611b039942c0ea60683ac4c10cb13203582ac3fa63083ac68806),
([3,3,5,10,20,20,24,40],0x8ad40e421ac399a220e8ab043a3a880ea435032b22206a19503a96140ea4388350b0b0ea4350fab2220eacc0832c68806),
([3,3,5,10,20,20,40,40],0x2c68846888ac199a220e881ac363a880e421ac3ab22206aa3043ab2220d811ac3a214b0c888ac3ab2220eacc0832c68806),
([3,3,5,10,20,20,40,48],0x191540cb1a211991620d8ab043a3a880e22b503ab2220662950399a140ea58883ac4c10cb132036b2220eacc0832c68806),
([3,3,5,10,20,24,36,40],0x2c68801421ac39982a0e8ab043a3a880e4298c399a220eaa3043ab8880e22c690d0b0b0e5610d15d80a4566c083ac68806),
([3,3,5,10,20,24,36,48],0x190ac0db1a2005912a0d8ab043a3a880e22a703991620daa30438ba144422b8912c4c10cb132036c6810e66c083ac68806),
([3,3,5,10,20,40,48,48],0x1a22c06444743086a50e419943916250e443b03591540c611b039942c0eb1a2002c4c10cb132036c6810eb1a2032c68806),
([3,3,5,12,20,24,40,48],0x110ec0d444ac363a883f8ea20063a880e4458c348ad40e06a7112a7083f22c4c381aa344aa320fec6880da63083ac68806),
([3,3,12,20,24,36,40,48],0x86a50e222743888d50e6a504fda9483f4458c3591620d6ac04fdab083f84568362ac13f8ab20fe3a813f8ea20fec68806),
([3,5,6,9,10,12,17,18],0x2b50841b10650ac61142b1a0452a8c142b13200ac68802a1a843a96a00eb084c3ac40b0eb110c3a88d10ea63403ab5080d),
([3,5,6,9,10,12,17,48],0x1162c3f9484d12521a449506512c68814a8c6106b31041ad4210696a00eb084c3ac40b0eb110c3ac0d10da63403aa8c80e),
([3,5,6,9,10,17,20,24],0x294e042a8c610ab31042b13210ac68814a50703a96140ead4200a96840eb0b400aa80b0ea8c6036b80a0eacc4036a8c80e),
([3,5,6,9,10,17,20,40],0x2b31044888ac39d302458a865114a5844a8c610ab2220db132106b2a00db08690a2a0b0e8a90c3ab80a0eacc4036a8c80e),
([3,5,6,9,10,17,36,40],0x2c45845888ac3a322a0e953050ac6881454c0d15d30245aa3051296a00e94869062a0b0e8a90c3a3a0a0ea63403aa8c80e),
([3,5,6,9,10,20,24,36],0x19162455602d15886a0e7052915c34245a888c398a620eac4450ab31042b190852a80b0eaa10c398b0a0e66c083ac4c80d),
([3,5,6,9,10,20,24,48],0x86ac0e4458d15916245950651654584522a70388ad40ea13850a94e042a446906a80b0eaa10c3ab80a0eae1083ac4c80d),
([3,5,6,9,10,20,36,48],0x190ac0d644a915912a0d621a911982a44645891591620d62989119a2244b190852c4190db1160358b0a0e66c083ac4c80d),
([3,5,6,9,10,20,40,48],0x86ac01888ac39912a4588565122358444458d16b2220eac44512b31044b08690e2a0b0e8a90c3ab80a0eae1083ac4c80d),
([3,5,6,9,17,24,34,40],0x2c68845460ac3aa318458d0a438a958444688c3a94e0447540512a2e00d3620d114a0b4246c0c3a3a110ea63403aa8c80e),
([3,5,6,9,18,24,36,40],0x2c68803460ac3a322a0e702a51614e8444688c39d06245ad0843aa2e044868690d510b4546c0c3a3a0a0e8e9083ab8810e),
([3,5,6,9,18,24,40,48],0x110ec0d444ac36c6880376205165688454458c34235c4542b30391a1c442858d150a634446c0c3ab8110eb19403ab8810e),
([3,5,9,17,34,36,40,48],0x86a50e222743888d50e423343a34451408b951432a5450d1951696a00e10a7514445d45a626038465545a63403aa8c80e),
([3,5,9,18,20,24,34,36],0x32ac44b1a211d982a0e6a0a43a32a844a11703a86540ea1a303a9684443446911511944b1160398b0a4466c0839ab010e)]
def layer0_9 : Layer := [([3,3,5,10,12,20,40,48,48],0x1a22c03444742486a50b419942d16250b443b029915409611b02d942c0b8294c2e0a8b0b21394ec16ac3ba63082ec68803),
([3,3,5,10,20,24,36,40,48],0x86a50b222742c88d50b05a950484e5414458c2991620a05ab10484ec4122c68f50b0b0b5610d09d80a4266c082ec68803),
([3,5,6,9,10,12,17,18,20],0x2b0623fb0168fec64211a1c28fe97023fb1a2002b2140bad0302eb4440bb084c2ec40b0bb110c2eb1110aacc402ab5080a),
([3,5,6,9,18,24,36,40,48],0x86a50b222742c88d50b08b9504a11d414458c2833543f42b302d115c413054cfd03634146c0c2e3a0a0b8e9082eb8810b)]
def layer0_10 : Layer := [([3,5,6,9,10,12,17,18,20,24],0x2a22347ac8891eb42147ad1811ec21a47b10651ec45847b18451ec65047b1a211e911a46a84651aa31846ac4451ab31046ad4211ac0d146b0b411ac4c846b1a211ab44445b110d16c64245b1a0516c68845a888d12b22244ad08512b46044b086912c41944b116112c61144b194112c68844)]
def layer1_1 : Layer := [([1],0x1a3600188d60063350018d52006346800a8c6006b31001ad42006b46000b0b4006c4c801b116002c68801b194002c68800)]
def layer1_2 : Layer := [([1,3],0x1ab08028ab200a3a88028d52006354800aa3200ab88802ad42006b50800b1a200ac4c801b132002c68801b1a2002c68807),
([1,6],0x1d8880595a20163a50048ea2012346802b1a2016b85004ae22012b46002b194012c68804b11600ac68803b194006c68801)]
def layer1_3 : Layer := [([1,3,5],0x1d8880295a200a3a50018ea20063a8817b1a200ab85001ae22006b88817b194006c68801b1a205ec68800b194046c68811),
([1,3,6],0x1d8880695a201a3a88058ea2012354801b1a201ab88805ae22012b50801b1a2016c68804b132006c68803b1a2002c68811),
([1,3,12],0x2c6880995320225688088d5201a354802b132022c68808ad4201ab50802b1a201ec4c805b116006c68805b194006c68811),
([1,6,6],0x1d8880b95a202e3a500a8ea202a346807b1a202eb8500aae2202ab46007b19402ac6880ab11601ec61112b19400ec68803),
([1,6,10],0x2c6880f953203a56880e95a2036346808b13203ac6880eb1a2036b46008b1a2032c4c80ab116016c6880ab194016c68804),
([1,6,24],0x11ae00f46c603e3a500f8ea203e346809a8c602eb3100ead4203aa2e006b0b403ac4c80ea8c601ac6880bb19401ac68806)]
def layer1_4 : Layer := [([1,3,5,6],0x1d8880195a20063a50008ea20023a882bb1a2006b85000ae22002b8882bb194002c68800b1a20aec6112db1940b6c6882d),
([1,3,5,10],0x2c6880695a201656880495a200e3a882bb1a2016c68804b1a200eb8882bb1a200ac68832b1a20aec68800b194096c68825),
([1,3,5,24],0x2b88808b1a20223a50068ea201a3a882bb1a201eb85005ae22016b8882bb194016c68805b1a20aec68801b194096c68825),
([1,3,6,6],0x1d8880a95a202a3a88098e844ba354832b1a202ab88809ae044bab50832b1a2026c6112eb1320cac61126b1844b6c6812c),
([1,3,6,10],0x2c6880e953203656880d95a2032354803b132036c6880db1a2032b50803b1a202ec4192eb132002c6112eb1a2002c6812e),
([1,3,6,12],0x2c6881295a20465688108ea2036354805b1a2046c68810ae22036b50805b1a203ec6880bb13200ac68809b194002c68825),
([1,3,6,24],0x2b88814b1a20523a88128ea203a354806b1a204eb88811ad42036b50804b1a2046c4c80db132012c6880ab1a2006c68825),
([1,3,12,12],0x2c6881695320565688158d5204e354807b132056c68815ad4204eb50807b08689ac4c80fb1160cac6880fb1940cac68825),
([1,3,12,20],0x2b88819b1a2066c688188d52052354808b1a205eb88815ad42046b46005b1a2056c4c811b116016c68810b19400ec68825),
([1,3,12,48],0x1ab08168ab20663a88196a52049a86806aa32066b888196ac2049aa6006b1a205ac4c812b11601ac68812b19401ac68825),
([1,6,6,10],0x2c6881b95a206a56883382b44ba346815b1a206ac68833a2344bab46015b0344b6c0d12cb11603ec61126b194026c6112e),
([1,6,6,24],0x2b8881db1a20763a501b8ea206e346816b1a2072b8501aae2206aa2e013b19406ac6881aa8c604ec61126b19402ac6880a),
([1,6,10,12],0x2c6881f951607a56501e95a207a346817b11607ac6501eb1a207ab46017b0168b6c0992db11602ec0d12db19402ec6880b),
([1,6,10,18],0x2b50821b132086c68821b1a2082346818aa3207ab8881ea1a84bab46010b1a207a88992eb11604288d12eb194042c6880c),
([1,6,10,20],0x2b85023b1a208dd8502195a2086346819b1a208ab3101aae2207ab2a011b19407ac4c81ab116046c68833ae14036c6880d),
([1,6,10,48],0x1a3601d8a9608e3a50238d52085a32814aa1608eb85023ad42085a36014b1a207ec4c81bb11604ac6881bb19404ac6880e)]
def layer1_5 : Layer := [([1,3,5,6,10],0x2c6880495a200e56880295a20063a8844b1a200ec68802b1a2006b88844b1a2002c41947b1a2112c61147b19411ac68147),
([1,3,5,6,24],0x2b88806b1a201a3a50048ea20123a8844b1a2016b85003ae2200eb88844b19400ec68803b1a2112c61146b19411ac68846),
([1,3,5,10,12],0x2c6880995a202256500795a201e3a8844b1a2022c65007b1a201eb88844b19412ec6884bb1a2112c68800b1940fac6883e),
([1,3,5,10,18],0x2b8880db1a2036c6880cb1a202e3a8844b1a202ab88807a98851eb88844b1a201ea81947b1a2112c68801b1940faa8c147),
([1,3,5,10,20],0x2b8500fb1a203dd8500c95a20323a8844b1a203ab8504bae2201eb88844b19401ec6884bb1a2112c68802b1940fac6883e),
([1,3,5,10,24],0x2c68812b1a204656880f95a20363a8844b1a2042c6880eb1a202ab88844b1a2022c6884bb1a2112c68803b1940fac6883e),
([1,3,5,10,48],0x2c6881395a204a3a500f8ea20363a8844b1a204ab8500fae22036b88844b1a2026c6884bb1a2112c68804b1940fac6883e),
([1,3,5,24,24],0x2b88814b1a20523a50138ea204e3a8844a888cfeb85010ae2204296a04bb194042c68810a62612ec68805b1940fac6883e),
([1,3,5,24,40],0x2c6881595a20523a50128ea204a3a8844b1a2052b85012ae2204ab88844b194046c68811b1a2112c68806b1940fac6883e),
([1,3,6,6,12],0x2c6881795a205a0aca478e8451e35484bb1a205a88ca47ae0451eb5084bb032916c0d146b13212ec6113fb18291ec68145),
([1,3,6,6,24],0x2b88819b1a20663a88178e8451e35484bb1a2062b88816ae0451eb5084bb1a205ac61147b13212ec6113fb18451ac68145),
([1,3,6,10,12],0x2c6881c953206e56881b95a206a35480ab13206ec6881bb1a206ab5080ab01691ac09946b132002c0d146b1a2002c68147),
([1,3,6,10,18],0x2b5081db132076c6881db1a053635480baa3206ab8881aa1a851eb50801b1a206a889947b13200688d147b1a2006a8c147),
([1,3,6,10,20],0x2c68822b1a2086c6882095a207635480db1a207ec6881eae2206ab50807b1a206ec41947b13200ec61147b1a200ac68147),
([1,3,6,10,48],0x2c68823953208a5688228d5207635480cb13208ac68822ad42076b5080cb1a2072c41947b132012c61147b1a2012c68147),
([1,3,6,12,12],0x2c6882494b41320a5a478ea207a354810b0b4132885a47ae2207ab50810b0868fec05a46b11612ec0ca45b08691ec6883e),
([1,3,6,12,20],0x2b88827b1a209ec688268ea2082354811b1a2096866247ae2206eb50808a21691ec6881bb13202288ca47b194006c6883e),
([1,3,6,12,24],0x2c6882ab1a20a65688278ea208a354812b1a20a2c68825ae2207eb5080eb0b4132c4c81bb11601ec68816b19400ec6883e),
([1,3,6,12,48],0x2c6882b95a20aa3a88278ea2085c5480fb1a20aab88827ae22085d5080fb1a2092c6881cb132026c68817b194012c6883e),
([1,3,6,24,24],0x2b8882cb1a20b23a882b8ea208e354813a888cfeb88828ad4207aa6604bb1a20a2c4c81eaa1612ec68818b1a2016c6883e),
([1,3,6,24,40],0x2c6882d95a20b23a882a8d5208a26680fb1a20b2b8882aad4208aa6600fb1a20a6c4c8205616032c68819b1a201ac6883e),
([1,3,12,12,20],0x2c6882e36341308b1a478d520b2354814a44691a911a45ad420a2b46010b0868fe98d04cb11612e885a47a60691ec6883e),
([1,3,12,12,48],0x2c6882f95320ba56882e6a520ada86813b1320bac6882e6ac20adaa6013b0868fec4c824b11612ec68824b19412ec6883e),
([1,3,12,20,24],0x2b50830b1320c2c688308d520b6354815a428d1a90e246ad42096b4600aa44691ac4c825b11602ac68825b19402ac6883e),
([1,3,12,20,36],0x1d8883095a20c088ea478d520a6346811b1a20c08ae247ad420a6b4601122c691ec4c829b116046c68826b19402ec6883e),
([1,3,12,20,40],0x2c688318ab20ba56883089d20aa266812b1320c2b8882ead420aab46012363413254c8279516036c68827b194036c6883e),
([1,6,6,10,24],0x2c68834b1a20ce56884c82b451e34682eb1a20cac6884ca23451ea2e028b03451ac0d145aa1607ac6113fb19405ac61147),
([1,6,6,10,48],0x2c6883595a20d256884c82b451da3282cb1a20d2c6884ca23451da3602cb03451ac0d145b116092c6113fb19405ec61147),
([1,6,6,24,24],0x11ae03546c60d63a50358ea20d634682fa888cfeb85032ae220caa2e018b1940cac68832a8c6062c6113fb194062c68818),
([1,6,6,24,40],0x2c6883646560d63a50348ea20d118e82b46c60d6b85034ae220d11ae02bb1940cec6883346c608ec6113fb194066c68819),
([1,6,10,12,18],0x2c6883ab1320e6c68839b1a20e2346830b1320dec68837a1a851eb46025b01691a889947b11606e88d147b19406ec6881a),
([1,6,10,12,48],0x1a3603695160ea56503a95a20e9a3282db1160eac6503ab1a20e9a3602db01691ac09946b116072c0d146b194072c6881c),
([1,6,10,18,34],0x1ab08388ab20e23a8838423a51e346826aa320e2b8883842b851eb46026b1a20e10b1947b1160998b1147b19409ac6814d),
([1,6,10,18,36],0x2b8883bb1a20ee3350338ea20e232a829aa320eab88839a1a851eb46027b1a20e6889947b11609e88d1478e94082c6881d),
([1,6,10,20,24],0xd6a03b56160edd8503b95a20ee346831a8c6132b3104cad420de96a01fb0b40dec4c84caa1607ec6884cae1407ec6881f),
([1,6,10,20,40],0x2c6883c88d60d1ca503b8ab20ea22e82a56160eeb31034ae220eab2a02ab0b40e654c84c8a9608ac6884cae1408ac68821)]
def layer1_6 : Layer := [([1,3,5,6,10,12],0x2c6880195a200256505a95a216a3a8849b1a2002c6505ab1a216ab88849b01692ec0994bb1a2126c0d14bb190932c6814c),
([1,3,5,6,10,18],0x2b88803b1a200ec6885bb1a054a3a8849b1a200ab8885aa1a8532b88849b1a216a88994cb1a212688d14cb19412ea8c14c),
([1,3,5,6,10,20],0x2b85005b1a2015d8505b95a216e3a8849b1a2012b2224cae2216ab88849b19416ac4194cb1a2126b80a4cae10932c6814c),
([1,3,5,6,10,24],0x2c68808b1a201e56880595a200e3a8849b1a201ac68804b1a200ab88849b1a2002c4194cb1a2126c6114cb19412ec6814c),
([1,3,5,6,10,48],0x2c6880995a20223a50058ea200e3a8849b1a2022b85005ae2200eb88849b1a2006c4194cb1a2126c6114cb19412ec6814c),
([1,3,5,6,24,24],0x2b8880ab1a202a3a50098ea20263a8849a888d12b85006ae2201a96a050b19401ac68806a626142c6114bb19412ec6884b),
([1,3,5,6,24,40],0x2c6880b95a202a3a50088ea20223a8849b1a202ab85008ae22022b88849b19401ec68807b1a2126c6114bb19412ec6884b),
([1,3,5,10,12,18],0x2c6880eb1a217ac6885db1a21723a8849b1a2036c6880ca988532b88849b194142a8194cb1a2126c6885ab19410ea8c14c),
([1,3,5,10,12,24],0x2c68810b1a203e56505e95a217a3a8849a118d32c6500db1a2036b88849a214d32888b4cb1a2126c68800b19410ec68843),
([1,3,5,10,12,48],0x2c6881195a204256500e95a203a3a8849b1a2042c6500eb1a203ab88849b194142c68850b1a2126c68801b19410ec68843),
([1,3,5,10,18,24],0x2b88814b1a2052c68813b1a204a3a8849a818d2eb8880da83852eb88849b1a2036a1194bb1a2126c68802b19410ea8c14c),
([1,3,5,10,18,34],0x1d8881295a204a3a885c423a5323a8849b1a204ab8885c42b8532b88849b1a21710b194cb1a2126c68152b19410dab014c),
([1,3,5,10,18,36],0x2b88815b1a20563a50508ea21723a8849b1a204eb8885da988532b88849b1a2176a8194cb1a2126c6885bb19410ea8c14c),
([1,3,5,10,18,40],0x2c68817b1a205ac6881595a204a3a8849b1a2052b8880ea988532b88849b1a217aa8194cb1a2126c68803b19410ea8c14c),
([1,3,5,10,20,24],0x2b85018b1a2061d8501595a20563a8849a8c6146b85050ae22036b88849b194036c68850b1a2126c68804b19410ec68843),
([1,3,5,10,20,40],0x2c6881ab1a2065ca501595a204e3a8849b1a2062b85050ae2203ab88849b19417ac68850b1a2126c68805b19410ec68843),
([1,3,5,10,24,24],0x15318514298d3256881995a205a3a8849a888d12a31851a818d2e96a050a118d32a10b4aa888d32c68806b19410ec68843),
([1,3,5,10,24,40],0x2c6881b421ad3256881895a20523a88494298d32c68818b1a2052b88849b1a203d0b0b4cb1a2126c68807b19410ec68843),
([1,3,5,10,24,48],0x2c6881cb1a206e56881a95a205e3a884954c6146b85018ae22052b88849b1a2042c68850b1a2126c68808b19410ec68843),
([1,3,5,10,48,48],0x1a22c4495a20723a50198ea205998a850b1a2072b85019ae220599aa050b1a2046c68850b1a2126c68809b19410ec68843),
([1,3,5,24,24,40],0x111634b4458d2a3a501c8ea20723a8849a888d10ab185146c614696a05022a8d310a634c4688d32c6880ab19410ec68843),
([1,3,5,24,40,48],0x110ec4b444ad2e3a501b8ea206e3a88494458d2eb8501bae2206eb88849b19406ec6881bb1a2126c6880bb19410ec68843),
([1,3,6,6,12,24],0x2c6881fb1a207a0aca4c8e84532354850b1a207688ca4cae04532b50850b03292ac0d14bb132142c61144b182932c6814a),
([1,3,6,6,12,48],0x2c6882095a207e0aca4c8e84532354850b1a207e88ca4cae04532b50850b03292ac0d14bb132142c61144b182932c6814a),
([1,3,6,6,24,24],0x2b88821b1a20863a88208e84532354850a888d12b8881dae04532a66050b1a2076c6114caa16142c61144b18452ec6814a),
([1,3,6,6,24,40],0x2c6882295a20863a881f8e84532354850b1a2086b8881fae04532b50850b1a207ac6114cb132142c61144b18452ec6814a),
([1,3,6,10,12,18],0x2c68825b132092c68824b1a054a354812b13208ec68823a1a8532b50802b01692e88994cb13216a88d14cb1a216aa8c14c),
([1,3,6,10,12,20],0x2c68827b1a2182c6885f95a2092354814b1a209a86624cb1a208eb5080da216932c0994bb13200288ca4cb19416ac6814c),
([1,3,6,10,12,48],0x2c68828953209e56882795a2096354813b13209ec68827b1a2096b50813b01692ec0994bb132006c0d14bb1a2006c6814c),
([1,3,6,10,18,36],0x2b8882ab1a20aac68829b1a054a35485caa32096b88824a1a8532b50803b1a209288994cb13200e88d14cb1a216ea8c14c),
([1,3,6,10,20,20],0x1d31051b1a20ad8a624c95a20a6354816acc4146b22244ac1892eb46050a198932c4194cb13201ab10a4aac88932c6814c),
([1,3,6,10,20,24],0x2c6882db1320b2c6882c95a20aa354817a8c6146b31051ad4208eb5080cb1a209ac4194cb132012c6114cb1a2012c6814c),
([1,3,6,10,20,36],0x2c6882e95a20b1886a4c8ea209235485eb1a20b18a624cae22092b5085eb1a217ec4194cb13201d8b0a4c761416ec6814c),
([1,3,6,10,20,40],0x2c6882f95320ae56882c8ab209627480eb1320b2c6882bae22096b5080eb1a2182c4194c9532016c6114cb1a2016c6814c),
([1,3,6,10,20,48],0x2c68830b1a20bec6882e8ea20aa354815b1a20b5d31051ad42092b5085db1a209ec4194cb132022c6114cae14016c6814c),
([1,3,6,10,48,48],0x1a22c4495320c25688308d520a5a86850b1320c2c68830ad420a5aa6050b1a20a2c4194cb132026c6114cb1a2026c6814c),
([1,3,6,12,12,48],0x2c6883194b41460a5a4c8ea20adc54819b0b4146885a4cae220add50819b086912c05a4bb116142c0ca4ab086932c68843),
([1,3,6,12,20,24],0x2b88833b1a20cec688328ea20ba35481ba428d2e90e24bae2209ab4600da44692ec68826b11603688ca4cb19400ac68843),
([1,3,6,12,20,36],0x1d8883295a20c888ea4c8ea217e35480fb1a20c88ae24cae2217eb5080f22c6932c6885fb13203d8b0a4cb19094ac68843),
([1,3,6,12,20,40],0x2c68835b1a20d25688328ea20b2354818b1a20ce86624cae2209eb50810a216932c68860951617a88ca4cb19400ec68843),
([1,3,6,12,24,24],0xd5185122a8d325688348ea20c235481ca888d1290a34ba546146a66050a444d2a84634ca508d32c6881db19401ac68843),
([1,3,6,12,24,40],0x2c68836222ad325688338ea20b626681822a8d32c68833ae220b6a6601822c4d32c4c85fb116172c6881eb19401ec68843),
([1,3,6,12,24,48],0x2c68837b1a20da5688358ea20bdc5481a3546146b88833ad420b1566015b0b4146c4c827b11603ac6881fb194022c68843),
([1,3,6,12,48,48],0x1a22c4495a20de3a883471520ada86850b1a20deb8883475420adaa6050b1a20c6c68828b132046c68820b194026c68843),
([1,3,6,24,24,40],0x111634b4458d2a3a88378d520c2266819a888d10ab185146c6146a6605022a8d310a634c4688d32c68821b1a202ac68843),
([1,3,6,24,40,48],0x110ec4b444ad2e3a88368d520b94668134458d2eb88836ad420b9566013b1a20dac4c82e561604ec68822b1a202ec68843),
([1,3,12,12,20,48],0x2c6883836341448b1a4c6a520dda8681ca44692e911a4a75420d1d46016b08691298d051b116142885a4ca606932c68843),
([1,3,12,12,48,48],0x1a22c4495320e25688386a520c5a86850b1320e2c688386ac20c5aa6050b086912c4c831b116142c68831b194142c68843),
([1,3,12,20,24,36],0x2b88839b1a20e488ea4c8d520da34681ba428d2c8ae24cad420ceb4601422c6932c4c833b116052c68832b19404ac68843),
([1,3,12,20,40,48],0xb5605131561463a883951d20d5466817aa320e4d7105175420d5d46017363414654c835951605ec68835b19405ec68843),
([1,6,6,10,24,24],0x15318514298d3256885182b4532346838a888d12a31851a818d2ea2e01da118d32a10b4aa888d32c61144b194076c6114c),
([1,6,6,10,24,40],0x2c6883a421ad3256885182b453142e8344298d32c68851a23453152e034b03452d0b0b4c56160a6c61144b19407ac6114c),
([1,6,6,10,24,48],0x2c6883bb1a20ea56885182b453117283754c6146c68851a2345311ae030b03452ec0d14aaa160aec61144b19407ec6114c),
([1,6,6,10,48,48],0x1a22c4495a20ee56885182b4531a32821b1a20eec68851a234531a36021b03452ec0d14ab1160c6c61144b194082c6114c),
([1,6,6,24,40,48],0x110ec4b444ad2e3a503a8ea20e918e8284458d2eb8503aae220e91ae028b1940eac6883a46c60a2c61144b19408ac68822),
([1,6,10,12,18,20],0x2b8883eb1a20fac6503db1a20f6346839b1a20f2b0624bac2852eb46026a21693288994cb11609ab1114bb19408ec68823),
([1,6,10,12,18,34],0x2c6883f95320f656883d423a532346832b1320f6c6883d42b8532b46032b01692d0b194cb11617d8b114cb19417ec68152),
([1,6,10,12,18,36],0x2c6884094b40fa066a4c95a20f632a833b1320fac6503da1a8532b46033829693288994cb1161820aca4c9594092c68824),
([1,6,10,12,18,48],0x1a3603ab132102c68840b1a20fda32836aa320fab8883ea1a8531aa602eb01692e88994cb11609e88d14cb19409ec68825),
([1,6,10,18,36,40],0x2c6884188d61463350518d520f616a82daa32102b88840a1a8532b4603594b40fa88994c8a960b288d14c8e940b2c6882a),
([1,6,10,20,40,48],0xb5605150d614599504089d210118e82f46c6101d31051ad421019aa02fb0b410254c8518a960bec68851ae140bec6882f)]
def layer1_7 : Layer := [([1,3,5,6,10,12,24],0x2c68800b0b40b656882e95940ba3a8817a118c6ac65028b1a20a2b88817a214c6a888b1ab0a60a2c0d119b19086ac6811a),
([1,3,5,6,10,12,48],0x2c6880195a200256502895a20a23a8817b1a2002c65028b1a20a2b88817b016866c09919b1a205ec0d119b19086ac6811a),
([1,3,5,6,10,18,24],0x2b88834b1a20d2c68829b1a04823a8817a818c66b88828a838466a70828b1a20a2a11919aa320a288d11ab194066a8c11a),
([1,3,5,6,10,18,40],0x2c68836b1a20d6c68829b1a048227482ab1a20d2b88828a1a846ab88817b1940ba88991a94a60b288d11ab194066a8c11a),
([1,3,5,6,10,20,24],0x2b85037b1a20ddd8502995a20a63a8817a8c607eb2221aae220a2b88817b1940a2c4191ab1a205eb80a1aae1086ac6811a),
([1,3,5,6,10,20,40],0x2c68802b1a20e1d8502995a20a63a8817b1a20deb2221aae220a2b88817b1a20bac4191ab0b40aeb80a1aae1086ac6811a),
([1,3,5,6,10,24,24],0x153181f4298c6a56883895a20d63a8817a888c4aa3181fa818c6696a01ea118c6aa10b18a888c6ac6111ab194066c6811a),
([1,3,5,6,10,24,40],0x2c68803421ac6a56883795a20d227482c4298c6ac68837b1a20d2a7082cb0b40b50b0b1ab0a60aac6111ab194066c6811a),
([1,3,5,6,10,24,48],0x2c68839b1a200e56880295a20da3a881754c607eb85037ae220d2a7082bb1a2002c4191ab1a205ec6111ab194066c6811a),
([1,3,5,6,10,48,48],0x1a22c1295a20e63a50388ea20d598a81eb1a20e6b85038ae220d59aa01eb1a2006c4191ab1a205ec6111ab194066c6811a),
([1,3,5,6,24,24,40],0x11163194458c623a50398ea20e63a8817a888c48ab181f46c607e96a01e22a8c690a631a4688c6ac61119b194066c68819),
([1,3,5,6,24,40,48],0x110ec19444ac663a50038ea200e3a88174458c66b85003ae2200eb88817b19400ec68803b1a205ec61119b194066c68819),
([1,3,5,10,12,18,20],0x2b8502cb1940b2b8502a76220ae3a8817b1a20ea96221aa98846ab88817a60686aa8191ab1a205eb85028a63086aa8c11a),
([1,3,5,10,12,18,24],0x2a8c82eaa320b656502c95a20b23a8817a818c66c6883aa838466b88817a214c6aa11919aa160a2c68828b194046a8c11a),
([1,3,5,10,12,18,48],0x2c6883bb1a20b2c6882bb1a20aa3a8817aa320bab8502ca98846ab88817b19407aa8191ab1a205ec68828b194046a8c11a),
([1,3,5,10,12,24,40],0x2c6883c222ac6a1ad02d8ab20b63a881722a8c6a98d02daa320b6b8881722c4c690b0b1ab110c82c2d02db194046c68811),
([1,3,5,10,12,24,48],0x2c6883db1a20f256502c95a20b23a8817a118c6a98d02eaa320b8d6a02ca214c6a888b1ab1a205ec68800b194046c68811),
([1,3,5,10,12,48,48],0x1a22c1295a20f656503b95a20ed98a81eb1a20f6c6503bb1a20ed9aa01eb19407ac6881eb1a205ec68801b194046c68811),
([1,3,5,10,18,24,34],0x2b8883eb1a20fa3a882a423a46a3a8817a818c65d8882c42b846957082895a20b10b191a56320a2c68120b194045ab011a),
([1,3,5,10,18,24,36],0x2b8883fb1a20fe3a501e8ea20aa3a8817a818c65d8502ca838466b8881795940b2a11919b1a205ec68829b194046a8c11a),
([1,3,5,10,18,24,40],0x2c68840421ac6ac6883fb1a20fa3a88174298c6958c82ea838466b88817aa320b50b0b1a56160a2c68834b194046a8c11a),
([1,3,5,10,18,36,40],0x2c6884188d607e3a501e72a20b147482bb1a20feb8882ba98846ab88817b1a20b2a8191ab1a205ec68829b194046a8c11a),
([1,3,5,10,18,40,40],0x143581f888ac4a23581f881ac6616a81e421ac6ab8883ba98846ab88817811ac6a214b18888ac6ac68835b194046a8c11a),
([1,3,5,10,18,40,48],0x133601f50d607ec688418ea20fa3a8817b1a2102b8882ca98846ab88817b1a20b2a8191ab1a205ec68836b194046a8c11a),
([1,3,5,10,20,24,40],0x2c68842421ac69d8504195a20fe3a88174298c6ab8501e56320baa6602ca6340b50b0b1aa6260aac68837b194046c68811),
([1,3,5,10,20,40,40],0x143581f888ac4a23581f881ac6616a81e421ac6ab8501eae220eeb88817811ac6a214b18888ac6ac68838b194046c68811),
([1,3,5,10,20,40,48],0xb5601f50d607dca503f8ea20fe3a8817b1a210ab8501eae220b2b88817b1940b2c6881eb1a205ec68802b194046c68811),
([1,3,5,10,24,40,48],0x110ec19444ac6656884295a21023a88174458c66c68842b1a2102b88817b1a20f10b0b1ab1a205ec68803b194046c68811),
([1,3,5,10,24,48,48],0x1a22c12443b064a7601f45d807d98a81e445706086ac1a419b069162c1ab1a20f6c6881eb1a205ec68839b194046c68811),
([1,3,6,6,12,24,24],0xd5181f22a8c6a0aca1a8e8446a35481ea888c4a90a319ae0446aa6601ea444c6284631aa508c6ac61112b18286ac68118),
([1,3,6,6,12,24,40],0x2c68804222ac6a0aca1a8e8446a35481e22a8c6a88ca1aae0446ab5081e22c4c6ac0d119b1160aac61112b18286ac68118),
([1,3,6,6,12,24,48],0x2c68805b1a20120aca1a8e8446a35481e354607e88ca1aae0446ab5081eb032862c0d119b13207ac61112b18286ac68118),
([1,3,6,6,12,48,48],0x1a22c1295a20160aca1a8e84469a8681eb1a201688ca1aae04469aa601eb032862c0d119b13207ac61112b18286ac68118),
([1,3,6,6,24,24,40],0x11163194458c623a88058e8446a35481ea888c48ab181fae0446aa6601e22a8c690a631a4688c6ac61112b184466c68118),
([1,3,6,6,24,40,48],0x110ec19444ac663a88048e8446a35481e4458c66b88804ae0446ab5081eb1a2012c6111ab13207ac61112b184466c68118),
([1,3,6,10,12,18,20],0x2b8882eb1a20bab8882db1a048235483eb1a201ab06219ac28466b50828a21686a88991ab1320a2b11119ae140a2a8c11a),
([1,3,6,10,12,18,36],0x2c68843b1a201e066a1ab1a0481c5482c95a20bab8882da1a846ab50834829686a88991ab1160ba0aca1ab1a20aea8c11a),
([1,3,6,10,12,18,48],0x2c68844b13210ec68843b1a0481a9482aaa320bab8882ea1a846ab50829b01686688991ab1320a288d11ab1a20a2a8c11a),
([1,3,6,10,12,20,24],0x2c68808b1320b656882e95a201e354840a428c6690e219b1a201ab5083aa446866888b1ab1160a288ca1ab1940a2c6811a),
([1,3,6,10,12,20,48],0x2c68809b1a20bac6882d95a210e35483fb1a202286621aae220b9d4602ca21686ac09919b13200288ca1ab1940a2c6811a),
([1,3,6,10,12,48,48],0x1a22c12953202656880995a2111a8681eb132026c68809b1a2111aa601eb016866c09919b132006c0d119b1a2006c6811a),
([1,3,6,10,18,36,36],0x1c3501f8cd407e322a128c1a86634681eaa32111886a1aa1a846ab50835819a86a88991ab1320d6314a188c8a86aa8c11a),
([1,3,6,10,18,36,40],0x2c6884588d607e33501fb1a048147482baa3210eb88843a1a846ab50836b1a201e88991ab1320a688d11ab1a20a6a8c11a),
([1,3,6,10,20,20,40],0x1d3101fb1a20298a621a8ab211227483bacc407eb22212ac18866b4601ea19886ac4191a95320e2b10a18ac8886ac6811a),
([1,3,6,10,20,24,36],0x2c6880bb1a2119886a1a8ea210e35482ca8c607d8a621a76220bab4602c95a20bac4191ab1320dd8b0a1a76140a6c6811a),
([1,3,6,10,20,24,48],0x86ac1ab13202ec6880b95a211635484122a70688ad41aa9c20b6a6602ab1a2022c4191aaa160dec6111aae140dec6811a),
([1,3,6,10,20,36,48],0x190ac1995a202d912a198ea201e35482bb1a202d916219ae2201eb5082bb1a20b6c4191ab13200d8b0a1a76140a6c6811a),
([1,3,6,10,20,40,48],0xb5601f50d607e56880b89d210e27482bb13202dd3101fad4210eb5082bb1a20bac4191a953200ac6111ab1a200ac6811a),
([1,3,6,10,20,48,48],0x1a22c122d5807d90ac19655807da8681e21ab069915418611b069942c1ab1a2026c4191ab1320e6c6111aae140e2c6811a),
([1,3,6,12,12,48,48],0x1a22c1294b407e0a5a1a8ea2029a8681eb0b407e885a1aae22029aa601eb08684ac05a19b11607ac0ca18b08686ac68811),
([1,3,6,12,20,24,36],0x2b88847b1a211c88ea1a8ea20b635483ca428c648ae21a76220ba96a02d22c686a56882ea6260b58b0a1ab190882c68811),
([1,3,6,12,20,24,40],0x2c6880c222ac6ac688478ea202e35484222a8c6a90e219ae2202296a02e22c4c6ac4c82db1160aa88ca1ab1940d2c68811),
([1,3,6,12,20,40,40],0xc5581f888ac4a10ab19855607e26681e222ac6a86621aae22026b5083d8454c62046b1a850ac6a88ca1ab1940d6c68811),
([1,3,6,12,20,40,48],0xb5601f315607e3a88478ea2119466841b1a203286621aae220b9d4602ca21686ac6882e95160b288ca1ab1940dac68811),
([1,3,6,12,24,40,48],0x110ec19444ac6656880c8d5202d46683f4458c66c6880cad4202d56603f22c4c6ac4c82db1160aac68804b19400ec68811),
([1,3,6,12,24,48,48],0x1a22c12443b064a7601f45d807da8681e445706086ac1a419b069162c1ab0b407ec4c809b1160eec68805b1940e6c68811),
([1,3,12,12,20,48,48],0x1a22c122d5807d90ac19655807da8681e21ab069915418611b069942c1ab08684a98d01fb11607a885a1aa60686ac68811),
([1,3,12,20,24,36,40],0x2c6880d842ac6610ea198d5203234684022a8c688ae21aad42032b460408456866c4c847b1160fac68847b1940fac68811),
([1,6,6,10,24,40,48],0x110ec19444ac6656881f82b446918e8094458c66c6881fa2344691ae009b0344650b0b1a46c6112c61112b194012c6111a),
([1,6,6,10,24,48,48],0x1a22c12443b064a7601f82b4469172805445706086ac1a419b069162c1ab034466c0d118aa1602ac61112b194016c6111a),
([1,6,10,12,18,20,24],0x2b4600eb11603ac6500eb1a203a34680da11706a86541aa1a306ab46006a446866a11919b11601ab11119b19401ac68806),
([1,6,10,12,18,20,34],0x2b88849b1a2126c68848423a46a346847b1a203ab0621942b8469d4602ea2168690b191a95160b98b111aae140b6c68120),
([1,6,10,12,18,20,40],0x2c6880f811ac6ac65049b1a212622e80cb11603ab06219ac28466b460088294c6a0a8b1a951601eb11119b1940bac6882e),
([1,6,10,12,18,34,48],0x1a06c198ab21263a8849684a465a8682daa32126b888496858465aa602db0168650b191ab1160b58b111ab1940b6c68120),
([1,6,10,12,18,36,48],0x1a3601f94b403e066a1a8ea212598a80bb13203eb85049a1a8469aa600b829686a88991ab1160ba0aca1a959410ec68843),
([1,6,10,18,36,40,48],0x86a51a222746888d51a8d52120c6a84554c603dd3100fa1a8469aa604694b403e88991a8a9611a88d11a8e9411ac68845)]
def layer1_8 : Layer := [([1,3,5,6,10,12,24,48],0x2c6882db0b407650ca40943450217502fa118c2a98d01eaa32078d6a01ca214c2a888b0ab0a6062c0d109b19082ac6810a),
([1,3,5,6,10,12,48,48],0x1a22c0295a20b582a53b61194ed98a80eb1a20b582ac3b611b0ed9aa00eb016826c09909b1a201ec0d109b19082ac6810a),
([1,3,5,6,10,20,40,48],0xb5600f50d603d99503389d20cd99501bb1a20cab2220aac44502b5081bb032902c4190ab0b406eb80a0aae1082ac6810a),
([1,3,5,6,10,24,40,48],0x110ec09444ac2656883295a20c0c6a82f4458c26c68832b1a20c0d6a02fb0b40750b0b0ab0a606ac6110ab194026c6810a),
([1,3,6,6,12,24,40,48],0x110ec09444ac260aca0a8e8442946682f4458c2688ca0aae0442956602f22c4c2ac0d1092ac60d2c61102b18282ac68108),
([1,3,6,6,12,24,48,48],0x1a22c02443b0260aca0a8e84429a8680e445702086ac0a419b029162c0ab032822c0d109b1160aec61102b18282ac68108),
([1,3,6,10,12,18,20,24],0x286a13ca2264f288d13cb1a0441474830a11702a86540aa1a302aa66018a446826a11909aa16062b11109b1a20aaa8c10a),
([1,3,6,10,12,18,36,40],0x2c68835842ac2610ea09b1a044147481b1622cf858ca3ea1a842ab5082684568260a8b0a9422cfa0aca0a94328faa8c10a),
([1,3,6,10,12,20,24,48],0x86ac0aa6260e698d03995a20d547483222a70288ad40aa1a84f2a6601aa446826888b0aa62607a88ca0aa63407ac6810a),
([1,3,6,10,12,20,48,48],0x1a22c022d5803d90ac090d194e9a8680e21ab029915408611b029942c0aa21682ac09909b1160a688ca0a60ab0eec6810a),
([1,3,6,10,20,20,40,40],0x143580f888ac098a620a881ac2626680e421ac2ab22202ac18826b4600e811ac2a214b08888ac2ab10a08ac8882ac6810a),
([1,3,6,10,20,24,36,48],0x190ac09b1a20d9912a098d520cd98a81e22a702991620915a30f8b15441a6340e6c4190ab1320c98b0a0a66c40cec6810a),
([1,3,6,12,20,24,40,48],0x110ec09444ac263a88378ea20d94668304458c248ad40aa5a80e48a9c4022c4c2a98983922a8d0288ca0ab1940c2c68801),
([1,3,12,20,24,36,40,48],0x86a50a222742888d50a6a520dda8682e4458c259162096ac20ddaa602e84568262ac83756160c23a883776140c2c68801),
([1,6,10,12,18,20,24,34],0x156603956160e5d85039423a429a86837a11702a86540aa1a302856a13ca4468250b190a16264f18b110a16344f2c68110),
([1,6,10,12,18,20,40,48],0x1846c0a811ac299b10396ac20e518e836a8c60e18a540a62a3029d460358294c2a0a8b0a95160d6b11109a6340daa8c836)]
def layer2_2 : Layer := [([1,2],0x1ab08028ab200a3a88028d50406354801aa3200ab88802ad40406b50801b1a200ac4c101b132006c68101b1a2006c68800)]
def layer2_3 : Layer := [([1,2,3],0x1ab08008ab20023a88008d5043235480caa32002b88800ad40432b5080cb1a2002c4c10cb132032c6810cb1a2032c68109),
([1,2,5],0x1d8880495a20123a88038ea200a3a880eb1a2012b88803ae2200ab8880eb1a200ec68802b1a203ac68801b194026c6880c),
([1,2,12],0x2c68807953201a5688068d50412354804b13201ac68806ad40412b50804b1a2016c4c103b13200ec68103b1a200ec68800)]
def layer2_4 : Layer := [([1,2,3,12],0x2c6880295320065688018d50456354815b132006c68801ad40456b50815b1a2002c4c115b132056c68115b1a2056c68112),
([1,2,5,6],0x1d8880495a20123a88038ea045e3a8817b1a2012b88803ae2045eb88817b1a200ec68117b1a205ec61112b19404ac68115),
([1,2,5,10],0x2c68807953041a5688068ab045e3a8817b13041ac68806aa3045eb88817b1a2016c41912b1a205ec68117b19404ac4c115),
([1,2,5,12],0x2c6880a95a20265688088ea201a3a8817b1a2026c68808ae2201ab88817b1a2076c68805b1a205ec68803b19404ac68815),
([1,2,5,24],0x2b8880cb1a20323a880a8ea201e3a8817b1a202eb88809ad4041ab88817b1a2026c4c106b1a205ec68804b19404ac68815),
([1,2,12,12],0x2c6880d953207a56881e8d5042e35480bb13207ac6881ead4042eb5080bb08684ec4c11db132076c6811db1a2076c68800),
([1,2,12,20],0x2b88810b1a2042c6880f8d5043235480cb1a203ab8881ead40426b50809b1a207ac4c109b132026c68108b1a2022c68801),
([1,2,12,48],0x1ab080d8ab20423a88106a50429a9480aaa32042b888106ac0429ab080ab1a2036c4c10ab13202ac6810ab1a202ac68802)]
def layer2_5 : Layer := [([1,2,3,12,12],0x2c68800953209e5688278d5047a35481eb13209ec68827ad4047ab5081eb086872c41928b1160a2c61128b1940a2c6811b),
([1,2,3,12,20],0x2b88803b1a200ec688028d5047a35481eb1a2006b88827ad4047ab5081eb1a209ec4c11eb13207ac6811eb1a207ac6811b),
([1,2,3,12,48],0x1ab08008ab200e3a88038d5047a35481eaa3200eb88803ad4047ab5081eb1a2002c4c11eb13207ac6811eb1a207ac6811b),
([1,2,5,6,12],0x2c6880695a20165688048ea04823a8820b1a2016c68804ae20482b88820b086892c68120b1a2082c60a24b190892c6811e),
([1,2,5,6,24],0x2b88808b1a20223a88068ea04823a8820b1a201eb88805ae20482b88820b1a2016c68120b1a2082c6111bb19406ec6811e),
([1,2,5,10,12],0x2c6880a95304265688098ab04823a8820b130426c68809aa30482b88820b13049ac4191bb1a2082c68120b19406ec4c11e),
([1,2,5,10,20],0x2c6880eb1a2036c6880c8ab04823a8820b1a202eb88826aa30482b88820b1a2026c4191bb1a2082c68120b19406ec4c11e),
([1,2,5,10,48],0x2c6880f953043a56880e8ab04823a8820b13043ac6880eaa30482b88820b1a202ac4191bb1a2082c68120b19406ec4c11e),
([1,2,5,12,20],0x2b88812b1a204ac688118ea20323a8820b1a2042962224ae22026b88820a606892c68809b1a2082c68804a630892c6881e),
([1,2,5,12,24],0x2c68814b1a204e5688128ea203a3a8820aa3209ec68810ae2202eb88820b0344a6c4c109b1a2082c68805b19406ec6881e),
([1,2,5,12,48],0x2c6881595a20523a88128ea20363a8820b1a2052b88812ae22036b88820b1a209ac6880ab1a2082c68806b19406ec6881e),
([1,2,5,24,24],0x1570827563209e3a88158ea203e3a8820a888c72a70827a9c049a96a028aa3209ea8c126a6260a2c68807b19406ec6881e),
([1,2,5,24,40],0x2c6881652b209e3a88148d5043a3a8820563209eb88814ad4043ab88820b1a204ec4c10cb1a2082c68808b19406ec6881e),
([1,2,12,12,48],0x2c68817953209e5688276a50455a94815b13209ec688276ac0455ab0815b086872c4c126b13209ac68126b1a209ac68800),
([1,2,12,20,24],0x2b50818b132062c688188d5045a354816a428c8e90e223ad40442b50810a44688ec4c110b132042c68110b1a2042c68801),
([1,2,12,20,36],0x1d8881895a206088ea248d5044e354813b1a20608ae224ad4044eb5081322c6892c4c113b13204ec68111b1a2046c68802),
([1,2,12,20,40],0x2c688198ab209e56881889d0452274814b132062b88827ad40452b5081416344a654c112953204ac68112b1a204ac68803)]
def layer2_6 : Layer := [([1,2,3,12,12,48],0x2c68800953207656881d8d50452354814b132076c6881dad40452b50814b08684ac4191eb11607ac6111eb19407ac68111),
([1,2,3,12,20,24],0x2b50801b132006c688018d50452354814a428c6690e219ad40452b50814a446866c4c114b132052c68114b1a2052c68111),
([1,2,3,12,20,36],0x1d8880195a200488ea1a8d50452354814b1a20048ae21aad40452b5081422c686ac4c114b132052c68114b1a2052c68111),
([1,2,3,12,20,40],0x2c688028ab20765688018d50452354814b132006b8881dad40452b50814163447ec4c114b132052c68114b1a2052c68111),
([1,2,5,6,12,20],0x2b88804b1a2012c642208ea045a3a8816b1a200e86621aae2045ab88816a21686ac68116b1a205a88ca1aa63086ac68114),
([1,2,5,6,12,24],0x2c68805b1a20865688048ea045a3a8816aa32076c68803ae2045ab88816b08686ac68116b1a205ac60a1ab19086ac68114),
([1,2,5,6,12,48],0x2c6882295a20163a88048ea045a3a8816b1a2016b88804ae2045ab88816b08686ac68116b1a205ac60a1ab19086ac68114),
([1,2,5,6,24,24],0x157081d56320763a88228ea045a3a8816a888c4aa7081da1a847a96a01eaa3207688991ea62607ac61111b194046c68114),
([1,2,5,6,24,40],0x2c6880652b20763a88058ea045a3a88165632076b88805ae2045ab88816b1a2086c68116b1a205ac61111b194046c68114),
([1,2,5,10,12,20],0x2c68808b1a2092c688238ab045a3a8816b1a201e96221aaa3045ab88816a60686ac41911b1a205ac68116a63086ac4c114),
([1,2,5,10,12,48],0x2c6882595304225688088ab045a3a8816b130422c68808aa3045ab88816b130472c41911b1a205ac68116b194046c4c114),
([1,2,5,10,20,24],0x2c68827b13049ac688268ab045a3a8816a8c607eb1111faa3045ab88816b1a201ec41911b1a205ac68116b194046c4c114),
([1,2,5,10,20,36],0x2c6880995a2099982a1a8ab045a3a8816b1a20999a221aaa3045ab88816b1a208ec41911b1a205ac6811666c086ac4c114),
([1,2,5,10,20,40],0x2c6880a8ab04725688268ab045a3a8816b13049ab8881caa3045ab88816b1a2092c41911b1a205ac68116b194046c4c114),
([1,2,5,10,20,48],0x1ab081db1a202ac688098ab045a3a8816b1a209dd1111faa3045ab88816b1a2022c41911b1a205ac68116b194046c4c114),
([1,2,5,10,48,48],0x1a22c124e52075a9481d423a47998a81e4ec2075ab081d42b84799aa01eb1a2096c41911b1a205ac68116b194046c4c114),
([1,2,5,12,20,24],0x2b8880cb1a2032c6880b8ea20263a8816a428c6690e219ae2201eb88816a446866c68807b1a205ac68803a63086ac68814),
([1,2,5,12,20,36],0x1d8880b95a202c88ea1a8ea208e3a8816b1a202c8ae21aae2208eb8881622c686ac68823b1a205ac6422066c086ac68814),
([1,2,5,12,20,40],0x2c6880d8ab207656880b8ea209a3a8816b1a203296221aae22022b88816a60686ac68824b1a205ac68804a63086ac68814),
([1,2,5,12,24,40],0x2c6880e222ac6a56880c8ea209e3a881622a8c6ac6880cae2209eb8881622c4c6ac4c123b1a205ac68821b194046c68814),
([1,2,5,12,24,48],0x13b081db1a203a56880d8ea202a3a8816154647eb8880cad4049ab88816b03447ec4c108b1a205ac68805b194046c68814),
([1,2,5,12,48,48],0x1a22c124e52075a9481d6a5047198a81e4ec2075ab081d6ac04719aa01eb1a2072c68825b1a205ac68822b194046c68814),
([1,2,5,24,40,48],0x110ec19444ac663a880e8d504263a88164458c66b8880ead40426b88816b1a203ac4c109b1a205ac68806b194046c68814),
([1,2,12,12,48,48],0x1a22c124e52075a9481d6a50471a9481c4ec2075ab081d6ac0471ab081cb08684ac4c11cb132072c6811cb1a2072c68800),
([1,2,12,20,24,36],0x2b8880fb1a203c88ea1a8d5043a35480ea428c648ae21aad40432b5080c22c686ac4c10cb132032c6810bb1a202ec68801),
([1,2,12,20,40,48],0x35611f115647e3a880f51d043547480daa3203c57111f7540435d5080d163447e54c10d9532036c6810db1a2036c68802)]
def layer2_7 : Layer := [([1,2,3,12,12,48,48],0x1a22c024e52035a9480d6a0a439a8680e4ec2035ab080d6a88439aa600eb08680ac4190eb11603ac6110eb19403ac68101),
([1,2,3,12,20,24,36],0x2b8881fb1a207c88ea0a8d50412354804a428c248ae20aad40412b5080422c682ac4c104b132012c68104b1a2012c68101),
([1,2,3,12,20,40,48],0x35610f115643e3a881f8d50412354804aa3207c57110fad40412b50804163443ec4c104b132012c68104b1a2012c68101),
([1,2,5,6,12,20,24],0x2b88811b1a2046c642108ea041a3a8806a428c2690e209a1c4462971018a44682688d118a63406288ca0aa63082ac68104),
([1,2,5,6,12,20,40],0x2c688208ab2036c6421081d446a17501ab1a204686620aae2041ab88806a21682ac0d119b0b406688ca0aa63082ac68104),
([1,2,5,6,12,24,48],0x13b080db1a20465688208ea041a3a8806154643eb88811a1c446e97101bb08682ac68106b1a201ac60a0ab19082ac68104),
([1,2,5,6,24,40,48],0x110ec09444ac263a88118ea041a3a88064458c26b88811ae2041ab88806b1a2046c68106b1a201ac61101b194006c68104),
([1,2,5,10,12,20,24],0x288991ea63407688991d8ab041a3a8806a428c2690e209aa3041ab88806a446826888b0aa62606288d118a63082ac4c104),
([1,2,5,10,12,20,48],0x1ab080db1a2052c688138ab041a3a8806a22647a96220a1538472a70816a60682ac41901b1a201ac68106a63082ac4c104),
([1,2,5,10,20,36,48],0x190ac0995a205d912a098ab041a3a8806b1a205d916209aa3041ab88806b1a204ec41901b1a201ac6810666c082ac4c104),
([1,2,5,10,20,40,48],0x35610f50d603e5688178ab041a3a8806b1a205dd1110faa30419570816b1a2052c41901b1a201ac68106b194006c4c104),
([1,2,5,12,20,24,36],0x2b88821b1a208488ea0a8ea204e3a8806a428c248ae20aa1a8474d7101822c682a88991d3634062c6421066c082ac68804),
([1,2,5,12,20,24,40],0x2c68822222ac2ac688218ea205e3a880622a8c2a90e209a1a847ab8880622c4c2a98d01d3626062c68811a63082ac68804),
([1,2,5,12,20,40,48],0x35610f115643e3a8821715045a3a8806b1a208a96220aae22052b88806a60682ac68814b1a201ac68820a63082ac68804),
([1,2,5,12,24,40,48],0x110ec09444ac265688228d5045a3a88064458c26c68822ad4045ab8880622c4c2ac4c113b1a201ac68811b194006c68804),
([1,2,12,20,24,36,40],0x2c68823842ac2610ea098d5048a35482222a8c288ae20aad4048ab508228456826c4c121b132086c68121b1a2086c6881f)]
def layer3_3 : Layer := [([1,2,4],0x1d8880095a20023a42068ea041a3a8806b1a2002b84206ae2041ab88806b19081ac68106b1a201ac61104b194012c68804)]
def layer3_4 : Layer := [([1,2,4,24],0x2b88800b1a20023a42068ea041a3a8806b1a2032b84206ae2041ab88806b19081ac68106b1a201ac61104b194012c68804)]
def layer3_5 : Layer := [([1,2,4,24,40],0x2c6880012b443a3a42068ea041a3a8806163443ab84206ae2041ab88806b19081ac68106b1a201ac61104b194012c68804)]
def layer3_6 : Layer := [([1,2,4,24,40,48],0x110ec09444ac263a42058ea04163a88054458c26b84205ae20416b88805b190816c68105b1a2016c61103b19400ec68803)]
def init0 : Layer := [([],0x8d11402b44400b110c02c64200b1a0402c68800)]
def init1 : Layer := [([1],0x8d1a002b46000b116002c65000b1a2002c68801)]
def init2 : Layer := [([1,2],0x8d52002b50800b132002c68800b1a0406c68801)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer0_0 : checkLayer blocked layer0_0 layer0_1 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer0_1 : checkLayer blocked layer0_1 layer0_2 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer0_2 : checkLayer blocked layer0_2 layer0_3 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer0_3 : checkLayer blocked layer0_3 layer0_4 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer0_4 : checkLayer blocked layer0_4 layer0_5 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer0_5 : checkLayer blocked layer0_5 layer0_6 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer0_6 : checkLayer blocked layer0_6 layer0_7 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer0_7 : checkLayer blocked layer0_7 layer0_8 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer0_8 : checkLayer blocked layer0_8 layer0_9 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer0_9 : checkLayer blocked layer0_9 layer0_10 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer0_10 : checkLayer blocked layer0_10 [] moves4 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer1_1 : checkLayer blocked layer1_1 layer1_2 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer1_2 : checkLayer blocked layer1_2 layer1_3 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer1_3 : checkLayer blocked layer1_3 layer1_4 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer1_4 : checkLayer blocked layer1_4 layer1_5 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer1_5 : checkLayer blocked layer1_5 layer1_6 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer1_6 : checkLayer blocked layer1_6 layer1_7 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer1_7 : checkLayer blocked layer1_7 layer1_8 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer1_8 : checkLayer blocked layer1_8 [] moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer2_2 : checkLayer blocked layer2_2 layer2_3 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer2_3 : checkLayer blocked layer2_3 layer2_4 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer2_4 : checkLayer blocked layer2_4 layer2_5 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer2_5 : checkLayer blocked layer2_5 layer2_6 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer2_6 : checkLayer blocked layer2_6 layer2_7 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer2_7 : checkLayer blocked layer2_7 [] moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer3_3 : checkLayer blocked layer3_3 layer3_4 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer3_4 : checkLayer blocked layer3_4 layer3_5 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer3_5 : checkLayer blocked layer3_5 layer3_6 moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_layer3_6 : checkLayer blocked layer3_6 [] moves2 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_init0 : checkLayer blocked init0 layer1_1 moves1 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_init1 : checkLayer blocked init1 layer2_2 moves1 = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_init2 : checkLayer blocked init2 layer3_3 moves1 = true := by decide +kernel
end Routes

/- Replay of low/x.rows and low/x.cert. Coverage is proved separately by Routes.walk_sound, walk_all and agree. -/
namespace E1182Partial

abbrev V := Fin 19

/-- The low six bits are the neighbors of label 6, the next six of 7, etc. -/
def column (row : ℕ) (x : V) : ℕ := (row >>> (6 * (x.val - 6))) % 64

def Matches (C : SimpleGraph V) (lab : V ↪ V) (n row : ℕ) : Prop :=
  (∀ i j : V, i.val < 6 → j.val < 6 → ¬ C.Adj (lab i) (lab j)) ∧
  (∀ i j : V, i.val < 6 → 6 ≤ j.val → j.val < 6 + n →
    (C.Adj (lab i) (lab j) ↔ (column row j).testBit i.val = true))

private def mask : ℕ := 618970019714747783169716278

private def Fits (C : SimpleGraph V) : Prop :=
  ∃ f : Fin 10 ↪ V, ∀ i j, i < j →
    mask.testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

private def absent (n r : ℕ) (x y : V) : Bool :=
  if x.val < 6 + n ∧ y.val < 6 + n then
    if x.val < 6 then
      if y.val < 6 then true else !(column r y).testBit x.val
    else if y.val < 6 then !(column r x).testBit y.val
    else (column r x &&& column r y) != 0
  else false

variable {C : SimpleGraph V} {lab : V ↪ V} {n r : ℕ}

private theorem absent_sound (ht : C.CliqueFree 3) (hm : Matches C lab n r)
    {x y : V} (h : absent n r x y = true) : ¬ C.Adj (lab x) (lab y) := by
  intro e
  unfold absent at h
  split at h
  case isFalse => contradiction
  rename_i bounds
  split at h <;> rename_i hx
  · split at h <;> rename_i hy
    · exact hm.1 x y hx hy e
    · simp [(hm.2 x y hx (le_of_not_gt hy) bounds.2).mp e] at h
  split at h <;> rename_i hy
  · simp [(hm.2 y x hy (le_of_not_gt hx) bounds.1).mp e.symm] at h
  apply (bne_iff_ne.mp h)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < 6
  · rw [Nat.testBit_and]
    by_contra! hb
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp (Bool.eq_true_of_not_eq_false hb)
    let z : V := ⟨i, by omega⟩
    exact ht {lab z, lab x, lab y} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(hm.2 z x hi (le_of_not_gt hx) bounds.1).mpr h₁, (hm.2 z y hi (le_of_not_gt hy) bounds.2).mpr h₂, e⟩)
  · apply Nat.testBit_lt_two_pow
    apply Nat.and_lt_two_pow
    exact lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 64))
      (Nat.pow_le_pow_right (by decide : 2 > 0) (le_of_not_gt hi))

/-- Bit 19*x+y records an ordered pair of labels. Both orientations are
    inserted; the invariant needs only the recorded-to-actual direction. -/
private def Records (bits : ℕ) (R : V → V → Prop) : Prop :=
  ∀ x y : V, bits.testBit (19 * x.val + y.val) = true → R x y

private def addPair (bits : ℕ) (x y : V) : ℕ :=
  bits ||| 2 ^ (19 * x.val + y.val) ||| 2 ^ (19 * y.val + x.val)

private theorem addPair_sound {bits : ℕ} {R : V → V → Prop} {x y : V}
    (h : Records bits R) (hxy : R x y) (hyx : R y x) : Records (addPair bits x y) R := by
  intro i j hij
  simp only [addPair, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq] at hij
  have uniq (a b : V) (h : 19 * a.val + b.val = 19 * i.val + j.val) : i = a ∧ j = b := by
    rcases lt_trichotomy i.val a.val with hlt|heq|hgt
    · omega
    · exact ⟨Fin.ext heq, Fin.ext (by omega)⟩
    · omega
  rcases hij with (old | fwd) | rev
  · exact h i j old
  · obtain ⟨rfl,rfl⟩ := uniq x y fwd
    exact hxy
  · obtain ⟨rfl,rfl⟩ := uniq y x rev
    exact hyx

private def neighbors (yes : ℕ) (x : V) : ℕ := (yes >>> (19 * x.val)) % 2^19

private def blocked (yes no : ℕ) (x y : V) : Bool :=
  no.testBit (19 * x.val + y.val) || (neighbors yes x &&& neighbors yes y) != 0

variable {yes no : ℕ}

private theorem blocked_sound (ht : C.CliqueFree 3)
    (hy : Records yes (fun i j => C.Adj (lab i) (lab j)))
    (hn : Records no (fun i j => ¬ C.Adj (lab i) (lab j)))
    {x y : V} (h : blocked yes no x y = true) : ¬ C.Adj (lab x) (lab y) := by
  unfold blocked at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact hn x y h
  intro e
  apply bne_iff_ne.mp h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_contra! hb
  have hi := Bool.eq_true_of_not_eq_false hb
  simp only [Nat.testBit_and, neighbors, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Bool.and_eq_true, decide_eq_true_eq] at hi
  let z : V := ⟨i,hi.1.1⟩
  exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨e, hy x z hi.1.2, hy y z hi.2.2⟩)

/-- Five bits per witness label, low label first. Reducing modulo 19 keeps
    decoding total; injectivity is checked on the decoded labels. -/
private def atLabel (w i : ℕ) : V :=
  ⟨((w >>> (5 * i)) % 32) % 19, Nat.mod_lt _ (by decide)⟩

/-- Check all increasing pairs, using both the row and the branch history. -/
private def check (k m n r w yes no : ℕ) : Bool :=
  (List.range k).all fun j => (List.range j).all fun i =>
    let x := atLabel w i
    let y := atLabel w j
    (x.val != y.val) && (m.testBit (i * 10 + j) || absent n r x y ||
      blocked yes no x y)

private theorem check_sound (ht : C.CliqueFree 3) (hm : Matches C lab n r)
    (hy : Records yes (fun i j => C.Adj (lab i) (lab j)))
    (hn : Records no (fun i j => ¬ C.Adj (lab i) (lab j))) {k m w : ℕ}
    (hc : check k m n r w yes no = true) :
    ∃ f : Fin k ↪ V, ∀ i j, i < j →
      m.testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j) := by
  let f := fun i : Fin k => lab (atLabel w i.val)
  have pairs (i j : Fin k) (hij : i < j) : f i ≠ f j ∧
      (m.testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)) := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp hc j.val (List.mem_range.mpr j.isLt))
      i.val (List.mem_range.mpr hij)
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
    refine ⟨fun he => h.1 (congrArg Fin.val (lab.injective he)), ?_⟩
    intro hb
    rcases h.2 with ((h|h)|h)
    · simp [hb] at h
    · exact absent_sound ht hm h
    · exact blocked_sound ht hy hn h
  have hf : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact ((pairs i j h).1 he).elim
    · exact h
    · exact ((pairs j i h).1 he.symm).elim
  exact ⟨⟨f, hf⟩, fun i j hij => (pairs i j hij).2⟩


private inductive Tree where
  | indep (w : ℕ)
  | fit (w : ℕ)
  | split (x y : V) (edge nonedge : Tree)

private def replay (n r : ℕ) : Tree → ℕ → ℕ → Bool
  | .indep w, yes, no => check 7 0 n r w yes no
  | .fit w, yes, no => check 10 mask n r w yes no
  | .split x y edge nonedge, yes, no =>
    replay n r edge (addPair yes x y) no && replay n r nonedge yes (addPair no x y)

private theorem replay_sound (ht : C.CliqueFree 3)
    (h7 : ∀ I : Finset V, I.card = 7 → ¬ C.IsIndepSet (I : Set V))
    (hm : Matches C lab n r) (t : Tree)
    (hy : Records yes (fun i j => C.Adj (lab i) (lab j)))
    (hn : Records no (fun i j => ¬ C.Adj (lab i) (lab j)))
    (hc : replay n r t yes no = true) : Fits C := by
  induction t generalizing yes no with
  | fit w => exact check_sound ht hm hy hn (k := 10) (m := mask) (w := w) hc
  | indep w =>
    obtain ⟨f,hf⟩ := check_sound ht hm hy hn (k := 7) (m := 0) (w := w) hc
    exfalso
    apply h7 (Finset.univ.map f) (by simp)
    intro x hx y hy' hxy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hy'
    rcases lt_trichotomy i j with h|h|h
    · exact hf i j h (Nat.zero_testBit _)
    · exact (hxy (congrArg f h)).elim
    · exact fun e => hf j i h (Nat.zero_testBit _) e.symm
  | split x y edge nonedge ih₁ ih₂ =>
    simp only [replay, Bool.and_eq_true] at hc
    by_cases e : C.Adj (lab x) (lab y)
    · exact ih₁ (addPair_sound hy e e.symm) hn hc.1
    · exact ih₂ hy (addPair_sound hn e (fun h => e h.symm)) hc.2

-- Generated by generate_partial.py from low/x.rows and low/x.cert.
-- Each split records its endpoints and then its edge and nonedge subtrees.
private def casesX : List ((ℕ × ℕ) × Tree) := [
-- begin generated trees
  ((2, 0x41), (.indep 0x1cc520c41)),
  ((3, 0x30c1), (.indep 0x20e629062)),
  ((3, 0x30c3), (.indep 0x20e629062)),
  ((4, 0x103081), (.split 6 7
    (.split 7 9
      (.fit 0x832892141807)
      (.fit 0x832892041c26))
    (.indep 0x20e629062))),
  ((4, 0x143081), (.fit 0x83289263a020)),
  ((4, 0x244081), (.split 7 8
    (.split 7 9
      (.fit 0xa410d213a0c0)
      (.fit 0xa408d2241cc0))
    (.fit 0xa4104e04a066))),
  ((4, 0x245081), (.fit 0xa4189013a4c0)),
  ((4, 0x2450c1), (.fit 0xa4104e61a120)),
  ((4, 0x1450c3), (.indep 0x250731483)),
  ((4, 0x1850c3), (.indep 0x250731483)),
  ((4, 0x2450c3), (.fit 0xa4189060a4e0)),
  ((5, 0x18604081), (.split 7 8
    (.split 6 8
      (.fit 0xa2080c351c89)
      (.fit 0xa1100c352089))
    (.fit 0xa0104e352089))),
  ((5, 0xc305081), (.split 6 7
    (.split 7 8
      (.split 7 9
        (.split 6 10
          (.fit 0xa4184e042846)
          (.indep 0x292831481))
        (.fit 0xa4184e042446))
      (.fit 0xa4004e352049))
    (.fit 0xa4080c251c69))),
  ((5, 0x1430c081), (.split 7 10
    (.split 6 10
      (.fit 0xa4080c249c68)
      (.fit 0xa1200c34a848))
    (.fit 0xa0204e34a848))),
  ((5, 0xa2850c1), (.fit 0xa438903504c9)),
  ((5, 0x14286181), (.split 9 10
    (.split 6 10
      (.fit 0xa4180c242427)
      (.fit 0xa3200c142847))
    (.fit 0xa020d2712901))),
  ((5, 0x21449143), (.fit 0xc1188e44a145)),
  ((7, 0x2860c185081), (.split 6 10
    (.split 7 8
      (.split 7 10
        (.split 6 9
          (.split 6 11
            (.split 9 12
              (.split 8 11
                (.fit 0x164015814a847)
                (.fit 0x1640810562542))
              (.fit 0x1215010460cab))
            (.split 6 12
              (.split 9 11
                (.split 7 11
                  (.fit 0x1640958042846)
                  (.fit 0x164080c261caa))
                (.fit 0x1215010460cab))
              (.fit 0xc0104e36148b)))
          (.fit 0x832980249c28))
        (.fit 0xa4184e042846))
      (.fit 0xa418109128e1))
    (.fit 0xa4180c14a847))),
  ((7, 0x30c0c185081), (.split 6 7
    (.split 6 10
      (.fit 0xa4184e042846)
      (.fit 0xa4180c14a847))
    (.fit 0x62080c461cab))),
  ((7, 0x2450c285081), (.split 7 8
    (.split 8 9
      (.split 6 11
        (.split 6 12
          (.split 6 10
            (.split 7 12
              (.split 7 11
                (.split 7 10
                  (.split 6 9
                    (.fit 0x1642810153069)
                    (.fit 0xa430d22400e1))
                  (.fit 0x143201013ad85))
                (.fit 0xa3204e042c46))
              (.fit 0x83284e043046))
            (.fit 0x8128d48130c0))
          (.fit 0x612158812cc0))
        (.fit 0x6129168130c0))
      (.fit 0x1002916153069))
    (.fit 0x10020d413ad85))),
  ((7, 0x2850c285081), (.split 7 10
    (.split 7 12
      (.split 6 10
        (.split 6 11
          (.split 6 12
            (.split 7 11
              (.split 7 8
                (.fit 0x185201014ad42)
                (.fit 0xa438903484c0))
              (.fit 0xa3204e042c46))
            (.fit 0x82280c14b067))
          (.fit 0xa119168128c0))
        (.fit 0xa120d4812cc0))
      (.fit 0x80115891a8e1))
    (.fit 0x80289491b0e1))),
  ((7, 0x30c0c285081), (.split 6 7
    (.split 6 10
      (.fit 0xa4184e042846)
      (.fit 0xa4100c14a867))
    (.fit 0x62080c461cab))),
  ((7, 0x24614285081), (.split 6 10
    (.split 6 12
      (.split 6 11
        (.split 7 12
          (.split 7 11
            (.split 7 10
              (.split 7 8
                (.split 6 9
                  (.fit 0x1855010159069)
                  (.fit 0xa430d22400e1))
                (.fit 0xa438903484c0))
              (.fit 0xa3204e042846))
            (.fit 0xa2380c358489))
          (.fit 0x83284e043046))
        (.fit 0xa2200c14ac67))
      (.fit 0x6121588128c0))
    (.fit 0x6129148130c0))),
  ((7, 0x30614285081), (.split 6 11
    (.split 7 10
      (.split 7 12
        (.split 6 12
          (.split 7 11
            (.split 6 10
              (.split 7 8
                (.split 6 9
                  (.fit 0x1855810148d42)
                  (.fit 0xa430d22400e1))
                (.fit 0xa438903484c0))
              (.fit 0xa3304e250088))
            (.fit 0xa2380c358489))
          (.split 6 10
            (.split 6 9
              (.split 7 11
                (.split 7 8
                  (.fit 0x18508d6042846)
                  (.fit 0xa438903484c0))
                (.fit 0xa2380c358489))
              (.fit 0xc0188a4624e1))
            (.fit 0x612980253088)))
        (.split 7 11
          (.split 7 8
            (.split 6 10
              (.split 6 9
                (.split 6 12
                  (.fit 0x185009414ac67)
                  (.fit 0x185080c259c6a))
                (.fit 0xa430d22400e1))
              (.fit 0xa3304e250088))
            (.fit 0xe118904618a0))
          (.fit 0x4029c235b089)))
      (.fit 0xa3204e042846))
    (.fit 0xa2200c14ac67))),
  ((7, 0x1230a1850c1), (.split 6 9
    (.split 7 11
      (.split 6 10
        (.split 6 12
          (.split 8 12
            (.split 8 10
              (.split 6 11
                (.fit 0x184280e25a869)
                (.fit 0xa408d68124c0))
              (.fit 0x1432918042447))
            (.fit 0xa3209070b0c0))
          (.fit 0xa2191870a8c0))
        (.fit 0xa220d470b0c0))
      (.fit 0xe0291825a869))
    (.indep 0x250731483))),
  ((7, 0x2448a1850c1), (.split 6 9
    (.split 7 12
      (.split 6 10
        (.split 6 11
          (.split 6 12
            (.fit 0x143200e262ca9)
            (.fit 0x8309588124c0))
          (.fit 0xa2191670a8c0))
        (.fit 0xa220d470acc0))
      (.fit 0xe020d4262ca9))
    (.indep 0x250731483))),
  ((7, 0x2248c2850c1), (.split 7 10
    (.split 6 11
      (.split 6 12
        (.split 6 9
          (.split 8 12
            (.split 8 11
              (.split 8 9
                (.split 6 10
                  (.fit 0x164280e253069)
                  (.fit 0xa430d4138102))
                (.fit 0x1232916043047))
              (.fit 0xa3209070acc0))
            (.fit 0x83289070b0c0))
          (.fit 0x8228d270b0c0))
        (.fit 0x62215870acc0))
      (.fit 0x62291670b0c0))
    (.fit 0xe02916253069))),
  ((7, 0x2448c2850c1), (.split 6 10
    (.split 6 12
      (.split 6 9
        (.split 6 11
          (.fit 0x164480e260caa)
          (.fit 0xa2191670a4c0))
        (.fit 0xa220d270acc0))
      (.fit 0x8119588128c0))
    (.fit 0x8128d48130c0))),
  ((7, 0x2848c2850c1), (.split 6 9
    (.split 6 11
      (.split 8 11
        (.split 7 10
          (.split 8 9
            (.split 6 10
              (.split 11 12
                (.fit 0x1852052042846)
                (.fit 0x164480e260caa))
              (.fit 0xa430d4138102))
            (.fit 0xa4189070a4c0))
          (.fit 0xa4184e8128c0))
        (.fit 0xa3209070acc0))
      (.fit 0xa2191670a4c0))
    (.fit 0xa220d270acc0))),
  ((7, 0x2450c2860c1), (.split 6 8
    (.split 6 10
      (.split 7 10
        (.split 6 9
          (.split 9 11
            (.fit 0x1641850032985)
            (.fit 0x164281481b121))
          (.fit 0xa410d270a0c0))
        (.fit 0x1432916043027))
      (.fit 0x1432050032d85))
    (.fit 0x10120d4032d85))),
  ((7, 0x2850c2860c1), (.split 6 8
    (.split 6 9
      (.split 7 10
        (.split 9 11
          (.split 7 11
            (.split 6 10
              (.split 6 12
                (.split 11 12
                  (.fit 0x185200e952041)
                  (.fit 0x1642850033143))
                (.split 11 12
                  (.fit 0x185209403a426)
                  (.fit 0x164280c153068)))
              (.split 6 12
                (.split 11 12
                  (.fit 0x185200e952041)
                  (.fit 0x164500c160ca8))
                (.fit 0xc0204a362c4a)))
            (.fit 0x16428d403a026))
          (.split 7 11
            (.split 11 12
              (.split 8 12
                (.fit 0x185209403a426)
                (.fit 0x185200e952041))
              (.fit 0x164281491b101))
            (.fit 0x164280e852461)))
        (.split 7 11
          (.split 7 12
            (.split 6 10
              (.split 9 11
                (.split 6 12
                  (.fit 0x1642850033143)
                  (.fit 0x164280c153068))
                (.fit 0x164281491b101))
              (.fit 0x142215803a426))
            (.fit 0xe0291491b102))
          (.fit 0xe0291684a862)))
      (.fit 0xa410d270a0c0))
    (.fit 0xa4189070a4c0))),
  ((8, 0xa24614303081), (.split 6 7
    (.split 10 13
      (.split 11 12
        (.split 6 9
          (.split 8 9
            (.split 7 11
              (.split 7 10
                (.split 6 13
                  (.split 6 12
                    (.split 8 10
                      (.fit 0x1a52092042c27)
                      (.fit 0x14428d2043026))
                    (.fit 0xc0184a262c8a))
                  (.fit 0xc0104a36a88b))
                (.fit 0xe1180a46244a))
              (.split 7 13
                (.split 7 12
                  (.split 6 11
                    (.split 6 10
                      (.split 8 10
                        (.fit 0x1a52092042c26)
                        (.fit 0x14428d2043027))
                      (.fit 0xc018482634aa))
                    (.fit 0xc0104836b0ab))
                  (.fit 0xe1180a262c8a))
                (.fit 0xe1100a46a46b)))
            (.fit 0x1222916043427))
          (.split 8 9
            (.split 6 11
              (.split 6 10
                (.split 7 13
                  (.split 7 12
                    (.split 7 9
                      (.split 8 10
                        (.fit 0x1a52092042c26)
                        (.fit 0x14428d2043027))
                      (.fit 0x122280c15b487))
                    (.fit 0xe1180a262c8a))
                  (.fit 0xe1100a36a88b))
                (.fit 0xc0184a46244a))
              (.split 6 13
                (.split 6 12
                  (.split 7 11
                    (.split 7 10
                      (.split 7 9
                        (.split 8 10
                          (.fit 0x1a52092042c27)
                          (.fit 0x14428d2043026))
                        (.fit 0x122200c16aca7))
                      (.fit 0xe118082634aa))
                    (.fit 0xe1100836b0ab))
                  (.fit 0xc0184a262c8a))
                (.fit 0xc0104a46a46b)))
            (.fit 0x1222916043426)))
        (.fit 0x204ac8d50985))
      (.fit 0x204a88c58da5))
    (.indep 0x20e629062))),
  ((8, 0xc2850c185081), (.split 7 10
    (.split 7 11
      (.split 8 13
        (.split 8 12
          (.split 7 8
            (.split 6 10
              (.fit 0xe1100c36948c)
              (.fit 0xa120d4812cc0))
            (.fit 0x10020d414aca7))
          (.fit 0x1002052362caa))
        (.fit 0x100185246a8ab))
      (.fit 0xa019169128e1))
    (.fit 0xa020d4912ce1))),
  ((8, 0xa24614305081), (.split 10 13
    (.split 11 12
      (.split 8 13
        (.split 8 11
          (.split 7 8
            (.split 6 10
              (.fit 0x1a50916031d22)
              (.fit 0x6129148130c0))
            (.fit 0x10020d213a985))
          (.fit 0x1002854923163))
        (.fit 0x100205892a9a3))
      (.fit 0x204ac8d50985))
    (.fit 0x204a88c58da5))),
  ((8, 0xc28614305081), (.split 9 13
    (.split 10 12
      (.split 6 9
        (.split 6 10
          (.split 6 7
            (.fit 0xa3204e042846)
            (.fit 0xc0104e36948c))
          (.fit 0x612980253488))
        (.fit 0xa120d28128c0))
      (.fit 0x205a84d48d85))
    (.fit 0x205a44c511a5))),
  ((8, 0xc2891850c081), (.split 8 13
    (.split 9 12
      (.split 10 11
        (.split 6 10
          (.split 6 12
            (.split 6 7
              (.split 6 8
                (.fit 0xe1100a46206a)
                (.fit 0xc0184a45a049))
              (.fit 0xc0184e259489))
            (.split 6 13
              (.split 6 9
                (.split 6 7
                  (.fit 0xe1100a36a48a)
                  (.fit 0xc0204e259468))
                (.fit 0xc0184825b0a9))
              (.fit 0xc0104836acac)))
          (.split 6 11
            (.split 6 9
              (.split 6 7
                (.split 6 8
                  (.fit 0xe1180a45a049)
                  (.fit 0xc0104a46206a))
                (.fit 0xc0104e36148a))
              (.split 6 12
                (.split 6 13
                  (.split 6 7
                    (.fit 0xe1100836acac)
                    (.fit 0xc0284e249068))
                  (.fit 0xc0104a36a48a))
                (.fit 0xc0104a36248a)))
            (.split 6 12
              (.fit 0xc0184a25a889)
              (.fit 0xc01048362caa))))
        (.fit 0x204288c48965))
      (.fit 0x204248b50d85))
    (.fit 0x204a06b511a5))),
  ((8, 0xa1848a1850c1), (.split 6 9
    (.split 7 13
      (.split 7 12
        (.split 6 10
          (.split 6 11
            (.split 9 13
              (.split 9 12
                (.split 8 11
                  (.split 8 10
                    (.split 11 13
                      (.fit 0x1a52054043046)
                      (.fit 0x164100e36a4aa))
                    (.fit 0x1432916042447))
                  (.fit 0xa3209070acc0))
                (.fit 0x122280e362c8a))
              (.fit 0x122200e36acaa))
            (.fit 0xa2191670a8c0))
          (.fit 0xa220d470acc0))
        (.fit 0xe02892362c8a))
      (.fit 0xe0209236acaa))
    (.indep 0x250731483))),
  ((8, 0xa2848a1850c1), (.split 6 9
    (.split 7 12
      (.split 7 13
        (.split 6 10
          (.split 6 11
            (.split 9 12
              (.split 9 13
                (.fit 0xc4104e36a0ac)
                (.fit 0x122200e36acaa))
              (.fit 0x122200e362caa))
            (.fit 0xa2191670a8c0))
          (.fit 0x82080c56a86c))
        (.fit 0xe0209236acaa))
      (.fit 0xe02092362caa))
    (.indep 0x250731483))),
  ((8, 0xc2848a1850c1), (.split 6 9
    (.split 7 13
      (.split 7 12
        (.split 6 10
          (.split 6 11
            (.split 9 13
              (.split 9 12
                (.split 8 11
                  (.split 10 13
                    (.split 8 10
                      (.split 8 12
                        (.fit 0x164100e3624aa)
                        (.fit 0x102304e36948c))
                      (.fit 0x1432916042447))
                    (.fit 0x143100e46a4ab))
                  (.fit 0xa3209070acc0))
                (.fit 0x122200e362caa))
              (.fit 0x122180e46a8ab))
            (.fit 0xa2191670a8c0))
          (.fit 0xa220d470acc0))
        (.fit 0xe02092362caa))
      (.fit 0xe0189246a8ab))
    (.indep 0x250731483))),
  ((8, 0xa1850a1850c1), (.split 6 9
    (.split 7 11
      (.split 6 11
        (.split 8 10
          (.split 6 10
            (.split 7 12
              (.split 9 12
                (.split 8 12
                  (.split 8 13
                    (.split 9 13
                      (.split 11 13
                        (.fit 0x1a5111803a826)
                        (.fit 0x1a5600c15904a))
                      (.split 11 13
                        (.fit 0x1a5100e462541)
                        (.fit 0x16448103684aa)))
                    (.split 11 13
                      (.fit 0x1a5104e4620c0)
                      (.fit 0x1642810153469)))
                  (.fit 0x1842854043446))
                (.split 9 13
                  (.split 6 12
                    (.split 11 13
                      (.fit 0x1a5111803a826)
                      (.fit 0x1a51054032d84))
                    (.fit 0x184280c153449))
                  (.fit 0x122500e468cac)))
              (.split 7 13
                (.split 8 13
                  (.split 9 13
                    (.fit 0x1a51054032d84)
                    (.fit 0x16448103684aa))
                  (.fit 0x1642810153469))
                (.fit 0xe05092468cac)))
            (.fit 0xa410d470a4c0))
          (.fit 0xa4189070a8c0))
        (.fit 0xa309168124c0))
      (.fit 0xa3204e812cc0))
    (.indep 0x250731483))),
  ((8, 0xa2850a1850c1), (.split 6 9
    (.split 6 10
      (.split 7 11
        (.split 6 11
          (.split 8 10
            (.split 7 12
              (.split 11 13
                (.split 6 12
                  (.fit 0x16448103604aa)
                  (.fit 0xc4104e36a0ac))
                (.fit 0x164081036a4ac))
              (.split 7 13
                (.split 11 12
                  (.split 6 13
                    (.fit 0x16448103684aa)
                    (.fit 0xc4104e36a0ac))
                  (.fit 0x164081036a4ac))
                (.fit 0xe0209256a86c)))
            (.fit 0x143291693a002))
          (.fit 0xa309168124c0))
        (.fit 0xa3204e812cc0))
      (.fit 0x82080c56a86c))
    (.indep 0x250731483))),
  ((8, 0xc3060a1850c1), (.split 6 9
    (.split 6 11
      (.split 8 10
        (.split 6 10
          (.split 7 12
            (.split 8 12
              (.split 9 12
                (.split 6 13
                  (.fit 0x122500e468cab)
                  (.fit 0xc3104e46a0ac))
                (.fit 0x122500e460cab))
              (.split 8 13
                (.split 9 13
                  (.split 6 12
                    (.fit 0x122500e460cab)
                    (.fit 0xc3104e46a0ac))
                  (.fit 0x122500e468cab))
                (.fit 0x102184e4698ac)))
            (.split 7 13
              (.split 9 12
                (.split 7 11
                  (.split 6 13
                    (.fit 0x122500e468cab)
                    (.fit 0xc3104e46a0ac))
                  (.fit 0xe11958242cc4))
                (.fit 0x122280e35b08a))
              (.fit 0xe0189246a8ac)))
          (.fit 0xa410d470a4c0))
        (.fit 0xa4189070a8c0))
      (.fit 0x41180c56ac8c))
    (.indep 0x250731483))),
  ((8, 0x61448c2850c1), (.split 9 12
    (.split 10 11
      (.split 6 10
        (.fit 0xa2191670a4c0)
        (.fit 0xa120d48130c0))
      (.fit 0xa06a84961161))
    (.fit 0xa06a42a59182))),
  ((8, 0xc3048c2850c1), (.split 6 11
    (.split 6 9
      (.split 8 11
        (.split 7 10
          (.split 8 9
            (.split 6 10
              (.split 7 12
                (.split 8 12
                  (.split 9 13
                    (.split 6 12
                      (.split 10 13
                        (.fit 0x1a51890659c20)
                        (.fit 0x1a51856042846))
                      (.fit 0xc3104e46a0ac))
                    (.fit 0x123100e56ac8c))
                  (.split 8 13
                    (.split 9 12
                      (.fit 0x1851856042846)
                      (.fit 0x123100e56ac8c))
                    (.fit 0x102184e4698ac)))
                (.split 7 13
                  (.split 8 12
                    (.split 9 13
                      (.fit 0x1a51856042846)
                      (.fit 0x123100e56ac8c))
                    (.split 8 13
                      (.split 9 12
                        (.fit 0x1851890659c20)
                        (.fit 0x123100e56ac8c))
                      (.fit 0x102184e4698ac)))
                  (.fit 0xe010d256ac8c)))
              (.fit 0xa430d4138102))
            (.fit 0xa4189070a4c0))
          (.fit 0xa4184e8128c0))
        (.fit 0xa3209070acc0))
      (.fit 0xa220d270acc0))
    (.fit 0x62080c56ac8c))),
  ((8, 0xc2860c2850c1), (.split 9 13
    (.split 6 9
      (.split 8 9
        (.split 8 12
          (.split 8 11
            (.split 10 13
              (.split 6 10
                (.split 7 10
                  (.fit 0x1a4104e3620c0)
                  (.fit 0x142291604b027))
                (.fit 0x1422052032d85))
              (.fit 0x1420818b2a5a4))
            (.fit 0x102195a13acc4))
          (.fit 0x102191a13b0c5))
        (.fit 0x1212916053048))
      (.fit 0x1212094032d85))
    (.fit 0x1211018b2a9a4))),
  ((8, 0xc3060c2850c1), (.split 6 11
    (.split 7 10
      (.split 8 9
        (.split 6 10
          (.split 6 9
            (.split 7 12
              (.split 10 13
                (.split 7 11
                  (.split 6 12
                    (.split 9 13
                      (.fit 0x1a5104e35a0c0)
                      (.fit 0x1211018b2a9a4))
                    (.fit 0xc3104e46a0ac))
                  (.fit 0xe1195a242cc4))
                (.fit 0x142005256ac8c))
              (.split 7 13
                (.split 10 12
                  (.split 7 11
                    (.split 6 13
                      (.split 9 12
                        (.fit 0x185104e35a0c0)
                        (.fit 0x121101ab2a984))
                      (.fit 0xc3104e46a0ac))
                    (.fit 0xe11958242cc4))
                  (.fit 0x142005256ac8c))
                (.fit 0xe118904698ac)))
            (.fit 0xa430d22400e1))
          (.fit 0xa430d4138102))
        (.fit 0xa4189070a4c0))
      (.fit 0xa4184e8128c0))
    (.fit 0x41180c56ac8c))),
  ((8, 0xa226122850c1), (.split 10 13
    (.split 11 12
      (.split 7 13
        (.split 7 11
          (.split 6 10
            (.split 6 12
              (.split 6 9
                (.split 8 12
                  (.fit 0x1642852043446)
                  (.fit 0x83289070b0c0))
                (.fit 0xc01052b234a3))
              (.fit 0x62215870a8c0))
            (.fit 0x62291470b0c0))
          (.fit 0xe02894923163))
        (.fit 0xe0209892a9a3))
      (.fit 0x404ac8d50585))
    (.fit 0x404a88c58da5))),
  ((8, 0xa246122850c1), (.split 6 9
    (.split 6 10
      (.split 7 12
        (.split 6 12
          (.split 8 10
            (.split 8 9
              (.split 10 13
                (.fit 0x1a52052042c46)
                (.fit 0x144480e268cac))
              (.fit 0x1232914043047))
            (.fit 0xa3209070a8c0))
          (.fit 0x833158138102))
        (.fit 0x83284e8130c0))
      (.fit 0xa2191470a4c0))
    (.fit 0xa220d270a8c0))),
  ((8, 0xc286122850c1), (.split 9 13
    (.split 10 12
      (.split 6 9
        (.split 6 10
          (.split 8 10
            (.fit 0x1852052042c46)
            (.fit 0xa3209070a8c0))
          (.fit 0x622980153487))
        (.fit 0xa220d270a8c0))
      (.fit 0x405a82d48d85))
    (.fit 0x405a42c511a5))),
  ((8, 0xc289122850c1), (.split 6 9
    (.split 6 10
      (.split 7 11
        (.split 6 11
          (.split 10 12
            (.split 9 13
              (.split 8 10
                (.fit 0x183091a042c46)
                (.fit 0xa3209070a8c0))
              (.fit 0x1620348153069))
            (.fit 0x1620306153489))
          (.fit 0x833156138102))
        (.fit 0x83284e812cc0))
      (.fit 0xa2191470a4c0))
    (.fit 0xa220d270a8c0))),
  ((8, 0xc286142850c1), (.split 7 10
    (.split 6 10
      (.split 8 9
        (.split 6 9
          (.split 9 13
            (.fit 0x1a508d6042846)
            (.fit 0x121101ab2a984))
          (.fit 0xa430d22400e1))
        (.fit 0xa4189070a4c0))
      (.fit 0xa33114138102))
    (.fit 0xa3204e8128c0))),
  ((8, 0xc2448c2860c1), (.split 7 13
    (.split 7 12
      (.split 7 10
        (.split 6 9
          (.split 6 11
            (.split 8 13
              (.split 6 8
                (.split 9 13
                  (.split 9 12
                    (.split 6 10
                      (.fit 0x164280e252468)
                      (.fit 0xc0184a46a84c))
                    (.fit 0x123200e262ca8))
                  (.fit 0x123100e46a0ab))
                (.fit 0x10220d203aca6))
              (.fit 0x102180e46a4ab))
            (.fit 0xa2191670a4c0))
          (.fit 0xa220d270acc0))
        (.fit 0xe02916252468))
      (.fit 0xe020d2262ca8))
    (.fit 0xe0189046a4ab))),
  ((8, 0xc3048c2860c1), (.split 7 12
    (.split 7 13
      (.split 7 10
        (.split 6 11
          (.split 6 9
            (.split 8 12
              (.split 8 13
                (.split 6 8
                  (.split 6 10
                    (.fit 0x164280e252468)
                    (.fit 0xc0104a46a86c))
                  (.fit 0x10220d203aca6))
                (.fit 0x102180e46a4ab))
              (.fit 0x102180e4624ab))
            (.fit 0xa220d270acc0))
          (.fit 0x62080c56ac8c))
        (.fit 0xe02916252468))
      (.fit 0xe0189046a4ab))
    (.fit 0xe018904624ab))),
  ((8, 0xc289122860c1), (.split 7 13
    (.split 7 12
      (.split 7 11
        (.split 6 9
          (.split 6 10
            (.split 8 13
              (.split 8 12
                (.split 6 8
                  (.split 6 11
                    (.fit 0x123200e25a8a8)
                    (.fit 0xc0104836acac))
                  (.fit 0x10220d203a8a6))
                (.fit 0x102200e3628a9))
              (.fit 0x102180e46a4aa))
            (.fit 0xa2191470a4c0))
          (.fit 0xa220d270a8c0))
        (.fit 0xe020d225a8a8))
      (.fit 0xe020903628a9))
    (.fit 0xe0189046a4aa))),
  ((8, 0xa246142860c1), (.split 6 8
    (.split 6 9
      (.split 7 11
        (.split 7 10
          (.split 8 11
            (.split 6 12
              (.split 9 10
                (.split 6 13
                  (.split 10 13
                    (.fit 0x1a5100e45a121)
                    (.fit 0x1441850033585))
                  (.fit 0xc0104a36a88b))
                (.fit 0x123400e4608aa))
              (.split 6 13
                (.split 6 10
                  (.fit 0x144020236b0a9)
                  (.fit 0xc0184a262c8a))
                (.fit 0xc0104836b0ab)))
            (.split 8 13
              (.split 6 11
                (.split 7 13
                  (.split 6 10
                    (.fit 0x1a51052032964)
                    (.fit 0x144180c1634a8))
                  (.fit 0x1a5111603a426))
                (.fit 0x164280c14b448))
              (.fit 0x102480e468cab)))
          (.split 7 12
            (.split 9 10
              (.fit 0x144195803a026)
              (.fit 0x144180e562501))
            (.fit 0xe040d24608aa)))
        (.split 7 13
          (.split 8 11
            (.fit 0x164115a03a426)
            (.fit 0x164100e56a121))
          (.fit 0xe04890468cab)))
      (.fit 0xa410d270a0c0))
    (.fit 0xa4189070a4c0))),
  ((8, 0xa246143060c1), (.split 10 13
    (.split 11 12
      (.split 8 13
        (.split 8 11
          (.split 6 8
            (.split 6 12
              (.split 6 10
                (.split 6 9
                  (.split 7 9
                    (.split 7 10
                      (.fit 0x1a5209203ac26)
                      (.fit 0x14428d2043027))
                    (.fit 0x1232914043027))
                  (.fit 0xc0104a46a46b))
                (.fit 0xc0104a36a88b))
              (.fit 0xc0104836b0ab))
            (.fit 0x10120d2032985))
          (.fit 0x1012814923163))
        (.fit 0x101201892a9a3))
      (.fit 0x204ac8d50985))
    (.fit 0x204a88c58da5))),
  ((8, 0x92251230a181), (.split 10 13
    (.split 11 12
      (.split 8 13
        (.split 9 12
          (.split 8 11
            (.split 9 10
              (.split 6 7
                (.split 6 8
                  (.fit 0x164280c14b467)
                  (.fit 0x103208e032985))
                (.fit 0xe120d2032da5))
              (.fit 0xa03a46b40544))
            (.fit 0xa03a06a48964))
          (.fit 0x803a46d40585))
        (.fit 0x803a06c489a5))
      (.fit 0x603ac8d50585))
    (.fit 0x603a88c589a5))),
  ((8, 0xa2251230a181), (.split 7 13
    (.split 9 12
      (.split 8 11
        (.split 9 10
          (.split 6 7
            (.split 6 8
              (.split 6 10
                (.fit 0xc0204a36ac49)
                (.fit 0xc0105436aca4))
              (.fit 0x103208e032985))
            (.fit 0xe220d0032985))
          (.fit 0xa03a46b40544))
        (.fit 0xa03a06a48964))
      (.fit 0x804244d38585))
    (.fit 0x8041c4c48da5))),
  ((8, 0x91850c2850c3), (.split 8 12
    (.split 8 9
      (.split 6 10
        (.split 7 10
          (.split 9 11
            (.split 6 11
              (.split 7 11
                (.split 12 13
                  (.split 9 13
                    (.split 6 13
                      (.split 7 12
                        (.fit 0x1a520d4042c27)
                        (.fit 0x184289403a426))
                      (.fit 0x1a520d4042c26))
                    (.fit 0x1a52010152c69))
                  (.fit 0x1a50810362c8a))
                (.fit 0x16428d4043427))
              (.fit 0x16428d4043426))
            (.fit 0x1642810153469))
          (.fit 0x1432916043427))
        (.fit 0x1432916043426))
      (.fit 0x1002916153469))
    (.fit 0x1002856a23583))),
  ((8, 0xa246143050c3), (.split 10 13
    (.split 11 12
      (.split 8 13
        (.split 8 11
          (.split 6 9
            (.split 7 9
              (.split 6 10
                (.split 7 10
                  (.fit 0x1a5209203ac26)
                  (.fit 0x14428d2043027))
                (.fit 0x14428d2043026))
              (.fit 0x1232914043027))
            (.fit 0x1232914043026))
          (.fit 0x1002854923163))
        (.fit 0x100205892a9a3))
      (.fit 0x204ac8d50985))
    (.fit 0x204a88c58da5))),
  ((8, 0x89130a246143), (.split 6 11
    (.split 7 13
      (.split 7 10
        (.split 8 12
          (.split 8 9
            (.split 9 13
              (.split 10 12
                (.split 11 12
                  (.split 12 13
                    (.fit 0x1a5200c25a868)
                    (.fit 0x184188e16a4a6))
                  (.fit 0x184284c25a467))
                (.fit 0x1432890063486))
              (.fit 0x123208e16b0a6))
            (.fit 0x102291461b520))
          (.fit 0x10228d4063486))
        (.fit 0xe22918152466))
      (.fit 0xe220d216b0a6))
    (.fit 0xc0291481b562))),
  ((8, 0x91244a246143), (.split 6 13
    (.split 9 12
      (.split 10 11
        (.split 7 12
          (.split 7 10
            (.split 8 11
              (.split 8 9
                (.split 9 13
                  (.fit 0x184180c26a8a8)
                  (.fit 0x123204c26aca7))
                (.fit 0x102291804a866))
              (.fit 0x10228d405b086))
            (.fit 0xe22916152466))
          (.fit 0xe228d2162c86))
        (.fit 0xa23286c48164))
      (.fit 0xa23246b50584))
    (.fit 0xc020d426b0a8))),
  ((8, 0x89444a246143), (.split 6 12
    (.split 7 13
      (.split 7 10
        (.split 8 11
          (.split 8 9
            (.split 9 12
              (.split 9 13
                (.fit 0x1a5180c262888)
                (.fit 0x123208e16aca6))
              (.fit 0x123284c262c87))
            (.fit 0x102291461b520))
          (.fit 0x10228d405b486))
        (.fit 0xe22916152466))
      (.fit 0xe220d216aca6))
    (.fit 0xc028d4263488))),
  ((8, 0xc2244a246143), (.split 6 13
    (.split 7 13
      (.split 7 12
        (.split 7 10
          (.fit 0x143100c46a0ac)
          (.fit 0xe22916152466))
        (.fit 0xe220d2162ca6))
      (.fit 0xe2184c46a4ab))
    (.fit 0xc0189046a8ac))),
  ((8, 0xc2444a246143), (.split 6 13
    (.split 6 12
      (.split 7 13
        (.split 7 10
          (.split 9 13
            (.split 9 12
              (.split 8 9
                (.split 8 11
                  (.split 10 12
                    (.split 10 11
                      (.fit 0x164184c2624a7)
                      (.fit 0x143289005b486))
                    (.fit 0x143400c4688ac))
                  (.fit 0x10228d405b486))
                (.fit 0x1232916141c46))
              (.fit 0x123204c262ca7))
            (.fit 0x123104c469cab))
          (.fit 0xe22916152466))
        (.fit 0xe2184c46a4ab))
      (.fit 0xc120d2262ca7))
    (.fit 0xc1188e46a4ab))),
  ((8, 0xc28891246143), (.split 6 13
    (.split 6 12
      (.split 7 13
        (.split 7 12
          (.split 7 11
            (.split 9 13
              (.split 9 11
                (.split 8 9
                  (.split 8 12
                    (.split 10 12
                      (.fit 0x14428d2141c46)
                      (.fit 0x144104c361ca9))
                    (.fit 0x102580c36948c))
                  (.fit 0x1232914141c46))
                (.fit 0x123208e15a8a6))
              (.fit 0x123104c469caa))
            (.fit 0xe220d215a8a6))
          (.fit 0xe2204c3628a9))
        (.fit 0xe2184c46a4aa))
      (.fit 0xc1208e3628a9))
    (.fit 0xc1188e46a4aa))),
  ((9, 0x30a285142850c3), (.split 9 14
    (.split 8 14
      (.fit 0xa4189060a4e0)
      (.fit 0x612810a23962))
    (.fit 0x402052c2b9a3))),
  ((9, 0x28922614489143), (.split 6 14
    (.split 6 11
      (.split 7 14
        (.split 7 11
          (.split 8 13
            (.split 8 10
              (.split 6 10
                (.split 10 12
                  (.split 11 12
                    (.fit 0x185188e44a0c0)
                    (.fit 0x181201026adc3))
                  (.fit 0x144680e17146c))
                (.split 6 13
                  (.split 10 12
                    (.split 11 12
                      (.fit 0x185188e44a0c0)
                      (.fit 0x181201026adc3))
                    (.fit 0x142280c35b121))
                  (.fit 0xc138d04688aa)))
              (.split 8 9
                (.split 7 9
                  (.fit 0x124600c27146d)
                  (.fit 0x121280e35b542))
                (.fit 0x1001052572964)))
            (.split 8 12
              (.split 11 13
                (.fit 0x1a5184c4520e0)
                (.fit 0x1a22010162dc3))
              (.fit 0x100105845b5c5)))
          (.split 7 9
            (.split 8 9
              (.split 11 13
                (.split 6 10
                  (.fit 0x1c55810151049)
                  (.fit 0xc138d04688aa))
                (.fit 0x163280e14b542))
              (.fit 0x1212810253963))
            (.fit 0xe0185256ad44)))
        (.split 7 12
          (.split 7 11
            (.split 8 12
              (.split 10 14
                (.split 6 13
                  (.fit 0x164701016944c)
                  (.fit 0xc138d04688aa))
                (.fit 0x1c3200e1629a2))
              (.fit 0x181201026adc3))
            (.fit 0xe2404c470cab))
          (.fit 0xe018584539a5)))
      (.split 6 10
        (.split 8 10
          (.split 11 12
            (.split 7 14
              (.split 10 12
                (.split 8 13
                  (.split 8 9
                    (.split 6 13
                      (.split 7 9
                        (.fit 0x1210284572c6d)
                        (.fit 0x121280e35b542))
                      (.fit 0xc0489a359185))
                    (.fit 0x103308e4604a9))
                  (.fit 0x100105845b5c5))
                (.fit 0x144680e17146c))
              (.fit 0x1c3200e1629a2))
            (.fit 0x163280c253121))
          (.fit 0x142281014b963))
        (.fit 0xc01894562d24)))
    (.split 6 13
      (.split 6 11
        (.split 8 13
          (.split 7 11
            (.split 9 14
              (.split 11 12
                (.split 7 14
                  (.fit 0xe230d04604a9)
                  (.fit 0xe018584539a5))
                (.fit 0x164701016944c))
              (.fit 0x1c3200c26a581))
            (.fit 0x163280e14b542))
          (.fit 0x1a22010162dc3))
        (.fit 0xc1408e470cab))
      (.fit 0xc0189a44b985)))),
  ((11, 0x361449130a246143), (.indep 0x41ac31462)),
  ((11, 0x2161449130a246143), (.fit 0xc1188e462605)),
  ((11, 0x761449130a246143), (.indep 0x410731483)),
  ((11, 0x2361449130a246143), (.fit 0xe220d21830a6))
-- end generated trees
]

/-- (length, little-endian base-64 packing) for the 68 lattice obstructions
    followed by the four supplied extensions of the K5 doubles. -/
def rows : List (ℕ × ℕ) := casesX.map Prod.fst

set_option maxHeartbeats 6000000 in
private theorem checked : (casesX.all fun p => replay p.1.1 p.1.2 p.2 0 0) = true := by
  decide +kernel

/-- Any labeling that realizes a supplied partial row forces the target.
    No assumptions on trailing columns or on vertex degrees are needed. -/
theorem terminal (C : SimpleGraph (Fin 19)) (ht : C.CliqueFree 3)
    (h7 : ∀ I : Finset (Fin 19), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 19)))
    (lab : Fin 19 ↪ Fin 19) (n row : ℕ) (hr : (n,row) ∈ rows) (hm : Matches C lab n row) :
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
        ¬ C.Adj (f i) (f j) := by
  obtain ⟨⟨⟨k,r⟩,t⟩, hp, he⟩ := List.mem_map.mp hr
  change (k,r) = (n,row) at he
  cases he
  have empty (R : V → V → Prop) : Records 0 R := by simp [Records]
  exact replay_sound ht h7 hm t (empty _) (empty _) (List.all_eq_true.mp checked _ hp)

end E1182Partial

namespace Routes
open E1182Low
open scoped Classical

set_option maxHeartbeats 2000000 in
theorem walk_all (p : ℕ) (hp : p ≤ 3) : Walk blocked [[]] (domains p) := by
  interval_cases p
  · exact .more _ _ _ check_layer0_0 (.more _ _ _ check_layer0_1 (.more _ _ _ check_layer0_2
      (.more _ _ _ check_layer0_3 (.more _ _ _ check_layer0_4 (.more _ _ _ check_layer0_5
      (.more _ _ _ check_layer0_6 (.more _ _ _ check_layer0_7 (.more _ _ _ check_layer0_8
      (.more _ _ _ check_layer0_9 (.more _ _ _ check_layer0_10 .nil))))))))))
  · exact .more _ _ _ check_init0 (.more _ _ _ check_layer1_1 (.more _ _ _ check_layer1_2
      (.more _ _ _ check_layer1_3 (.more _ _ _ check_layer1_4 (.more _ _ _ check_layer1_5
      (.more _ _ _ check_layer1_6 (.more _ _ _ check_layer1_7 (.more _ _ _ check_layer1_8 .nil))))))))
  · exact .more _ _ _ check_init0 (.more init1 _ _ check_init1 (.more _ _ _ check_layer2_2
      (.more _ _ _ check_layer2_3 (.more _ _ _ check_layer2_4 (.more _ _ _ check_layer2_5
      (.more _ _ _ check_layer2_6 (.more _ _ _ check_layer2_7 .nil)))))))
  · exact .more _ _ _ check_init0 (.more init1 _ _ check_init1 (.more init2 _ _ check_init2
      (.more _ _ _ check_layer3_3 (.more _ _ _ check_layer3_4 (.more _ _ _ check_layer3_5
      (.more _ _ _ check_layer3_6 .nil))))))

def unpack (q : ℕ × ℕ) : Row := (List.range q.1).map fun j => (q.2 >>> (6*j)) % 64

set_option maxHeartbeats 1000000 in
lemma agree : blocked = E1182Partial.rows.map unpack := by decide +kernel

theorem degree_five (C : SimpleGraph V) (tri : C.CliqueFree 3) (deg : ∀ v, C.degree v ≤ 5)
    (no7 : ∀ I : Finset V, I.card = 7 → ¬ C.IsIndepSet (I : Set V)) :
    ∃ f : Fin 10 ↪ V, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
        ¬ C.Adj (f i) (f j) := by
  apply low_bridge C tri deg no7
  intro A hA ind p hp P Q hP hQ one two extra
  obtain ⟨bs,nd,out,allowed⟩ := encode C A hA p P Q hP hQ one two extra
  have start : ∃ r ∈ ([[]] : List Row), Reach C A [] r :=
    ⟨[], List.mem_singleton_self _, (A.orderEmbOfFin hA).toEmbedding,
      A.orderEmbOfFin_mem hA, (List.nil_sublist _).subperm⟩
  obtain ⟨r,hr,a,ha,hsub⟩ := walk_sound (walk_all p hp) C A [] bs allowed start
  rw [List.append_nil] at hsub
  obtain ⟨lab,hin,hcol⟩ := realize C A ind a ha bs.reverse (List.nodup_reverse.mpr nd)
    (fun b hb => out b (List.mem_reverse.mp hb)) r hsub
  rw [agree] at hr
  obtain ⟨⟨n,w⟩,hw,rfl⟩ := List.mem_map.mp hr
  refine E1182Partial.terminal C tri no7 lab n w hw ⟨hin, ?_⟩
  intro i j hi hj hjn
  have lt : j.val - 6 < n := by omega
  have hlen : (unpack (n,w)).length = n := by simp [unpack]
  have col := hcol i j hi hj (by rwa [hlen])
  simpa [unpack, List.getElem?_range lt, E1182Partial.column] using col
end Routes

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R2.H2 := by
  intro C tri _ no7 _ _ _ _ _ deg
  exact Routes.degree_five C tri deg no7
