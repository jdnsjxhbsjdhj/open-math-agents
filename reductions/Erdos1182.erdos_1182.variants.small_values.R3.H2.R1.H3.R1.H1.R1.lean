import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Sub-reduction of Erdos1182.erdos_1182.variants.small_values.R3.H2.R1.H3.R1.H1
(3-goodness of the 9-vertex 27-edge template with mask 2251801971660822 on 17 vertices).

Eliminates alpha(C) >= 8 directly via star embedding at vertex 2 and complement pigeonhole,
proves R(3,3) <= 6, R(3,4) <= 9, R(3,5) <= 14, and extracts bipartite K_{a,b} independent-set
seeds for the four remaining disjoint regimes:
- H1: alpha(C) = 7 with Delta(C) = 7 (bipartite K_{7,5} seed on vertices 0..6 and 7..11)
- H2: alpha(C) = 7 with Delta(C) <= 6 (bipartite K_{7,4} seed on vertices 0..6 and 7..10)
- H3: alpha(C) = 6 (bipartite K_{6,4} seed on vertices 0..5 and 6..9)
- H4: alpha(C) = 5 (bipartite K_{5,4} seed on vertices 0..4 and 5..8). -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H3_R1_H1_R1

open SimpleGraph Finset
open scoped Classical

private def Found (C : SimpleGraph (Fin 17)) : Prop :=
  ∃ f : Fin 9 ↪ Fin 17, ∀ i j : Fin 9, i < j →
    (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j)

private lemma embed_of_indep_nine (C : SimpleGraph (Fin 17))
    (S : Finset (Fin 17)) (hcard : 9 ≤ S.card) (hind : C.IsIndepSet (S : Set (Fin 17))) :
    Found C := by
  obtain ⟨A, hAS, hA9⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin 9 ≃ A := Fintype.equivOfCardEq (by simp [hA9])
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  intro i j _ _ hadj
  exact hind (hAS (e i).2) (hAS (e j).2) hadj.ne hadj

private lemma embed_star_at_two (C : SimpleGraph (Fin 17))
    (S : Finset (Fin 17)) (hS8 : S.card = 8) (hind : C.IsIndepSet (S : Set (Fin 17)))
    (y : Fin 17) (hy : y ∉ S) (hfew : (S.filter (C.Adj y)).card ≤ 4) :
    Found C := by
  let holes : Finset {i : Fin 9 // i ≠ (2 : Fin 9)} :=
    Finset.univ.filter fun i =>
      (2251801971660822 : ℕ).testBit ((min (2 : Fin 9) i.1).val * 9 + (max (2 : Fin 9) i.1).val)
  have hholes : holes.card = 4 := by decide
  let e : {i : Fin 9 // i ≠ (2 : Fin 9)} ≃ S := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    simp [hS8])
  let contacts : Finset {i : Fin 9 // i ≠ (2 : Fin 9)} :=
    Finset.univ.filter fun i => C.Adj y (e i).1
  have hbound : contacts.card ≤ (S.filter (C.Adj y)).card := by
    apply Finset.card_le_card_of_injOn (fun i : {i : Fin 9 // i ≠ (2 : Fin 9)} => (e i).1)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(e i).2, (Finset.mem_filter.mp hi).2⟩
    · exact (Subtype.val_injective.comp e.injective).injOn
  obtain ⟨sel, hsel_sub, hsel_card⟩ :=
    Finset.exists_subset_card_eq (hbound.trans (hfew.trans hholes.symm.le))
  obtain ⟨perm, hperm⟩ := Equiv.Perm.exists_map_finset_eq contacts sel hsel_card.symm
  let put : Fin 9 → Fin 17 := fun i => if h : i = 2 then y else (e (perm.symm ⟨i, h⟩)).1
  have hinj : Function.Injective put := by
    intro i j hij
    by_cases hi : i = 2 <;> by_cases hj : j = 2
    · exact hi.trans hj.symm
    · simp only [put, dif_pos hi, dif_neg hj] at hij
      exact (hy (hij ▸ (e _).2)).elim
    · simp only [put, dif_neg hi, dif_pos hj] at hij
      exact (hy (hij.symm ▸ (e _).2)).elim
    · simp only [put, dif_neg hi, dif_neg hj] at hij
      exact congrArg Subtype.val (perm.symm.injective (e.injective (Subtype.ext hij)))
  refine ⟨⟨put, hinj⟩, ?_⟩
  intro i j hij hbit hadj
  change C.Adj (put i) (put j) at hadj
  have allowed : ∀ k : {k : Fin 9 // k ≠ (2 : Fin 9)}, C.Adj y (e (perm.symm k)).1 →
      (2251801971660822 : ℕ).testBit ((min (2 : Fin 9) k.1).val * 9 + (max (2 : Fin 9) k.1).val) = true := by
    intro k hk
    have hmem_c : perm.symm k ∈ contacts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    have hmem_s : k ∈ sel := hperm ▸ Finset.mem_map.mpr ⟨perm.symm k, hmem_c, perm.apply_symm_apply k⟩
    exact (Finset.mem_filter.mp (hsel_sub hmem_s)).2
  by_cases hi : i = 2
  · subst hi
    have hj : j ≠ 2 := hij.ne'
    simp only [put, dif_pos rfl, dif_neg hj] at hadj
    have htrue := allowed ⟨j, hj⟩ hadj
    simp only [min_eq_left hij.le, max_eq_right hij.le] at htrue
    exact Bool.noConfusion (hbit.symm.trans htrue)
  · by_cases hj : j = 2
    · subst hj
      simp only [put, dif_neg hi, dif_pos rfl] at hadj
      have htrue := allowed ⟨i, hi⟩ hadj.symm
      simp only [min_eq_right hij.le, max_eq_left hij.le] at htrue
      exact Bool.noConfusion (hbit.symm.trans htrue)
    · simp only [put, dif_neg hi, dif_neg hj] at hadj
      exact hind (e _).2 (e _).2 hadj.ne hadj

private lemma embed_of_indep_eight (C : SimpleGraph (Fin 17)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 17)) (hS8 : S.card = 8) (hind : C.IsIndepSet (S : Set (Fin 17))) :
    Found C := by
  by_cases hstar : ∃ y ∉ S, (S.filter (C.Adj y)).card ≤ 4
  · obtain ⟨y, hy, hfew⟩ := hstar
    exact embed_star_at_two C S hS8 hind y hy hfew
  · push Not at hstar
    have hcompl_ind : C.IsIndepSet ((Sᶜ : Finset (Fin 17)) : Set (Fin 17)) := by
      intro x hx y hy hne hadj
      have hdis : Disjoint (S.filter (C.Adj x)) (S.filter (C.Adj y)) := by
        refine Finset.disjoint_left.mpr fun z hzx hzy => ?_
        exact C.isIndepSet_neighborSet_of_triangleFree ht z
          (Finset.mem_filter.mp hzx).2.symm (Finset.mem_filter.mp hzy).2.symm hne hadj
      have hsub : S.filter (C.Adj x) ∪ S.filter (C.Adj y) ⊆ S :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hsum := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdis, hS8] at hsum
      have hx5 := hstar x (Finset.mem_compl.mp hx)
      have hy5 := hstar y (Finset.mem_compl.mp hy)
      omega
    apply embed_of_indep_nine C Sᶜ _ hcompl_ind
    rw [Finset.card_compl, Fintype.card_fin, hS8]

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
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hne
    have hdeg : (U.filter (C.Adj u)).card ≤ k - 1 := by
      have := hhigh u hu
      omega
    let W := (U.erase u).filter (fun x => ¬ C.Adj u x)
    have hWcard : m ≤ W.card := by
      have hpart : (U.erase u).filter (fun x => C.Adj u x) ∪ W = U.erase u := by
        ext x
        simp only [W, Finset.mem_union, Finset.mem_filter]
        tauto
      have hdis : Disjoint ((U.erase u).filter (fun x => C.Adj u x)) W :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hsum := congrArg Finset.card hpart
      rw [Finset.card_union_of_disjoint hdis, Finset.card_erase_of_mem hu] at hsum
      have hle : ((U.erase u).filter (fun x => C.Adj u x)).card ≤ (U.filter (C.Adj u)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset u U))
      omega
    obtain ⟨I, hIW, hIcard, hIind⟩ := prev W hWcard
    have huI : u ∉ I := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hIW h)).1).1 rfl
    refine ⟨insert u I, ?_, ?_, ?_⟩
    · exact Finset.insert_subset hu (hIW.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset u U)))
    · rw [Finset.card_insert_of_notMem huI, hIcard]
      omega
    · intro x hx y hy hne hadj
      rcases Finset.mem_insert.mp hx with rfl | hxI <;>
        rcases Finset.mem_insert.mp hy with rfl | hyI
      · exact hne rfl
      · exact (Finset.mem_filter.mp (hIW hyI)).2 hadj
      · exact (Finset.mem_filter.mp (hIW hxI)).2 hadj.symm
      · exact hIind hxI hyI hne hadj

private lemma exists_indep_two {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) (U : Finset V) (hU : 3 ≤ U.card) :
    ∃ I ⊆ U, I.card = 2 ∧ C.IsIndepSet (I : Set V) := by
  by_contra! hno
  obtain ⟨S, hSU, hS3⟩ := Finset.exists_subset_card_eq hU
  refine ht S ⟨?_, hS3⟩
  intro x hx y hy hne
  by_contra hnot
  have hpair : ({x, y} : Finset V) ⊆ U :=
    Finset.insert_subset (hSU hx) (Finset.singleton_subset_iff.mpr (hSU hy))
  have hcard : ({x, y} : Finset V).card = 2 := Finset.card_pair hne
  apply hno {x, y} hpair hcard
  intro a ha b hb hab hadj
  rcases Finset.mem_insert.mp ha with rfl | ha' <;>
    rcases Finset.mem_insert.mp hb with rfl | hb'
  · exact hab rfl
  · rw [Finset.mem_singleton.mp hb'] at hadj; exact hnot hadj
  · rw [Finset.mem_singleton.mp ha'] at hadj; exact hnot hadj.symm
  · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab; exact hab rfl

private lemma exists_indep_three {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) (U : Finset V) (hU : 6 ≤ U.card) :
    ∃ I ⊆ U, I.card = 3 ∧ C.IsIndepSet (I : Set V) :=
  ramsey_step C ht (by decide) (by omega) (exists_indep_two C ht)

private lemma exists_indep_four {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) (U : Finset V) (hU : 9 ≤ U.card) :
    ∃ I ⊆ U, I.card = 4 ∧ C.IsIndepSet (I : Set V) := by
  by_cases h10 : 10 ≤ U.card
  · exact ramsey_step C ht (by decide) (by omega) (exists_indep_three C ht)
  have hU9 : U.card = 9 := by omega
  by_cases hhigh : ∃ u ∈ U, 4 ≤ (U.filter (C.Adj u)).card
  · obtain ⟨u, _, hdeg⟩ := hhigh
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hdeg
    refine ⟨I, hIsub.trans (Finset.filter_subset _ _), hIcard, ?_⟩
    intro x hx y hy hne hadj
    exact C.isIndepSet_neighborSet_of_triangleFree ht u
      (Finset.mem_filter.mp (hIsub hx)).2 (Finset.mem_filter.mp (hIsub hy)).2 hne hadj
  by_cases hlow : ∃ u ∈ U, (U.filter (C.Adj u)).card ≤ 2
  · obtain ⟨u, hu, hdeg⟩ := hlow
    let W := (U.erase u).filter (fun x => ¬ C.Adj u x)
    have hWcard : 6 ≤ W.card := by
      have hpart : (U.erase u).filter (fun x => C.Adj u x) ∪ W = U.erase u := by
        ext x
        simp only [W, Finset.mem_union, Finset.mem_filter]
        tauto
      have hdis : Disjoint ((U.erase u).filter (fun x => C.Adj u x)) W :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hsum := congrArg Finset.card hpart
      rw [Finset.card_union_of_disjoint hdis, Finset.card_erase_of_mem hu] at hsum
      have hle : ((U.erase u).filter (fun x => C.Adj u x)).card ≤ (U.filter (C.Adj u)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset u U))
      omega
    obtain ⟨I, hIW, hIcard, hIind⟩ := exists_indep_three C ht W hWcard
    have huI : u ∉ I := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hIW h)).1).1 rfl
    refine ⟨insert u I, ?_, ?_, ?_⟩
    · exact Finset.insert_subset hu (hIW.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset u U)))
    · rw [Finset.card_insert_of_notMem huI, hIcard]
    · intro x hx y hy hne hadj
      rcases Finset.mem_insert.mp hx with rfl | hxI <;>
        rcases Finset.mem_insert.mp hy with rfl | hyI
      · exact hne rfl
      · exact (Finset.mem_filter.mp (hIW hyI)).2 hadj
      · exact (Finset.mem_filter.mp (hIW hxI)).2 hadj.symm
      · exact hIind hxI hyI hne hadj
  exfalso
  push Not at hhigh hlow
  have hall3 : ∀ u ∈ U, (U.filter (C.Adj u)).card = 3 := by
    intro u hu
    have h1 := hhigh u hu
    have h2 := hlow u hu
    omega
  let D := C.induce (U : Set V)
  have hdeg (v : U) : D.degree v = (U.filter (C.Adj v.val)).card := by
    let eqv : D.neighborSet v ≃ {x // x ∈ U.filter (C.Adj v.val)} :=
      { toFun := fun w => ⟨w.1.1, Finset.mem_filter.mpr ⟨w.1.2, w.2⟩⟩
        invFun := fun w => ⟨⟨w.1, (Finset.mem_filter.mp w.2).1⟩, (Finset.mem_filter.mp w.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (D.card_neighborSet_eq_degree v).symm.trans ((Fintype.card_congr eqv).trans (Fintype.card_coe _))
  have hsum : ∑ v : U, (U.filter (C.Adj v.val)).card = 2 * D.edgeFinset.card := by
    calc
      ∑ v : U, (U.filter (C.Adj v.val)).card = ∑ v : U, D.degree v :=
        Finset.sum_congr rfl (fun v _ => (hdeg v).symm)
      _ = 2 * D.edgeFinset.card := D.sum_degrees_eq_twice_card_edges
  have hsum27 : ∑ v : U, (U.filter (C.Adj v.val)).card = 27 := by
    rw [Finset.sum_congr rfl (fun v _ => hall3 v.val v.2)]
    simp [hU9]
  omega

private lemma exists_indep_five {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) (U : Finset V) (hU : 14 ≤ U.card) :
    ∃ I ⊆ U, I.card = 5 ∧ C.IsIndepSet (I : Set V) :=
  ramsey_step C ht (by decide) (by omega) (exists_indep_four C ht)

private lemma perm_from_disjoint_sets {a b : ℕ} (hab : a + b ≤ 17)
    (A B : Finset (Fin 17)) (hA : A.card = a) (hB : B.card = b) (hdis : Disjoint A B) :
    ∃ σ : Fin 17 ≃ Fin 17,
      (∀ i : Fin 17, i.val < a → σ i ∈ A) ∧
      (∀ i : Fin 17, a ≤ i.val → i.val < a + b → σ i ∈ B) := by
  let R : Finset (Fin 17) := (A ∪ B)ᶜ
  have hRcard : R.card = 17 - (a + b) := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hdis, hA, hB, Fintype.card_fin]
  let eA : Fin a ≃ A := Fintype.equivOfCardEq (by simp [hA])
  let eB : Fin b ≃ B := Fintype.equivOfCardEq (by simp [hB])
  let eR : Fin (17 - (a + b)) ≃ R := Fintype.equivOfCardEq (by simp [hRcard])
  let fn : Fin 17 → Fin 17 := fun i =>
    if h1 : i.val < a then (eA ⟨i.val, h1⟩).1
    else if h2 : i.val < a + b then (eB ⟨i.val - a, by omega⟩).1
    else (eR ⟨i.val - (a + b), by omega⟩).1
  have hinj : Function.Injective fn := by
    intro i j hij
    by_cases hi1 : i.val < a <;> by_cases hj1 : j.val < a
    · simp only [fn, dif_pos hi1, dif_pos hj1] at hij
      have h := congrArg Fin.val (eA.injective (Subtype.ext hij))
      exact Fin.ext (by simpa using h)
    · by_cases hj2 : j.val < a + b
      · simp only [fn, dif_pos hi1, dif_neg hj1, dif_pos hj2] at hij
        exact (Finset.disjoint_left.mp hdis (eA _).2 (hij ▸ (eB _).2)).elim
      · simp only [fn, dif_pos hi1, dif_neg hj1, dif_neg hj2] at hij
        exact (Finset.mem_compl.mp (eR _).2 (hij ▸ Finset.mem_union_left B (eA _).2)).elim
    · by_cases hi2 : i.val < a + b
      · simp only [fn, dif_neg hi1, dif_pos hi2, dif_pos hj1] at hij
        exact (Finset.disjoint_left.mp hdis (eA _).2 (hij.symm ▸ (eB _).2)).elim
      · simp only [fn, dif_neg hi1, dif_neg hi2, dif_pos hj1] at hij
        exact (Finset.mem_compl.mp (eR _).2 (hij.symm ▸ Finset.mem_union_left B (eA _).2)).elim
    · by_cases hi2 : i.val < a + b <;> by_cases hj2 : j.val < a + b
      · simp only [fn, dif_neg hi1, dif_pos hi2, dif_neg hj1, dif_pos hj2] at hij
        have h := congrArg Fin.val (eB.injective (Subtype.ext hij))
        exact Fin.ext (by dsimp at h; omega)
      · simp only [fn, dif_neg hi1, dif_pos hi2, dif_neg hj1, dif_neg hj2] at hij
        exact (Finset.mem_compl.mp (eR _).2 (hij ▸ Finset.mem_union_right A (eB _).2)).elim
      · simp only [fn, dif_neg hi1, dif_neg hi2, dif_neg hj1, dif_pos hj2] at hij
        exact (Finset.mem_compl.mp (eR _).2 (hij.symm ▸ Finset.mem_union_right A (eB _).2)).elim
      · simp only [fn, dif_neg hi1, dif_neg hi2, dif_neg hj1, dif_neg hj2] at hij
        have h := congrArg Fin.val (eR.injective (Subtype.ext hij))
        exact Fin.ext (by dsimp at h; omega)
  refine ⟨Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hinj), ?_, ?_⟩
  · intro i hi
    show fn i ∈ A
    simp only [fn, dif_pos hi]
    exact (eA _).2
  · intro i hi1 hi2
    show fn i ∈ B
    have hnot : ¬ i.val < a := by omega
    simp only [fn, dif_neg hnot, dif_pos hi2]
    exact (eB _).2

private lemma comap_cliqueFree {C : SimpleGraph (Fin 17)} (ht : C.CliqueFree 3)
    (σ : Fin 17 ≃ Fin 17) : (C.comap σ).CliqueFree 3 := by
  intro S ⟨hScl, hSc⟩
  refine ht (S.map σ.toEmbedding) ⟨?_, by simp [hSc]⟩
  intro x hx y hy hne
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
  exact hScl hu hv (fun h => hne (congrArg σ h))

private lemma comap_no_indep {C : SimpleGraph (Fin 17)} {k : ℕ}
    (hno : ∀ S : Finset (Fin 17), S.card = k → ¬ C.IsIndepSet (S : Set (Fin 17)))
    (σ : Fin 17 ≃ Fin 17) :
    ∀ S : Finset (Fin 17), S.card = k → ¬ (C.comap σ).IsIndepSet (S : Set (Fin 17)) := by
  intro S hSc hSind
  apply hno (S.map σ.toEmbedding) (by simp [hSc])
  intro x hx y hy hne hadj
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
  exact hSind hu hv (fun h => hne (congrArg σ h)) hadj

private lemma comap_degree {C : SimpleGraph (Fin 17)} (σ : Fin 17 ≃ Fin 17) (v : Fin 17) :
    (C.comap σ).degree v = C.degree (σ v) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
  · intro x hx
    exact (SimpleGraph.mem_neighborFinset C (σ v) (σ x)).mpr
      ((SimpleGraph.mem_neighborFinset (C.comap σ) v x).mp hx)
  · intro x _ y _ h
    exact σ.injective h
  · intro y hy
    refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
    exact (SimpleGraph.mem_neighborFinset (C.comap σ) v (σ.symm y)).mpr
      (by simpa [SimpleGraph.comap_adj] using (SimpleGraph.mem_neighborFinset C (σ v) y).mp hy)

private lemma relabel_found {C : SimpleGraph (Fin 17)} (σ : Fin 17 ≃ Fin 17)
    (h : Found (C.comap σ)) : Found C := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.trans σ.toEmbedding, fun i j hij hbit hadj => hf i j hij hbit hadj⟩

/-- Regime 1: alpha(C) = 7 and Delta(C) = 7, seeded by K_{7,5} on {0..6} and {7..11}. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →
    (∀ S : Finset (Fin 17), S.card = 8 → ¬ C.IsIndepSet (S : Set (Fin 17))) →
    (∀ i j : Fin 17, i.val < 7 → j.val < 7 → ¬ C.Adj i j) →
    (∀ i j : Fin 17, 7 ≤ i.val → i.val < 12 → 7 ≤ j.val → j.val < 12 → ¬ C.Adj i j) →
    Found C

/-- Regime 2: alpha(C) = 7 and Delta(C) <= 6, seeded by K_{7,4} on {0..6} and {7..10}. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →
    (∀ v : Fin 17, C.degree v ≤ 6) →
    (∀ S : Finset (Fin 17), S.card = 8 → ¬ C.IsIndepSet (S : Set (Fin 17))) →
    (∀ i j : Fin 17, i.val < 7 → j.val < 7 → ¬ C.Adj i j) →
    (∀ i j : Fin 17, 7 ≤ i.val → i.val < 11 → 7 ≤ j.val → j.val < 11 → ¬ C.Adj i j) →
    Found C

/-- Regime 3: alpha(C) = 6, seeded by K_{6,4} on {0..5} and {6..9}. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →
    (∀ S : Finset (Fin 17), S.card = 7 → ¬ C.IsIndepSet (S : Set (Fin 17))) →
    (∀ i j : Fin 17, i.val < 6 → j.val < 6 → ¬ C.Adj i j) →
    (∀ i j : Fin 17, 6 ≤ i.val → i.val < 10 → 6 ≤ j.val → j.val < 10 → ¬ C.Adj i j) →
    Found C

/-- Regime 4: alpha(C) = 5, seeded by K_{5,4} on {0..4} and {5..8}. -/
def H4 : Prop :=
  ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →
    (∀ S : Finset (Fin 17), S.card = 6 → ¬ C.IsIndepSet (S : Set (Fin 17))) →
    (∀ i j : Fin 17, i.val < 5 → j.val < 5 → ¬ C.Adj i j) →
    (∀ i j : Fin 17, 5 ≤ i.val → i.val < 9 → 5 ≤ j.val → j.val < 9 → ¬ C.Adj i j) →
    Found C

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 C ht
  by_cases hind8 : ∃ S : Finset (Fin 17), S.card = 8 ∧ C.IsIndepSet (S : Set (Fin 17))
  · obtain ⟨S, hS8, hSind⟩ := hind8
    exact embed_of_indep_eight C ht S hS8 hSind
  push Not at hind8
  have hdeg7 : ∀ v : Fin 17, C.degree v ≤ 7 := by
    intro v
    by_contra! hgt
    have hcard : 8 ≤ (C.neighborFinset v).card := by
      rw [C.card_neighborFinset_eq_degree v]
      omega
    obtain ⟨S, hSsub, hS8⟩ := Finset.exists_subset_card_eq hcard
    apply hind8 S hS8
    intro x hx y hy hne hadj
    exact C.isIndepSet_neighborSet_of_triangleFree ht v
      ((SimpleGraph.mem_neighborFinset C v x).mp (hSsub hx))
      ((SimpleGraph.mem_neighborFinset C v y).mp (hSsub hy)) hne hadj
  by_cases hind7 : ∃ S : Finset (Fin 17), S.card = 7 ∧ C.IsIndepSet (S : Set (Fin 17))
  · by_cases hhas7 : ∃ v : Fin 17, C.degree v = 7
    · obtain ⟨v, hv⟩ := hhas7
      let A : Finset (Fin 17) := C.neighborFinset v
      have hAcard : A.card = 7 := (C.card_neighborFinset_eq_degree v).trans hv
      have hvA : v ∉ A := by
        intro hmem
        exact C.loopless.irrefl v ((SimpleGraph.mem_neighborFinset C v v).mp hmem)
      have hAind : C.IsIndepSet (A : Set (Fin 17)) := by
        simpa [A] using C.isIndepSet_neighborSet_of_triangleFree ht v
      let U : Finset (Fin 17) := (insert v A)ᶜ
      have hUcard : 9 ≤ U.card := by
        rw [Finset.card_compl, Finset.card_insert_of_notMem hvA, hAcard, Fintype.card_fin]
      obtain ⟨B0, hB0U, hB0card, hB0ind⟩ := exists_indep_four C ht U hUcard
      have hvB0 : v ∉ B0 := fun hvB =>
        (Finset.mem_compl.mp (hB0U hvB)) (Finset.mem_insert_self v A)
      let B : Finset (Fin 17) := insert v B0
      have hBcard : B.card = 5 := by
        rw [Finset.card_insert_of_notMem hvB0, hB0card]
      have hBind : C.IsIndepSet (B : Set (Fin 17)) := by
        intro x hx y hy hne hadj
        rcases Finset.mem_insert.mp hx with hxv | hxB <;>
          rcases Finset.mem_insert.mp hy with hyv | hyB
        · exact hne (hxv.trans hyv.symm)
        · rw [hxv] at hadj
          exact (Finset.mem_compl.mp (hB0U hyB))
            (Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset C v y).mpr hadj))
        · rw [hyv] at hadj
          exact (Finset.mem_compl.mp (hB0U hxB))
            (Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset C v x).mpr hadj.symm))
        · exact hB0ind hxB hyB hne hadj
      have hdis : Disjoint A B := by
        refine Finset.disjoint_left.mpr fun x hxA hxB => ?_
        rcases Finset.mem_insert.mp hxB with rfl | hxB0
        · exact hvA hxA
        · exact (Finset.mem_compl.mp (hB0U hxB0)) (Finset.mem_insert_of_mem hxA)
      obtain ⟨σ, hσA, hσB⟩ := perm_from_disjoint_sets (by decide : 7 + 5 ≤ 17) A B hAcard hBcard hdis
      apply relabel_found σ
      apply h1 (C.comap σ) (comap_cliqueFree ht σ) (comap_no_indep hind8 σ)
      · intro i j hi hj hadj
        exact hAind (hσA i hi) (hσA j hj) (σ.injective.ne hadj.ne) hadj
      · intro i j hi1 hi2 hj1 hj2 hadj
        exact hBind (hσB i hi1 hi2) (hσB j hj1 hj2) (σ.injective.ne hadj.ne) hadj
    · have hdeg6 : ∀ v : Fin 17, C.degree v ≤ 6 := by
        intro v
        have h7 := hdeg7 v
        have hne : C.degree v ≠ 7 := fun h => hhas7 ⟨v, h⟩
        omega
      obtain ⟨A, hAcard, hAind⟩ := hind7
      have hAc_card : 9 ≤ (Aᶜ : Finset (Fin 17)).card := by
        rw [Finset.card_compl, Fintype.card_fin, hAcard]
        decide
      obtain ⟨B, hBAc, hBcard, hBind⟩ := exists_indep_four C ht Aᶜ hAc_card
      have hdis : Disjoint A B :=
        Finset.disjoint_left.mpr fun x hxA hxB => (Finset.mem_compl.mp (hBAc hxB)) hxA
      obtain ⟨σ, hσA, hσB⟩ := perm_from_disjoint_sets (by decide : 7 + 4 ≤ 17) A B hAcard hBcard hdis
      apply relabel_found σ
      apply h2 (C.comap σ) (comap_cliqueFree ht σ)
        (fun v => (comap_degree σ v).le.trans (hdeg6 (σ v)))
        (comap_no_indep hind8 σ)
      · intro i j hi hj hadj
        exact hAind (hσA i hi) (hσA j hj) (σ.injective.ne hadj.ne) hadj
      · intro i j hi1 hi2 hj1 hj2 hadj
        exact hBind (hσB i hi1 hi2) (hσB j hj1 hj2) (σ.injective.ne hadj.ne) hadj
  · push Not at hind7
    by_cases hind6 : ∃ S : Finset (Fin 17), S.card = 6 ∧ C.IsIndepSet (S : Set (Fin 17))
    · obtain ⟨A, hAcard, hAind⟩ := hind6
      have hAc_card : 9 ≤ (Aᶜ : Finset (Fin 17)).card := by
        rw [Finset.card_compl, Fintype.card_fin, hAcard]
        decide
      obtain ⟨B, hBAc, hBcard, hBind⟩ := exists_indep_four C ht Aᶜ hAc_card
      have hdis : Disjoint A B :=
        Finset.disjoint_left.mpr fun x hxA hxB => (Finset.mem_compl.mp (hBAc hxB)) hxA
      obtain ⟨σ, hσA, hσB⟩ := perm_from_disjoint_sets (by decide : 6 + 4 ≤ 17) A B hAcard hBcard hdis
      apply relabel_found σ
      apply h3 (C.comap σ) (comap_cliqueFree ht σ) (comap_no_indep hind7 σ)
      · intro i j hi hj hadj
        exact hAind (hσA i hi) (hσA j hj) (σ.injective.ne hadj.ne) hadj
      · intro i j hi1 hi2 hj1 hj2 hadj
        exact hBind (hσB i hi1 hi2) (hσB j hj1 hj2) (σ.injective.ne hadj.ne) hadj
    · push Not at hind6
      obtain ⟨A, _, hAcard, hAind⟩ :=
        exists_indep_five C ht Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]; decide)
      have hAc_card : 9 ≤ (Aᶜ : Finset (Fin 17)).card := by
        rw [Finset.card_compl, Fintype.card_fin, hAcard]
        decide
      obtain ⟨B, hBAc, hBcard, hBind⟩ := exists_indep_four C ht Aᶜ hAc_card
      have hdis : Disjoint A B :=
        Finset.disjoint_left.mpr fun x hxA hxB => (Finset.mem_compl.mp (hBAc hxB)) hxA
      obtain ⟨σ, hσA, hσB⟩ := perm_from_disjoint_sets (by decide : 5 + 4 ≤ 17) A B hAcard hBcard hdis
      apply relabel_found σ
      apply h4 (C.comap σ) (comap_cliqueFree ht σ) (comap_no_indep hind6 σ)
      · intro i j hi hj hadj
        exact hAind (hσA i hi) (hσA j hj) (σ.injective.ne hadj.ne) hadj
      · intro i j hi1 hi2 hj1 hj2 hadj
        exact hBind (hσB i hi1 hi2) (hσB j hj1 hj2) (σ.injective.ne hadj.ne) hadj

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H3_R1_H1_R1
