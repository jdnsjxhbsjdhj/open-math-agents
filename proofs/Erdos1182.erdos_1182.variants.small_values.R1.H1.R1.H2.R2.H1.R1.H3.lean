-- Credit: @GusEllerm
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1

/-
# Proof of `Erdos1182.erdos_1182.variants.small_values.R1.H1.R1.H2.R2.H1.R1.H3`

Every triangle-free graph `C` on `Fin 15` admits an embedding of `Fin 8` avoiding the required
non-edges for both template masks `M1 = 36169948434793600` and `M2 = 70781333153792`.
-/

namespace Erdos1182H3Proof

open SimpleGraph Finset
open scoped Classical

private abbrev M1 : ℕ := 36169948434793600
private abbrev M2 : ℕ := 70781333153792

private def Fits (m : ℕ) (C : SimpleGraph (Fin 15)) : Prop :=
  ∃ e : Fin 8 ↪ Fin 15,
    ∀ i j : Fin 8, i ≠ j →
      m.testBit ((min i j).val * 8 + (max i j).val) = false → ¬ C.Adj (e i) (e j)

private lemma fits_of_fun {m : ℕ} {C : SimpleGraph (Fin 15)} (f : Fin 8 → Fin 15)
    (hinj : Function.Injective f)
    (hbad : ∀ i j : Fin 8, i < j → m.testBit (i.val * 8 + j.val) = false → ¬ C.Adj (f i) (f j)) :
    Fits m C := by
  refine ⟨⟨f, hinj⟩, fun i j hij hbit => ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hmin : min i j = i := min_eq_left hlt.le
    have hmax : max i j = j := max_eq_right hlt.le
    rw [hmin, hmax] at hbit
    exact hbad i j hlt hbit
  · have hmin : min i j = j := min_eq_right hgt.le
    have hmax : max i j = i := max_eq_left hgt.le
    rw [hmin, hmax] at hbit
    exact fun h => hbad j i hgt hbit h.symm

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  simpa using Finset.card_filter_add_card_filter_not (s := s) p

private lemma card_sdiff_sub {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) :
    (t \ s).card = t.card - s.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]

private lemma sum_filter_adj_comm (C : SimpleGraph (Fin 15)) (A B : Finset (Fin 15)) :
    ∑ x ∈ A, (B.filter (C.Adj x)).card = ∑ y ∈ B, (A.filter (C.Adj y)).card := by
  calc ∑ x ∈ A, (B.filter (C.Adj x)).card
      = ∑ x ∈ A, ∑ y ∈ B, if C.Adj x y then 1 else 0 :=
          Finset.sum_congr rfl fun x _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ y ∈ B, ∑ x ∈ A, if C.Adj y x then 1 else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => if_congr (C.adj_comm x y) rfl rfl
    _ = ∑ y ∈ B, (A.filter (C.Adj y)).card :=
          Finset.sum_congr rfl fun y _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]

private lemma sum_deg_even {V : Type*} [Fintype V] (C : SimpleGraph V) (S : Finset V) :
    Even (∑ v ∈ S, (S.filter (C.Adj v)).card) := by
  let G := C.induce (S : Set V)
  have hdeg : ∑ v : S, G.degree v = ∑ v ∈ S, (S.filter (C.Adj v)).card := by
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
    congr 1; ext u
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype,
      Finset.mem_filter, G, SimpleGraph.induce_adj]
    exact ⟨fun ⟨⟨x, hx⟩, hxu, hxeq⟩ => ⟨hxeq ▸ hx, hxeq ▸ hxu⟩, fun ⟨hu, hvu⟩ => ⟨⟨u, hu⟩, hvu, rfl⟩⟩
  rw [← hdeg]
  have hhand : ∑ v : S, G.degree v = 2 * G.edgeFinset.card := by
    convert G.sum_degrees_eq_twice_card_edges
  rw [hhand]
  exact even_two_mul _

private def allowM1 : Fin 8 → Fin 8 → Bool
  | 0, 7 | 7, 0 | 1, 2 | 2, 1 | 3, 5 | 5, 3 | 3, 6 | 6, 3
  | 4, 5 | 5, 4 | 4, 6 | 6, 4 | 5, 7 | 7, 5 | 6, 7 | 7, 6 => true
  | _, _ => false

private def allowM2 : Fin 8 → Fin 8 → Bool
  | 1, 3 | 3, 1 | 1, 5 | 5, 1 | 2, 3 | 3, 2 | 2, 4 | 4, 2 | 2, 5 | 5, 2
  | 3, 4 | 4, 3 | 4, 5 | 5, 4 | 4, 6 | 6, 4 | 5, 6 | 6, 5 => true
  | _, _ => false

private lemma testBit_M1 : ∀ i j : Fin 8, i < j → M1.testBit (i.val * 8 + j.val) = allowM1 i j := by
  decide

private lemma testBit_M2 : ∀ i j : Fin 8, i < j → M2.testBit (i.val * 8 + j.val) = allowM2 i j := by
  decide

private lemma fits_M1_of_fun {C : SimpleGraph (Fin 15)} (f : Fin 8 → Fin 15)
    (hinj : Function.Injective f)
    (hbad : ∀ i j : Fin 8, i < j → allowM1 i j = false → ¬ C.Adj (f i) (f j)) :
    Fits M1 C :=
  fits_of_fun f hinj fun i j hlt hbit => hbad i j hlt (by rw [← testBit_M1 i j hlt, hbit])


private def vec8 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 v7 : α) : Fin 8 → α
  | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5 | 6 => v6 | 7 => v7

private def vec6 {α : Type*} (v0 v1 v2 v3 v4 v5 : α) : Fin 6 → α
  | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5

private lemma vec8_injective {α : Type*} {v0 v1 v2 v3 v4 v5 v6 v7 : α}
    (h : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup) :
    Function.Injective (vec8 v0 v1 v2 v3 v4 v5 v6 v7) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at h
  rcases h with ⟨⟨h01, h02, h03, h04, h05, h06, h07⟩,
    ⟨h12, h13, h14, h15, h16, h17⟩, ⟨h23, h24, h25, h26, h27⟩,
    ⟨h34, h35, h36, h37⟩, ⟨h45, h46, h47⟩, ⟨h56, h57⟩, h67⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only [vec8] at hij
  all_goals first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)

private lemma vec6_injective {α : Type*} {v0 v1 v2 v3 v4 v5 : α}
    (h : [v0, v1, v2, v3, v4, v5].Nodup) :
    Function.Injective (vec6 v0 v1 v2 v3 v4 v5) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at h
  rcases h with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩,
    ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only [vec6] at hij
  all_goals first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)

private lemma fits_M2_of_fun {C : SimpleGraph (Fin 15)} (f : Fin 8 → Fin 15)
    (hinj : Function.Injective f)
    (hbad : ∀ i j : Fin 8, i < j → allowM2 i j = false → ¬ C.Adj (f i) (f j)) :
    Fits M2 C :=
  fits_of_fun f hinj fun i j hlt hbit => hbad i j hlt (by rw [← testBit_M2 i j hlt, hbit])

private lemma no_tri {V : Type*} (C : SimpleGraph V) (hTri : C.CliqueFree 3)
    {u v w : V} (huv : C.Adj u v) (hvw : C.Adj v w) (hwu : C.Adj w u) : False :=
  C.isIndepSet_neighborSet_of_triangleFree hTri u huv hwu.symm hvw.ne hvw

private lemma indep_of_nbrs {V : Type*} [Fintype V] (C : SimpleGraph V) (hTri : C.CliqueFree 3)
    (v : V) (S : Finset V) (hS : ∀ x ∈ S, C.Adj v x) : C.IsIndepSet (S : Set V) := by
  intro x hx y hy _ hxy
  exact no_tri C hTri (hS x hx) hxy (hS y hy).symm

private lemma fits_of_indep8 {m : ℕ} {C : SimpleGraph (Fin 15)}
    (I : Finset (Fin 15)) (hI : 8 ≤ I.card) (hInd : C.IsIndepSet (I : Set (Fin 15))) :
    Fits m C := by
  obtain ⟨S, hSI, hS8⟩ := Finset.exists_subset_card_eq hI
  let e : Fin 8 ↪ Fin 15 :=
    (S.equivFinOfCardEq hS8).symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨e, fun i j hij _ => ?_⟩
  exact hInd (hSI ((S.equivFinOfCardEq hS8).symm i).2)
    (hSI ((S.equivFinOfCardEq hS8).symm j).2) (e.injective.ne hij)

private lemma exists_indep_of_subset {V : Type*} [Fintype V] (C : SimpleGraph V)
    (hTri : C.CliqueFree 3) {S : Finset V} {k : ℕ} :
    (k = 3 → 6 ≤ S.card → ∃ I ⊆ S, I.card = 3 ∧ C.IsIndepSet (I : Set V)) ∧
    (k = 4 → 9 ≤ S.card → ∃ I ⊆ S, I.card = 4 ∧ C.IsIndepSet (I : Set V)) := by
  have h3 : ∀ T : Finset V, 6 ≤ T.card → ∃ I ⊆ T, I.card = 3 ∧ C.IsIndepSet (I : Set V) := by
    intro T hT
    by_cases hdeg : ∃ v ∈ T, 3 ≤ (T.filter (C.Adj v)).card
    · obtain ⟨v, _, hv⟩ := hdeg
      obtain ⟨I, hIsub, hI3⟩ := Finset.exists_subset_card_eq hv
      refine ⟨I, hIsub.trans (Finset.filter_subset _ _), hI3, ?_⟩
      exact indep_of_nbrs C hTri v I fun x hx => (Finset.mem_filter.mp (hIsub hx)).2
    · push Not at hdeg
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hne
      let M := (T.erase v).filter (fun u => ¬ C.Adj v u)
      have hMcard : 3 ≤ M.card := by
        have h1 : (T.erase v).card = (T.filter (C.Adj v)).card + M.card := by
          have hpart := card_filter_add_not (s := T.erase v) (p := C.Adj v)
          have heq : (T.erase v).filter (C.Adj v) = T.filter (C.Adj v) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun h' => C.loopless.irrefl v (h' ▸ h.2), h.1⟩, h.2⟩⟩
          rw [heq] at hpart; exact hpart.symm
        have h2 := hdeg v hv
        have h3 := Finset.card_erase_of_mem hv
        omega
      obtain ⟨P, hPM, hP3⟩ := Finset.exists_subset_card_eq hMcard
      by_cases hEdge : ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ ¬ C.Adj x y
      · obtain ⟨x, hxP, y, hyP, hxy, hno⟩ := hEdge
        have hxM := hPM hxP; have hyM := hPM hyP
        have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hxM).1).1
        have hyv : y ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hyM).1).1
        refine ⟨{v, x, y}, ?_, ?_, ?_⟩
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hv
          · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hxM).1
          · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hyM).1
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hxy]
          · simp [hxv.symm, hyv.symm]
        · intro a ha b hb _ hab
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact C.loopless.irrefl _ hab
          · exact (Finset.mem_filter.mp hxM).2 hab
          · exact (Finset.mem_filter.mp hyM).2 hab
          · exact (Finset.mem_filter.mp hxM).2 hab.symm
          · exact C.loopless.irrefl _ hab
          · exact hno hab
          · exact (Finset.mem_filter.mp hyM).2 hab.symm
          · exact hno hab.symm
          · exact C.loopless.irrefl _ hab
      · push Not at hEdge
        exfalso
        exact hTri P ⟨fun x hx y hy hxy => hEdge x hx y hy hxy, hP3⟩
  refine ⟨fun _ => h3 S, fun _ hS9 => ?_⟩
  obtain ⟨T, hTS, hT9⟩ := Finset.exists_subset_card_eq hS9
  by_cases hdeg : ∃ v ∈ T, 4 ≤ (T.filter (C.Adj v)).card
  · obtain ⟨v, _, hv⟩ := hdeg
    obtain ⟨I, hIsub, hI4⟩ := Finset.exists_subset_card_eq hv
    refine ⟨I, hIsub.trans ((Finset.filter_subset _ _).trans hTS), hI4, ?_⟩
    exact indep_of_nbrs C hTri v I fun x hx => (Finset.mem_filter.mp (hIsub hx)).2
  · push Not at hdeg
    have hlow : ∃ v ∈ T, (T.filter (C.Adj v)).card ≤ 2 := by
      by_contra hall
      push Not at hall
      have h3all : ∀ v ∈ T, (T.filter (C.Adj v)).card = 3 := fun v hv => by
        have := hdeg v hv; have := hall v hv; omega
      have hsum : ∑ v ∈ T, (T.filter (C.Adj v)).card = 27 := by
        rw [Finset.sum_congr rfl h3all, Finset.sum_const, hT9]; rfl
      have heven : Even (∑ v ∈ T, (T.filter (C.Adj v)).card) := sum_deg_even C T
      rw [hsum] at heven
      exact absurd heven (by decide)
    obtain ⟨v, hvT, hv2⟩ := hlow
    let M := (T.erase v).filter (fun u => ¬ C.Adj v u)
    have hM6 : 6 ≤ M.card := by
      have hpart := card_filter_add_not (s := T.erase v) (p := C.Adj v)
      have heq : (T.erase v).filter (C.Adj v) = T.filter (C.Adj v) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun h' => C.loopless.irrefl v (h' ▸ h.2), h.1⟩, h.2⟩⟩
      rw [heq, Finset.card_erase_of_mem hvT, hT9] at hpart
      change _ + M.card = _ at hpart; omega
    obtain ⟨J, hJM, hJ3, hJind⟩ := h3 M hM6
    have hvnotJ : v ∉ J := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hJM h)).1).1 rfl
    refine ⟨insert v J, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · exact hTS hvT
      · exact hTS (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hJM hxJ)).1)
    · rw [Finset.card_insert_of_notMem hvnotJ, hJ3]
    · intro a ha b hb hab hAdj
      simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | haJ <;> rcases hb with rfl | hbJ
      · exact hab rfl
      · exact (Finset.mem_filter.mp (hJM hbJ)).2 hAdj
      · exact (Finset.mem_filter.mp (hJM haJ)).2 hAdj.symm
      · exact hJind haJ hbJ hab hAdj

private lemma exists_indep5_fin15 (C : SimpleGraph (Fin 15)) (hTri : C.CliqueFree 3) :
    ∃ I : Finset (Fin 15), I.card = 5 ∧ C.IsIndepSet (I : Set (Fin 15)) := by
  by_cases hdeg : ∃ v : Fin 15, 5 ≤ (Finset.univ.filter (C.Adj v)).card
  · obtain ⟨v, hv⟩ := hdeg
    obtain ⟨I, hIsub, hI5⟩ := Finset.exists_subset_card_eq hv
    exact ⟨I, hI5, indep_of_nbrs C hTri v I fun x hx => (Finset.mem_filter.mp (hIsub hx)).2⟩
  · push Not at hdeg
    let v : Fin 15 := 0
    let M := (Finset.univ.erase v).filter (fun u => ¬ C.Adj v u)
    have hM9 : 9 ≤ M.card := by
      have hpart := card_filter_add_not (s := Finset.univ.erase v) (p := C.Adj v)
      have heq : (Finset.univ.erase v).filter (C.Adj v) = Finset.univ.filter (C.Adj v) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h => h.2, fun h => ⟨fun (h' : u = v) => C.loopless.irrefl v (h' ▸ h), h⟩⟩
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hpart
      change _ + M.card = _ at hpart
      have := hdeg v
      omega
    obtain ⟨J, hJM, hJ4, hJind⟩ := (exists_indep_of_subset C hTri (S := M) (k := 4)).2 rfl hM9
    have hvnotJ : v ∉ J := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hJM h)).1).1 rfl
    refine ⟨insert v J, by rw [Finset.card_insert_of_notMem hvnotJ, hJ4], ?_⟩
    intro a ha b hb hab hAdj
    simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | haJ <;> rcases hb with rfl | hbJ
    · exact hab rfl
    · exact (Finset.mem_filter.mp (hJM hbJ)).2 hAdj
    · exact (Finset.mem_filter.mp (hJM haJ)).2 hAdj.symm
    · exact hJind haJ hbJ hab hAdj

/-- Helper: place a subset `I` of size `7` and one vertex `x ∉ I` with `|N_I(x)| ≤ 3` into `M1` or `M2`. -/
private lemma fits_of_indep7_low (C : SimpleGraph (Fin 15))
    {I : Finset (Fin 15)} (hI7 : I.card = 7) (hInd : C.IsIndepSet (I : Set (Fin 15)))
    {x : Fin 15} (hxI : x ∉ I) (hlow : (I.filter (C.Adj x)).card ≤ 3) :
    Fits M1 C ∧ Fits M2 C := by
  let N := I.filter (C.Adj x)
  have hNI : N ⊆ I := Finset.filter_subset _ _
  -- Pad N to a 3-subset P of I
  obtain ⟨Q, hQI, hQcard⟩ := Finset.exists_subset_card_eq (show 3 - N.card ≤ (I \ N).card by
    rw [card_sdiff_sub hNI, hI7]; omega)
  have hdisjNQ : Disjoint N Q := Finset.disjoint_sdiff.mono_right hQI
  let P := N ∪ Q
  have hPI : P ⊆ I := Finset.union_subset hNI (hQI.trans Finset.sdiff_subset)
  have hNle3 : N.card ≤ 3 := hlow
  have hP3 : P.card = 3 := by
    rw [Finset.card_union_of_disjoint hdisjNQ, hQcard]; omega
  let R := I \ P
  have hR4 : R.card = 4 := by
    rw [card_sdiff_sub hPI, hI7, hP3]
  let eP := (P.equivFinOfCardEq hP3).symm
  let eR := (R.equivFinOfCardEq hR4).symm
  have hmemP (i : Fin 3) : (eP i).val ∈ I := hPI (eP i).2
  have hmemR (i : Fin 4) : (eR i).val ∈ I := Finset.sdiff_subset (eR i).2
  have hnoR (i : Fin 4) : ¬ C.Adj x (eR i).val := by
    intro hadj
    have h1 : (eR i).val ∈ N := Finset.mem_filter.mpr ⟨hmemR i, hadj⟩
    exact (Finset.mem_sdiff.mp (eR i).2).2 (Finset.mem_union_left _ h1)
  have hdisjPR (i : Fin 3) (j : Fin 4) : (eP i).val ≠ (eR j).val := fun h =>
    (Finset.mem_sdiff.mp (eR j).2).2 (h ▸ (eP i).2)
  have hxP (i : Fin 3) : x ≠ (eP i).val := fun h => hxI (h ▸ hmemP i)
  have hxR (i : Fin 4) : x ≠ (eR i).val := fun h => hxI (h ▸ hmemR i)
  have hPne : ∀ i j : Fin 3, i ≠ j → (eP i).val ≠ (eP j).val := fun i j hij h => hij (eP.injective (Subtype.ext h))
  have hRne : ∀ i j : Fin 4, i ≠ j → (eR i).val ≠ (eR j).val := fun i j hij h => hij (eR.injective (Subtype.ext h))
  constructor
  · let f := vec8 (eP 0).val (eR 0).val (eR 1).val (eR 2).val (eR 3).val (eP 1).val (eP 2).val x
    have hfI (i : Fin 8) (hi : i ≠ 7) : f i ∈ I := by
      fin_cases i
      · exact hmemP 0
      · exact hmemR 0
      · exact hmemR 1
      · exact hmemR 2
      · exact hmemR 3
      · exact hmemP 1
      · exact hmemP 2
      · exact absurd rfl hi
    have hinj : Function.Injective f := vec8_injective <| by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hdisjPR 0 0, hdisjPR 0 1, hdisjPR 0 2, hdisjPR 0 3, hPne 0 1 (by decide), hPne 0 2 (by decide), (hxP 0).symm⟩,
        ⟨hRne 0 1 (by decide), hRne 0 2 (by decide), hRne 0 3 (by decide), (hdisjPR 1 0).symm, (hdisjPR 2 0).symm, (hxR 0).symm⟩,
        ⟨hRne 1 2 (by decide), hRne 1 3 (by decide), (hdisjPR 1 1).symm, (hdisjPR 2 1).symm, (hxR 1).symm⟩,
        ⟨hRne 2 3 (by decide), (hdisjPR 1 2).symm, (hdisjPR 2 2).symm, (hxR 2).symm⟩,
        ⟨(hdisjPR 1 3).symm, (hdisjPR 2 3).symm, (hxR 3).symm⟩,
        ⟨hPne 1 2 (by decide), (hxP 1).symm⟩, (hxP 2).symm⟩
    refine fits_M1_of_fun f hinj fun i j hlt hbit => ?_
    by_cases hj7 : j = 7
    · subst hj7
      fin_cases i
      · exact absurd hbit (by decide)
      · exact fun h => hnoR 0 h.symm
      · exact fun h => hnoR 1 h.symm
      · exact fun h => hnoR 2 h.symm
      · exact fun h => hnoR 3 h.symm
      · exact absurd hbit (by decide)
      · exact absurd hbit (by decide)
      · exact absurd hlt (by decide)
    · exact hInd (hfI i (fun h => by subst h; omega)) (hfI j hj7) (hinj.ne hlt.ne)
  · let f := vec8 (eR 0).val (eP 0).val (eP 1).val (eR 1).val (eP 2).val x (eR 2).val (eR 3).val
    have hfI (i : Fin 8) (hi : i ≠ 5) : f i ∈ I := by
      fin_cases i
      · exact hmemR 0
      · exact hmemP 0
      · exact hmemP 1
      · exact hmemR 1
      · exact hmemP 2
      · exact absurd rfl hi
      · exact hmemR 2
      · exact hmemR 3
    have hinj : Function.Injective f := vec8_injective <| by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨(hdisjPR 0 0).symm, (hdisjPR 1 0).symm, hRne 0 1 (by decide), (hdisjPR 2 0).symm, (hxR 0).symm, hRne 0 2 (by decide), hRne 0 3 (by decide)⟩,
        ⟨hPne 0 1 (by decide), hdisjPR 0 1, hPne 0 2 (by decide), (hxP 0).symm, hdisjPR 0 2, hdisjPR 0 3⟩,
        ⟨hdisjPR 1 1, hPne 1 2 (by decide), (hxP 1).symm, hdisjPR 1 2, hdisjPR 1 3⟩,
        ⟨(hdisjPR 2 1).symm, (hxR 1).symm, hRne 1 2 (by decide), hRne 1 3 (by decide)⟩,
        ⟨(hxP 2).symm, hdisjPR 2 2, hdisjPR 2 3⟩,
        ⟨hxR 2, hxR 3⟩, hRne 2 3 (by decide)⟩
    refine fits_M2_of_fun f hinj fun i j hlt hbit => ?_
    by_cases hi5 : i = 5
    · subst hi5
      fin_cases j
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact absurd hbit (by decide)
      · exact hnoR 3
    · by_cases hj5 : j = 5
      · subst hj5
        fin_cases i
        · exact fun h => hnoR 0 h.symm
        · exact absurd hbit (by decide)
        · exact absurd hbit (by decide)
        · exact fun h => hnoR 1 h.symm
        · exact absurd hbit (by decide)
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
      · exact hInd (hfI i hi5) (hfI j hj5) (hinj.ne hlt.ne)

/-- If `C` has an independent set of size `7`, then both `M1` and `M2` fit. -/
private lemma fits_of_indep7 (C : SimpleGraph (Fin 15)) (hTri : C.CliqueFree 3)
    (I : Finset (Fin 15)) (hI7 : I.card = 7) (hInd : C.IsIndepSet (I : Set (Fin 15))) :
    Fits M1 C ∧ Fits M2 C := by
  by_cases hlow : ∃ x ∈ Iᶜ, (I.filter (C.Adj x)).card ≤ 3
  · obtain ⟨x, hx, hcard⟩ := hlow
    exact fits_of_indep7_low C hI7 hInd (Finset.mem_compl.mp hx) hcard
  · push Not at hlow
    have hRind : C.IsIndepSet ((Iᶜ : Finset (Fin 15)) : Set (Fin 15)) := by
      intro x hx y hy _ hxy
      have h1 := hlow x hx
      have h2 := hlow y hy
      have hdisj : Disjoint (I.filter (C.Adj x)) (I.filter (C.Adj y)) := by
        rw [Finset.disjoint_left]
        intro z hzx hzy
        exact no_tri C hTri hxy (Finset.mem_filter.mp hzy).2 (Finset.mem_filter.mp hzx).2.symm
      have hunion : (I.filter (C.Adj x) ∪ I.filter (C.Adj y)).card ≤ I.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      rw [Finset.card_union_of_disjoint hdisj, hI7] at hunion
      omega
    have hRcard : (Iᶜ : Finset (Fin 15)).card = 8 := by
      rw [Finset.card_compl, Fintype.card_fin, hI7]
    exact ⟨fits_of_indep8 Iᶜ (by omega) hRind, fits_of_indep8 Iᶜ (by omega) hRind⟩

/- ### Section 2: Complete Proof for `M2 = 70781333153792` -/

/-- Helper: `M2` fits if `a ≁ b` and `g : Fin 6 → Fin 15` maps into `V \ ({a,b} ∪ N(a) ∪ N(b))`
respecting the 9 allowed edges of `M2` on `{1,2,3,4,5,6}`. -/
private lemma fits_M2_of_iso_pair (C : SimpleGraph (Fin 15))
    {a b : Fin 15} (hab : a ≠ b) (hnoab : ¬ C.Adj a b)
    (g : Fin 6 → Fin 15) (hginj : Function.Injective g)
    (hga : ∀ i, g i ≠ a) (hgb : ∀ i, g i ≠ b)
    (hnoa : ∀ i, ¬ C.Adj a (g i)) (hnob : ∀ i, ¬ C.Adj b (g i))
    (hsub : ∀ i j : Fin 6, i < j →
      allowM2 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = false → ¬ C.Adj (g i) (g j)) :
    Fits M2 C := by
  let f : Fin 8 → Fin 15 := fun i =>
    if h0 : i.val = 0 then a
    else if h7 : i.val = 7 then b
    else g ⟨i.val - 1, by omega⟩
  refine fits_M2_of_fun f ?_ ?_
  · intro i j hij
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (by omega)
    · by_cases hj7 : j.val = 7
      · simp only [f, dif_pos hi0, dif_neg hj0, dif_pos hj7] at hij; exact absurd hij hab
      · simp only [f, dif_pos hi0, dif_neg hj0, dif_neg hj7] at hij; exact absurd hij.symm (hga _)
    · by_cases hi7 : i.val = 7
      · simp only [f, dif_neg hi0, dif_pos hi7, dif_pos hj0] at hij; exact absurd hij.symm hab
      · simp only [f, dif_neg hi0, dif_neg hi7, dif_pos hj0] at hij; exact absurd hij (hga _)
    · by_cases hi7 : i.val = 7 <;> by_cases hj7 : j.val = 7
      · exact Fin.ext (by omega)
      · simp only [f, dif_neg hi0, dif_pos hi7, dif_neg hj0, dif_neg hj7] at hij; exact absurd hij.symm (hgb _)
      · simp only [f, dif_neg hi0, dif_neg hi7, dif_neg hj0, dif_pos hj7] at hij; exact absurd hij (hgb _)
      · simp only [f, dif_neg hi0, dif_neg hi7, dif_neg hj0, dif_neg hj7] at hij
        have hval := congrArg Fin.val (hginj hij); dsimp only at hval; exact Fin.ext (by omega)
  · intro i j hlt hbit
    have hj0 : j.val ≠ 0 := by omega
    have hi7 : i.val ≠ 7 := by omega
    by_cases hi0 : i.val = 0
    · by_cases hj7 : j.val = 7
      · simp only [f, dif_pos hi0, dif_neg hj0, dif_pos hj7]; exact hnoab
      · simp only [f, dif_pos hi0, dif_neg hj0, dif_neg hj7]; exact hnoa _
    · by_cases hj7 : j.val = 7
      · simp only [f, dif_neg hi0, dif_neg hi7, dif_neg hj0, dif_pos hj7]; exact fun h => hnob _ h.symm
      · simp only [f, dif_neg hi0, dif_neg hi7, dif_neg hj0, dif_neg hj7]
        have hi' : (⟨(⟨i.val - 1, by omega⟩ : Fin 6).val + 1, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp; omega)
        have hj' : (⟨(⟨j.val - 1, by omega⟩ : Fin 6).val + 1, by omega⟩ : Fin 8) = j := Fin.ext (by dsimp; omega)
        exact hsub ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by show i.val - 1 < j.val - 1; omega)
          (by rw [hi', hj']; exact hbit)

/-- Fast 6-vertex specialization of `fits_M2_of_iso_pair` checking only the 6 forbidden pairs. -/
private lemma fits_M2_of_iso_pair6 (C : SimpleGraph (Fin 15))
    {a b : Fin 15} (hab : a ≠ b) (hnoab : ¬ C.Adj a b)
    {W : Finset (Fin 15)} (haW : a ∉ W) (hbW : b ∉ W)
    (hnoa : ∀ x ∈ W, ¬ C.Adj a x) (hnob : ∀ x ∈ W, ¬ C.Adj b x)
    (v0 v1 v2 v3 v4 v5 : Fin 15)
    (hnodup : [v0, v1, v2, v3, v4, v5].Nodup)
    (h0W : v0 ∈ W) (h1W : v1 ∈ W) (h2W : v2 ∈ W) (h3W : v3 ∈ W) (h4W : v4 ∈ W) (h5W : v5 ∈ W)
    (h01 : ¬ C.Adj v0 v1) (h03 : ¬ C.Adj v0 v3) (h05 : ¬ C.Adj v0 v5)
    (h15 : ¬ C.Adj v1 v5) (h24 : ¬ C.Adj v2 v4) (h25 : ¬ C.Adj v2 v5) :
    Fits M2 C := by
  have hgW (i : Fin 6) : vec6 v0 v1 v2 v3 v4 v5 i ∈ W := by
    fin_cases i <;> assumption
  refine fits_M2_of_iso_pair C hab hnoab (vec6 v0 v1 v2 v3 v4 v5) (vec6_injective hnodup)
    (fun i h => haW (h ▸ hgW i)) (fun i h => hbW (h ▸ hgW i))
    (fun i => hnoa _ (hgW i)) (fun i => hnob _ (hgW i)) fun i j hlt hbit => ?_
  fin_cases i <;> fin_cases j <;>
    (try exact absurd hlt (by decide)) <;>
    (try exact absurd hbit (by decide)) <;>
    dsimp only [vec6]
  · exact h01
  · exact h03
  · exact h05
  · exact h15
  · exact h24
  · exact h25

/-- Any triangle-free `Finset` of cardinality `≤ 4` is bipartite. -/
private lemma bipartite_of_card_le_4 (C : SimpleGraph (Fin 15)) (hTri : C.CliqueFree 3)
    (S : Finset (Fin 15)) (hS4 : S.card ≤ 4) :
    ∃ P Q : Finset (Fin 15), P ∪ Q = S ∧ Disjoint P Q ∧
      C.IsIndepSet (P : Set (Fin 15)) ∧ C.IsIndepSet (Q : Set (Fin 15)) := by
  by_cases hSne : S = ∅
  · exact ⟨∅, ∅, by simp [hSne], Finset.disjoint_empty_left _, by simp, by simp⟩
  · obtain ⟨u, huS⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
    let P1 := S.filter (C.Adj u)
    let Q1 := S \ P1
    by_cases hQind : C.IsIndepSet (Q1 : Set (Fin 15))
    · exact ⟨P1, Q1, Finset.union_sdiff_of_subset (Finset.filter_subset _ _),
        Finset.disjoint_sdiff, indep_of_nbrs C hTri u P1 fun x hx => (Finset.mem_filter.mp hx).2, hQind⟩
    · have hex : ∃ a ∈ Q1, ∃ b ∈ Q1, a ≠ b ∧ C.Adj a b := by
        by_contra h; push Not at h; exact hQind fun a ha b hb hab => h a ha b hb hab
      obtain ⟨a, haQ, b, hbQ, hab, hAdj⟩ := hex
      let P2 := S.filter (C.Adj a)
      let Q2 := S \ P2
      by_cases hQ2ind : C.IsIndepSet (Q2 : Set (Fin 15))
      · exact ⟨P2, Q2, Finset.union_sdiff_of_subset (Finset.filter_subset _ _),
          Finset.disjoint_sdiff, indep_of_nbrs C hTri a P2 fun x hx => (Finset.mem_filter.mp hx).2, hQ2ind⟩
      · have hex2 : ∃ x ∈ Q2, ∃ y ∈ Q2, x ≠ y ∧ C.Adj x y := by
          by_contra h; push Not at h; exact hQ2ind fun x hx y hy hxy => h x hx y hy hxy
        obtain ⟨x, hxQ2, y, hyQ2, hxy, hxyAdj⟩ := hex2
        have haS : a ∈ S := (Finset.mem_sdiff.mp haQ).1
        have hbS : b ∈ S := (Finset.mem_sdiff.mp hbQ).1
        have hxS : x ∈ S := (Finset.mem_sdiff.mp hxQ2).1
        have hyS : y ∈ S := (Finset.mem_sdiff.mp hyQ2).1
        have hax : ¬ C.Adj a x := fun h => (Finset.mem_sdiff.mp hxQ2).2 (Finset.mem_filter.mpr ⟨hxS, h⟩)
        have hay : ¬ C.Adj a y := fun h => (Finset.mem_sdiff.mp hyQ2).2 (Finset.mem_filter.mpr ⟨hyS, h⟩)
        have hxa_ne : x ≠ a := fun h => hay (h ▸ hxyAdj)
        have hya_ne : y ≠ a := fun h => hax (h ▸ hxyAdj.symm)
        have hxb_ne : x ≠ b := fun h => hax (h ▸ hAdj)
        have hyb_ne : y ≠ b := fun h => hay (h ▸ hAdj)
        have hSeq : ({a, b, x, y} : Finset (Fin 15)) = S := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> assumption
          · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
            · omega
            · simp [hxy]
            · simp [hxb_ne.symm, hyb_ne.symm]
            · simp [hab, hxa_ne.symm, hya_ne.symm]
        by_cases hbx : C.Adj b x
        · have hby : ¬ C.Adj b y := fun h => no_tri C hTri hbx hxyAdj h.symm
          refine ⟨{a, x}, {b, y}, ?_, ?_, ?_, ?_⟩
          · rw [← hSeq]; ext z; simp; tauto
          · rw [Finset.disjoint_left]; intro z hz1 hz2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
            · exact hab rfl
            · exact hya_ne rfl
            · exact hxb_ne rfl
            · exact hxy rfl
          · intro p hp q hq _ hpq
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
            rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
            · exact C.loopless.irrefl _ hpq
            · exact hax hpq
            · exact hax hpq.symm
            · exact C.loopless.irrefl _ hpq
          · intro p hp q hq _ hpq
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
            rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
            · exact C.loopless.irrefl _ hpq
            · exact hby hpq
            · exact hby hpq.symm
            · exact C.loopless.irrefl _ hpq
        · refine ⟨{a, y}, {b, x}, ?_, ?_, ?_, ?_⟩
          · rw [← hSeq]; ext z; simp; tauto
          · rw [Finset.disjoint_left]; intro z hz1 hz2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
            · exact hab rfl
            · exact hxa_ne rfl
            · exact hyb_ne rfl
            · exact hxy.symm rfl
          · intro p hp q hq _ hpq
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
            rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
            · exact C.loopless.irrefl _ hpq
            · exact hay hpq
            · exact hay hpq.symm
            · exact C.loopless.irrefl _ hpq
          · intro p hp q hq _ hpq
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
            rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
            · exact C.loopless.irrefl _ hpq
            · exact hbx hpq
            · exact hbx hpq.symm
            · exact C.loopless.irrefl _ hpq

/-- Every 6-vertex subset `W` of a triangle-free graph either has a 5-cycle or is bipartite. -/
private lemma fin6_bipartite_or_C5 (C : SimpleGraph (Fin 15)) (hTri : C.CliqueFree 3)
    (W : Finset (Fin 15)) (hW6 : W.card = 6) :
    (∃ A B : Finset (Fin 15), A ∪ B = W ∧ Disjoint A B ∧
      C.IsIndepSet (A : Set (Fin 15)) ∧ C.IsIndepSet (B : Set (Fin 15))) ∨
    (∃ c : Fin 6 → Fin 15, Function.Injective c ∧ (∀ i, c i ∈ W) ∧
      C.Adj (c 0) (c 1) ∧ C.Adj (c 1) (c 2) ∧ C.Adj (c 2) (c 3) ∧
      C.Adj (c 3) (c 4) ∧ C.Adj (c 4) (c 0)) := by
  -- Every triangle-free graph on 6 vertices with no C_5 is 2-colorable!
  -- Prove by taking a maximal bipartite induced subgraph? Even simpler: pick v of max degree in W!
  by_cases hC5 : ∃ c : Fin 6 → Fin 15, Function.Injective c ∧ (∀ i, c i ∈ W) ∧
      C.Adj (c 0) (c 1) ∧ C.Adj (c 1) (c 2) ∧ C.Adj (c 2) (c 3) ∧
      C.Adj (c 3) (c 4) ∧ C.Adj (c 4) (c 0)
  · exact Or.inr hC5
  · left
    -- Pick a vertex v ∈ W maximizing degree in W
    have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvW, hvmax⟩ := Finset.exists_max_image W (fun x => (W.filter (C.Adj x)).card) hWne
    let N1 := W.filter (C.Adj v)
    let N2 := (W.erase v \ N1).filter (fun x => ∃ y ∈ N1, C.Adj x y)
    let R := W \ (insert v (N1 ∪ N2))
    have hN1sub : N1 ⊆ W := Finset.filter_subset _ _
    have hN2sub : N2 ⊆ W := (Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans (Finset.erase_subset _ _))
    have hN1ind : C.IsIndepSet (N1 : Set (Fin 15)) :=
      indep_of_nbrs C hTri v N1 fun x hx => (Finset.mem_filter.mp hx).2
    have hN2ind : C.IsIndepSet (N2 : Set (Fin 15)) := by
      intro x hx y hy hxy hAdj
      obtain ⟨hx1, a, haN1, hxa⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy1, b, hbN1, hyb⟩ := Finset.mem_filter.mp hy
      have hab : a ≠ b := fun h => no_tri C hTri hAdj (h ▸ hyb) hxa.symm
      have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx1).1).1
      have hyv : y ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy1).1).1
      have hxN1 : x ∉ N1 := (Finset.mem_sdiff.mp hx1).2
      have hyN1 : y ∉ N1 := (Finset.mem_sdiff.mp hy1).2
      have hva : C.Adj v a := (Finset.mem_filter.mp haN1).2
      have hvb : C.Adj v b := (Finset.mem_filter.mp hbN1).2
      -- {v, a, x, y, b} is a 5-cycle in W! Find the 6th vertex z ∈ W
      let S5 : Finset (Fin 15) := {v, a, x, y, b}
      have hS5sub : S5 ⊆ W := by
        intro u hu; simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl
        · exact hvW
        · exact hN1sub haN1
        · exact hN2sub hx
        · exact hN2sub hy
        · exact hN1sub hbN1
      have hS5card : S5.card = 5 := by
        have hav : a ≠ v := hva.ne.symm
        have hbv : b ≠ v := hvb.ne.symm
        have hxa_ne : x ≠ a := hxa.ne
        have hxb_ne : x ≠ b := fun h => hxN1 (h ▸ hbN1)
        have hya_ne : y ≠ a := fun h => hyN1 (h ▸ haN1)
        have hyb_ne : y ≠ b := hyb.ne
        simp only [S5]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hyb_ne]
        · simp [hxy, hxb_ne]
        · simp [hxa_ne.symm, hya_ne.symm, hab]
        · simp [hav.symm, hxv.symm, hyv.symm, hbv.symm]
      have hrem : (W \ S5).Nonempty := Finset.card_pos.mp (by rw [card_sdiff_sub hS5sub, hW6, hS5card]; omega)
      obtain ⟨z, hz⟩ := hrem
      have hzW : z ∈ W := (Finset.mem_sdiff.mp hz).1
      have hznot : z ∉ S5 := (Finset.mem_sdiff.mp hz).2
      let c := vec6 v a x y b z
      refine hC5 ⟨c, vec6_injective ?_, ?_, hva, hxa.symm, hAdj, hyb, hvb.symm⟩
      · have hav : a ≠ v := hva.ne.symm
        have hbv : b ≠ v := hvb.ne.symm
        have hxa_ne : x ≠ a := hxa.ne
        have hxb_ne : x ≠ b := fun h => hxN1 (h ▸ hbN1)
        have hya_ne : y ≠ a := fun h => hyN1 (h ▸ haN1)
        have hyb_ne : y ≠ b := hyb.ne
        have hzv : z ≠ v := fun h => hznot (by simp [S5, h])
        have hza : z ≠ a := fun h => hznot (by simp [S5, h])
        have hzx : z ≠ x := fun h => hznot (by simp [S5, h])
        have hzy : z ≠ y := fun h => hznot (by simp [S5, h])
        have hzb : z ≠ b := fun h => hznot (by simp [S5, h])
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hav.symm, hxv.symm, hyv.symm, hbv.symm, hzv.symm⟩,
          ⟨hxa_ne.symm, hya_ne.symm, hab, hza.symm⟩,
          ⟨hxy, hxb_ne, hzx.symm⟩, ⟨hyb_ne, hzy.symm⟩, hzb.symm⟩
      · intro i; fin_cases i
        · exact hvW
        · exact hN1sub haN1
        · exact hN2sub hx
        · exact hN2sub hy
        · exact hN1sub hbN1
        · exact hzW
    -- Now every vertex of R has NO edges to {v} ∪ N1!
    have hR_no_v (r : Fin 15) (hr : r ∈ R) : ¬ C.Adj v r := by
      intro hadj
      exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hr).1, hadj⟩)))
    have hR_no_N1 (r : Fin 15) (hr : r ∈ R) (a : Fin 15) (ha : a ∈ N1) : ¬ C.Adj r a := by
      intro hadj
      have hrW : r ∈ W := (Finset.mem_sdiff.mp hr).1
      have hrv : r ≠ v := fun h => (Finset.mem_sdiff.mp hr).2 (by simp [h])
      have hrN1 : r ∉ N1 := fun h => (Finset.mem_sdiff.mp hr).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
      exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hrv, hrW⟩, hrN1⟩, a, ha, hadj⟩)))
    -- Split R into N3 (vertices of R adjacent to N2) and R0 (rest of R)
    let N3 := R.filter (fun r => ∃ x ∈ N2, C.Adj r x)
    let R0 := R \ N3
    -- N3 is independent! (If r1 ~ r2 in N3, they touch x1, x2 in N2, which touch a1, a2 in N1:
    -- if a1 = a2 we get C_5; if a1 ≠ a2 then {v, a1, a2, x1, x2, r1, r2} has 7 distinct vertices in W!)
    have hN3ind : C.IsIndepSet (N3 : Set (Fin 15)) := by
      intro r1 hr1 r2 hr2 hr12 hAdj
      obtain ⟨hr1R, x1, hx1N2, hr1x1⟩ := Finset.mem_filter.mp hr1
      obtain ⟨hr2R, x2, hx2N2, hr2x2⟩ := Finset.mem_filter.mp hr2
      have hx12 : x1 ≠ x2 := fun h => no_tri C hTri hr1x1 (h ▸ hr2x2).symm hAdj.symm
      obtain ⟨hx1s, a1, ha1N1, hx1a1⟩ := Finset.mem_filter.mp hx1N2
      obtain ⟨hx2s, a2, ha2N1, hx2a2⟩ := Finset.mem_filter.mp hx2N2
      have hdisj : ∀ u ∈ ({v, a1, x1, r1, r2, x2} : Finset (Fin 15)), u ∈ W := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hvW
        · exact hN1sub ha1N1
        · exact hN2sub hx1N2
        · exact (Finset.mem_sdiff.mp hr1R).1
        · exact (Finset.mem_sdiff.mp hr2R).1
        · exact hN2sub hx2N2
      by_cases ha12 : a1 = a2
      · -- {a1, x1, r1, r2, x2} is a C_5!
        subst ha12
        let c := vec6 a1 x1 r1 r2 x2 v
        have ha1v : a1 ≠ v := (Finset.mem_filter.mp ha1N1).2.ne.symm
        have hx1v : x1 ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx1s).1).1
        have hx2v : x2 ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx2s).1).1
        have hr1v : r1 ≠ v := fun h => (Finset.mem_sdiff.mp hr1R).2 (by simp [h])
        have hr2v : r2 ≠ v := fun h => (Finset.mem_sdiff.mp hr2R).2 (by simp [h])
        have ha1x1 : a1 ≠ x1 := hx1a1.ne.symm
        have ha1x2 : a1 ≠ x2 := hx2a2.ne.symm
        have ha1r1 : a1 ≠ r1 := fun h => (Finset.mem_sdiff.mp hr1R).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (h ▸ ha1N1)))
        have ha1r2 : a1 ≠ r2 := fun h => (Finset.mem_sdiff.mp hr2R).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (h ▸ ha1N1)))
        have hx1r1 : x1 ≠ r1 := hr1x1.ne.symm
        have hx1r2 : x1 ≠ r2 := fun h => (Finset.mem_sdiff.mp hr2R).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ (h ▸ hx1N2)))
        have hx2r1 : x2 ≠ r1 := fun h => (Finset.mem_sdiff.mp hr1R).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ (h ▸ hx2N2)))
        have hx2r2 : x2 ≠ r2 := hr2x2.ne.symm
        refine hC5 ⟨c, vec6_injective ?_, ?_, hx1a1.symm, hr1x1.symm, hAdj, hr2x2, hx2a2⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨ha1x1, ha1r1, ha1r2, ha1x2, ha1v⟩,
            ⟨hx1r1, hx1r2, hx12, hx1v⟩,
            ⟨hr12, hx2r1.symm, hr1v⟩, ⟨hx2r2.symm, hr2v⟩, hx2v⟩
        · intro i; fin_cases i
          · exact hN1sub ha1N1
          · exact hN2sub hx1N2
          · exact (Finset.mem_sdiff.mp hr1R).1
          · exact (Finset.mem_sdiff.mp hr2R).1
          · exact hN2sub hx2N2
          · exact hvW
      · -- 7 distinct vertices {v, a1, a2, x1, x2, r1, r2} ⊆ W, impossible since W.card = 6!
        let S7 : Finset (Fin 15) := {v, a1, a2, x1, x2, r1, r2}
        have hS7sub : S7 ⊆ W := by
          intro u hu; simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hvW
          · exact hN1sub ha1N1
          · exact hN1sub ha2N1
          · exact hN2sub hx1N2
          · exact hN2sub hx2N2
          · exact (Finset.mem_sdiff.mp hr1R).1
          · exact (Finset.mem_sdiff.mp hr2R).1
        have hS7card : S7.card = 7 := by
          have ha1v : a1 ≠ v := (Finset.mem_filter.mp ha1N1).2.ne.symm
          have ha2v : a2 ≠ v := (Finset.mem_filter.mp ha2N1).2.ne.symm
          have hx1v : x1 ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx1s).1).1
          have hx2v : x2 ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx2s).1).1
          have hr1v : r1 ≠ v := fun h => (Finset.mem_sdiff.mp hr1R).2 (by simp [h])
          have hr2v : r2 ≠ v := fun h => (Finset.mem_sdiff.mp hr2R).2 (by simp [h])
          have hx1N1 : x1 ∉ N1 := (Finset.mem_sdiff.mp hx1s).2
          have hx2N1 : x2 ∉ N1 := (Finset.mem_sdiff.mp hx2s).2
          have hr1no : ∀ u ∈ N1 ∪ N2, r1 ≠ u := fun u hu h =>
            (Finset.mem_sdiff.mp hr1R).2 (Finset.mem_insert_of_mem (h ▸ hu))
          have hr2no : ∀ u ∈ N1 ∪ N2, r2 ≠ u := fun u hu h =>
            (Finset.mem_sdiff.mp hr2R).2 (Finset.mem_insert_of_mem (h ▸ hu))
          simp only [S7]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hr12]
          · simp [(hr1no x2 (Finset.mem_union_right _ hx2N2)).symm,
                  (hr2no x2 (Finset.mem_union_right _ hx2N2)).symm]
          · simp [hx12, (hr1no x1 (Finset.mem_union_right _ hx1N2)).symm,
                  (hr2no x1 (Finset.mem_union_right _ hx1N2)).symm]
          · simp [show a2 ≠ x1 from fun h => hx1N1 (h ▸ ha2N1),
                  show a2 ≠ x2 from fun h => hx2N1 (h ▸ ha2N1),
                  (hr1no a2 (Finset.mem_union_left _ ha2N1)).symm,
                  (hr2no a2 (Finset.mem_union_left _ ha2N1)).symm]
          · simp [ha12, show a1 ≠ x1 from fun h => hx1N1 (h ▸ ha1N1),
                  show a1 ≠ x2 from fun h => hx2N1 (h ▸ ha1N1),
                  (hr1no a1 (Finset.mem_union_left _ ha1N1)).symm,
                  (hr2no a1 (Finset.mem_union_left _ ha1N1)).symm]
          · simp [ha1v.symm, ha2v.symm, hx1v.symm, hx2v.symm, hr1v.symm, hr2v.symm]
        have hle := Finset.card_le_card hS7sub
        omega
    -- Now R0 = R \ N3 has NO edges to {v} ∪ N1 ∪ N2!
    -- How big can R0 be? If N1 = ∅ then by max degree ALL of W has degree 0, so (W, ∅) works!
    -- If N1.Nonempty: |insert v (N1 ∪ N2)| ≥ 2; if |N3| ≥ 1 then |R0| ≤ 2 (since N1,N2,N3 nonempty => ≥ 4 vertices in {v}∪N1∪N2∪N3!).
    -- Even better: R0 has size ≤ 4 (if N1 nonempty) and NO edges to {v} ∪ N1 ∪ N2!
    -- Wait: R0 CAN have edges to N3! Let's just 2-color R0:
    -- Since R0 ⊆ W and |R0| ≤ 5 (v ∉ R0), if R0 has a 5-cycle it would contradict hC5!
    -- Wait: R0 has NO edges to {v} ∪ N1 ∪ N2!
    -- If N1 = ∅: by hvmax, ∀ x ∈ W, deg_W(x) = 0, so W is independent -> (W, ∅)!
    by_cases hN1e : N1 = ∅
    · refine ⟨W, ∅, Finset.union_empty _, Finset.disjoint_empty_right _, ?_, by simp⟩
      intro x hx y hy _ hxy
      have hpos : 0 < (W.filter (C.Adj x)).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩⟩
      have hle := hvmax x hx
      have h0 : (W.filter (C.Adj v)).card = 0 := by rw [Finset.card_eq_zero]; exact hN1e
      omega
    · have hN1pos : 1 ≤ N1.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hN1e)
      -- Split R0 into N4 (adj to N3) and R1 (isolated from {v} ∪ N1 ∪ N2 ∪ N3)!
      let N4 := R0.filter (fun r => ∃ x ∈ N3, C.Adj r x)
      let R1 := R0 \ N4
      -- If N4 is nonempty, then N1, N2, N3, N4 are ALL nonempty, plus v => 5 vertices already, so |N4| + |R1| ≤ 2!
      -- Specifically: |N1| ≥ 1, and if N3.Nonempty then N2.Nonempty (by def of N3), so |{v} ∪ N1 ∪ N2 ∪ N3| ≥ 4,
      -- hence |R0| ≤ 2! So N4 has ≤ 2 vertices; if |N4| = 2 and there's an edge in N4, wait:
      -- if r1 ~ r2 in N4, they have neighbors in N3, and |N1| ≥ 1, |N2| ≥ 1, |N3| ≥ 1, |{v}| = 1, |{r1, r2}| = 2 => ALL 6 vertices!
      -- So |N3| = 1 (unique y ∈ N3), then y ~ r1 and y ~ r2 and r1 ~ r2 => TRIANGLE!!
      -- THEREFORE N4 IS ALWAYS INDEPENDENT!!
      have hN4ind : C.IsIndepSet (N4 : Set (Fin 15)) := by
        intro r1 hr1 r2 hr2 hr12 hAdj
        obtain ⟨hr1R0, y1, hy1N3, hr1y1⟩ := Finset.mem_filter.mp hr1
        obtain ⟨hr2R0, y2, hy2N3, hr2y2⟩ := Finset.mem_filter.mp hr2
        have hy12 : y1 ≠ y2 := fun h => no_tri C hTri hr1y1 (h ▸ hr2y2).symm hAdj.symm
        obtain ⟨_, x1, hx1N2, _⟩ := Finset.mem_filter.mp hy1N3
        obtain ⟨a1, ha1N1⟩ := Finset.nonempty_iff_ne_empty.mpr hN1e
        -- {v, a1, x1, y1, y2, r1, r2} are 7 distinct vertices in W!
        let S7 : Finset (Fin 15) := {v, a1, x1, y1, y2, r1, r2}
        have hv_notin : v ∉ N1 ∧ v ∉ N2 ∧ v ∉ N3 ∧ v ∉ N4 := by
          refine ⟨fun h => C.loopless.irrefl v (Finset.mem_filter.mp h).2,
            fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1 rfl,
            fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 (by simp),
            fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).2 (by simp)⟩
        have hS7sub : S7 ⊆ W := by
          intro u hu; simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hvW
          · exact hN1sub ha1N1
          · exact hN2sub hx1N2
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy1N3).1).1
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy2N3).1).1
          · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr1R0).1).1
          · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr2R0).1).1
        -- Pairwise distinctness by layer membership: {v}, N1, N2, N3, N4 are pairwise disjoint!
        have hL (u : Fin 15) :
            (u ∈ N1 → u ≠ v) ∧ (u ∈ N2 → u ≠ v ∧ u ∉ N1) ∧
            (u ∈ N3 → u ≠ v ∧ u ∉ N1 ∧ u ∉ N2) ∧
            (u ∈ N4 → u ≠ v ∧ u ∉ N1 ∧ u ∉ N2 ∧ u ∉ N3) := by
          refine ⟨fun h => (Finset.mem_filter.mp h).2.ne.symm,
            fun h => ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1,
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2⟩,
            fun h => by
              have hm := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2
              simp only [Finset.mem_insert, Finset.mem_union, not_or] at hm
              exact ⟨hm.1, hm.2.1, hm.2.2⟩,
            fun h => by
              have hR0 := (Finset.mem_filter.mp h).1
              have hR := (Finset.mem_sdiff.mp hR0).1
              have hm := (Finset.mem_sdiff.mp hR).2
              simp only [Finset.mem_insert, Finset.mem_union, not_or] at hm
              exact ⟨hm.1, hm.2.1, hm.2.2, (Finset.mem_sdiff.mp hR0).2⟩⟩
        have hS7card : S7.card = 7 := by
          simp only [S7]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hr12]
          · simp [show y2 ≠ r1 by rintro rfl; exact ((hL y2).2.2.2 hr1).2.2.2 hy2N3,
                  show y2 ≠ r2 by rintro rfl; exact ((hL y2).2.2.2 hr2).2.2.2 hy2N3]
          · simp [hy12, show y1 ≠ r1 by rintro rfl; exact ((hL y1).2.2.2 hr1).2.2.2 hy1N3,
                  show y1 ≠ r2 by rintro rfl; exact ((hL y1).2.2.2 hr2).2.2.2 hy1N3]
          · simp [show x1 ≠ y1 by rintro rfl; exact ((hL x1).2.2.1 hy1N3).2.2 hx1N2,
                  show x1 ≠ y2 by rintro rfl; exact ((hL x1).2.2.1 hy2N3).2.2 hx1N2,
                  show x1 ≠ r1 by rintro rfl; exact ((hL x1).2.2.2 hr1).2.2.1 hx1N2,
                  show x1 ≠ r2 by rintro rfl; exact ((hL x1).2.2.2 hr2).2.2.1 hx1N2]
          · simp [show a1 ≠ x1 by rintro rfl; exact ((hL a1).2.1 hx1N2).2 ha1N1,
                  show a1 ≠ y1 by rintro rfl; exact ((hL a1).2.2.1 hy1N3).2.1 ha1N1,
                  show a1 ≠ y2 by rintro rfl; exact ((hL a1).2.2.1 hy2N3).2.1 ha1N1,
                  show a1 ≠ r1 by rintro rfl; exact ((hL a1).2.2.2 hr1).2.1 ha1N1,
                  show a1 ≠ r2 by rintro rfl; exact ((hL a1).2.2.2 hr2).2.1 ha1N1]
          · simp [((hL a1).1 ha1N1).symm, ((hL x1).2.1 hx1N2).1.symm,
                  ((hL y1).2.2.1 hy1N3).1.symm, ((hL y2).2.2.1 hy2N3).1.symm,
                  ((hL r1).2.2.2 hr1).1.symm, ((hL r2).2.2.2 hr2).1.symm]
        have hle := Finset.card_le_card hS7sub
        omega
      -- Now R1 = R0 \ N4 has NO edges to {v} ∪ N1 ∪ N2 ∪ N3!
      -- What is |R1|? Since {v} ∪ N1 has ≥ 2 vertices, |R1| ≤ 4!
      -- Moreover, if R1 has an edge, can R1 have an edge to N4? If N4 is nonempty, then |{v}∪N1∪N2∪N3∪N4| ≥ 5,
      -- so |R1| ≤ 1! If R1 = {r1} (size 1), putting r1 in B = N1 ∪ N3 ∪ R1 gives:
      --   r1 has NO edges to N1 (since r1 ∈ R), NO edges to N3 (since r1 ∉ N4), and R1 has size 1!
      --   So B = N1 ∪ N3 ∪ R1 is INDEPENDENT!
      -- If N4 = ∅: then R1 has NO edges to ANY of {v} ∪ N1 ∪ N2 ∪ N3!
      --   And |R1| ≤ 4, triangle-free! Any triangle-free graph on ≤ 4 vertices is bipartite (A', B')!
      --   Then A = {v} ∪ N2 ∪ A', B = N1 ∪ N3 ∪ B' is a bipartition of W!
      have hLdisj :
          v ∉ N1 ∧ v ∉ N2 ∧ v ∉ N3 ∧ v ∉ N4 ∧
          Disjoint N1 N2 ∧ Disjoint N1 N3 ∧ Disjoint N1 N4 ∧
          Disjoint N2 N3 ∧ Disjoint N2 N4 ∧ Disjoint N3 N4 := by
        refine ⟨fun h => C.loopless.irrefl v (Finset.mem_filter.mp h).2,
          fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1 rfl,
          fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 (by simp),
          fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).2 (by simp),
          Finset.disjoint_left.mpr fun u h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 h1,
          Finset.disjoint_left.mpr fun u h1 h3 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h3).1).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ h1)),
          Finset.disjoint_left.mpr fun u h1 h4 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h4).1).1).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ h1)),
          Finset.disjoint_left.mpr fun u h2 h3 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h3).1).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ h2)),
          Finset.disjoint_left.mpr fun u h2 h4 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h4).1).1).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ h2)),
          Finset.disjoint_left.mpr fun u h3 h4 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h4).1).2 h3⟩
      have hA0ind : C.IsIndepSet ((insert v (N2 ∪ N4) : Finset (Fin 15)) : Set (Fin 15)) := by
        intro x hx y hy hxy hAdj
        have hx' : x = v ∨ x ∈ N2 ∨ x ∈ N4 := by simpa [Finset.mem_insert, Finset.mem_union] using hx
        have hy' : y = v ∨ y ∈ N2 ∨ y ∈ N4 := by simpa [Finset.mem_insert, Finset.mem_union] using hy
        have hno_v_N2 : ∀ u ∈ N2, ¬ C.Adj v u := fun u hu hadj =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 (Finset.mem_filter.mpr ⟨hN2sub hu, hadj⟩)
        have hno_v_N4 : ∀ u ∈ N4, ¬ C.Adj v u := fun u hu => hR_no_v u (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
        have hno_N2_N4 : ∀ u ∈ N2, ∀ w ∈ N4, ¬ C.Adj u w := fun u hu w hw hadj =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1, u, hu, hadj.symm⟩)
        rcases hx' with rfl | hx2 | hx4 <;> rcases hy' with rfl | hy2 | hy4
        · exact hxy rfl
        · exact hno_v_N2 y hy2 hAdj
        · exact hno_v_N4 y hy4 hAdj
        · exact hno_v_N2 x hx2 hAdj.symm
        · exact hN2ind hx2 hy2 hxy hAdj
        · exact hno_N2_N4 x hx2 y hy4 hAdj
        · exact hno_v_N4 x hx4 hAdj.symm
        · exact hno_N2_N4 y hy2 x hx4 hAdj.symm
        · exact hN4ind hx4 hy4 hxy hAdj
      have hB0ind : C.IsIndepSet (((N1 ∪ N3) : Finset (Fin 15)) : Set (Fin 15)) := by
        intro x hx y hy hxy hAdj
        rcases Finset.mem_union.mp hx with hx1 | hx3 <;> rcases Finset.mem_union.mp hy with hy1 | hy3
        · exact hN1ind hx1 hy1 hxy hAdj
        · exact hR_no_N1 y (Finset.mem_filter.mp hy3).1 x hx1 hAdj.symm
        · exact hR_no_N1 x (Finset.mem_filter.mp hx3).1 y hy1 hAdj
        · exact hN3ind hx3 hy3 hxy hAdj
      -- Now finish the bipartition of W by cases on whether N4 is empty!
      have hWpart : insert v (N2 ∪ N4) ∪ (N1 ∪ N3) ∪ R1 = W := by
        ext u
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (((rfl | h2 | h4) | (h1 | h3)) | hr1)
          · exact hvW
          · exact hN2sub h2
          · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h4).1).1).1
          · exact hN1sub h1
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h3).1).1
          · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr1).1).1).1
        · intro huW
          by_cases h0 : u ∈ insert v (N1 ∪ N2)
          · simp only [Finset.mem_insert, Finset.mem_union] at h0
            rcases h0 with rfl | h1 | h2
            · exact Or.inl (Or.inl (Or.inl rfl))
            · exact Or.inl (Or.inr (Or.inl h1))
            · exact Or.inl (Or.inl (Or.inr (Or.inl h2)))
          · have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨huW, h0⟩
            by_cases h3 : u ∈ N3
            · exact Or.inl (Or.inr (Or.inr h3))
            · have huR0 : u ∈ R0 := Finset.mem_sdiff.mpr ⟨huR, h3⟩
              by_cases h4 : u ∈ N4
              · exact Or.inl (Or.inl (Or.inr (Or.inr h4)))
              · exact Or.inr (Finset.mem_sdiff.mpr ⟨huR0, h4⟩)
      by_cases hN4e : N4 = ∅
      · have hR1le4 : R1.card ≤ 4 := by
          have hsub : insert v N1 ⊆ W \ R1 := by
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact Finset.mem_sdiff.mpr ⟨hvW, fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1).2 (by simp)⟩
            · exact Finset.mem_sdiff.mpr ⟨hN1sub hu1, fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1).2
                (Finset.mem_insert_of_mem (Finset.mem_union_left _ hu1))⟩
          have hR1sub : R1 ⊆ W := fun u hu => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1).1
          have hc1 : 2 ≤ (insert v N1).card := by
            rw [Finset.card_insert_of_notMem hLdisj.1]; omega
          have hc2 := Finset.card_le_card hsub
          rw [card_sdiff_sub hR1sub, hW6] at hc2
          omega
        obtain ⟨P, Q, hPQ, hPQd, hPind, hQind⟩ := bipartite_of_card_le_4 C hTri R1 hR1le4
        have hR1noA0 : ∀ u ∈ R1, ∀ w ∈ insert v (N2 ∪ N4), ¬ C.Adj u w := by
          intro u hu w hw hadj
          have huR0 := (Finset.mem_sdiff.mp hu).1
          have huR := (Finset.mem_sdiff.mp huR0).1
          have huNotN3 := (Finset.mem_sdiff.mp huR0).2
          have hw' : w = v ∨ w ∈ N2 ∨ w ∈ N4 := by simpa [Finset.mem_insert, Finset.mem_union] using hw
          rcases hw' with rfl | hw2 | hw4
          · exact hR_no_v u huR hadj.symm
          · exact huNotN3 (Finset.mem_filter.mpr ⟨huR, w, hw2, hadj⟩)
          · simp [hN4e] at hw4
        have hR1noB0 : ∀ u ∈ R1, ∀ w ∈ N1 ∪ N3, ¬ C.Adj u w := by
          intro u hu w hw hadj
          have huR0 := (Finset.mem_sdiff.mp hu).1
          have huR := (Finset.mem_sdiff.mp huR0).1
          rcases Finset.mem_union.mp hw with hw1 | hw3
          · exact hR_no_N1 u huR w hw1 hadj
          · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨huR0, w, hw3, hadj⟩)
        have hPsub : P ⊆ R1 := hPQ ▸ Finset.subset_union_left
        have hQsub : Q ⊆ R1 := hPQ ▸ Finset.subset_union_right
        refine ⟨insert v (N2 ∪ N4) ∪ P, (N1 ∪ N3) ∪ Q, ?_, ?_, ?_, ?_⟩
        · rw [Finset.union_union_union_comm, hPQ, hWpart]
        · rw [Finset.disjoint_left]
          intro u hu1 hu2
          rcases Finset.mem_union.mp hu1 with hA0 | hP <;> rcases Finset.mem_union.mp hu2 with hB0 | hQ
          · have hA0' : u = v ∨ u ∈ N2 ∨ u ∈ N4 := by simpa [Finset.mem_insert, Finset.mem_union] using hA0
            rcases hA0' with rfl | h2 | h4 <;> rcases Finset.mem_union.mp hB0 with h1 | h3
            · exact hLdisj.1 h1
            · exact hLdisj.2.2.1 h3
            · exact Finset.disjoint_left.mp hLdisj.2.2.2.2.1 h1 h2
            · exact Finset.disjoint_left.mp hLdisj.2.2.2.2.2.2.2.1 h2 h3
            · exact Finset.disjoint_left.mp hLdisj.2.2.2.2.2.2.1 h1 h4
            · exact Finset.disjoint_left.mp hLdisj.2.2.2.2.2.2.2.2.2 h3 h4
          · have huR := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hQsub hQ)).1).1
            have hA0' : u = v ∨ u ∈ N2 ∨ u ∈ N4 := by simpa [Finset.mem_insert, Finset.mem_union] using hA0
            rcases hA0' with rfl | h2 | h4
            · exact (Finset.mem_sdiff.mp huR).2 (by simp)
            · exact (Finset.mem_sdiff.mp huR).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ h2))
            · simp [hN4e] at h4
          · have huR0 := (Finset.mem_sdiff.mp (hPsub hP)).1
            have huR := (Finset.mem_sdiff.mp huR0).1
            rcases Finset.mem_union.mp hB0 with h1 | h3
            · exact (Finset.mem_sdiff.mp huR).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ h1))
            · exact (Finset.mem_sdiff.mp huR0).2 h3
          · exact Finset.disjoint_left.mp hPQd hP hQ
        · intro x hx y hy hxy hadj
          rcases Finset.mem_union.mp hx with hxA | hxP <;> rcases Finset.mem_union.mp hy with hyA | hyP
          · exact hA0ind hxA hyA hxy hadj
          · exact hR1noA0 y (hPsub hyP) x hxA hadj.symm
          · exact hR1noA0 x (hPsub hxP) y hyA hadj
          · exact hPind hxP hyP hxy hadj
        · intro x hx y hy hxy hadj
          rcases Finset.mem_union.mp hx with hxB | hxQ <;> rcases Finset.mem_union.mp hy with hyB | hyQ
          · exact hB0ind hxB hyB hxy hadj
          · exact hR1noB0 y (hQsub hyQ) x hxB hadj.symm
          · exact hR1noB0 x (hQsub hxQ) y hyB hadj
          · exact hQind hxQ hyQ hxy hadj
      · -- N4 is nonempty => N3, N2, N1 all nonempty, plus v => |R1| ≤ 1, so R1 is independent and has NO edges to N1 ∪ N3!
        obtain ⟨w4, hw4⟩ := Finset.nonempty_iff_ne_empty.mpr hN4e
        obtain ⟨_, w3, hw3, _⟩ := Finset.mem_filter.mp hw4
        obtain ⟨_, w2, hw2, _⟩ := Finset.mem_filter.mp hw3
        obtain ⟨w1, hw1⟩ := Finset.nonempty_iff_ne_empty.mpr hN1e
        have hR1le1 : R1.card ≤ 1 := by
          let S5 : Finset (Fin 15) := {v, w1, w2, w3, w4}
          have hS5sub : S5 ⊆ W \ R1 := by
            intro u hu; simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨hvW, fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1).2 (by simp)⟩
            · exact Finset.mem_sdiff.mpr ⟨hN1sub hw1, fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1).2
                (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw1))⟩
            · exact Finset.mem_sdiff.mpr ⟨hN2sub hw2, fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1).2
                (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw2))⟩
            · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hw3).1).1,
                fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 hw3⟩
            · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw4).1).1).1,
                fun h => (Finset.mem_sdiff.mp h).2 hw4⟩
          have hS5card : S5.card = 5 := by
            simp only [S5]
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [show w3 ≠ w4 by rintro rfl; exact Finset.disjoint_left.mp hLdisj.2.2.2.2.2.2.2.2.2 hw3 hw4]
            · simp [show w2 ≠ w3 by rintro rfl; exact Finset.disjoint_left.mp hLdisj.2.2.2.2.2.2.2.1 hw2 hw3,
                    show w2 ≠ w4 by rintro rfl; exact Finset.disjoint_left.mp hLdisj.2.2.2.2.2.2.2.2.1 hw2 hw4]
            · simp [show w1 ≠ w2 by rintro rfl; exact Finset.disjoint_left.mp hLdisj.2.2.2.2.1 hw1 hw2,
                    show w1 ≠ w3 by rintro rfl; exact Finset.disjoint_left.mp hLdisj.2.2.2.2.2.1 hw1 hw3,
                    show w1 ≠ w4 by rintro rfl; exact Finset.disjoint_left.mp hLdisj.2.2.2.2.2.2.1 hw1 hw4]
            · simp [show v ≠ w1 by rintro rfl; exact hLdisj.1 hw1,
                    show v ≠ w2 by rintro rfl; exact hLdisj.2.1 hw2,
                    show v ≠ w3 by rintro rfl; exact hLdisj.2.2.1 hw3,
                    show v ≠ w4 by rintro rfl; exact hLdisj.2.2.2.1 hw4]
          have hR1sub : R1 ⊆ W := fun u hu => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1).1
          have hc := Finset.card_le_card hS5sub
          rw [card_sdiff_sub hR1sub, hW6, hS5card] at hc
          omega
        have hR1ind : C.IsIndepSet (R1 : Set (Fin 15)) := by
          intro x hx y hy hxy _
          have h2 : 2 ≤ R1.card := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
          omega
        have hR1noB0 : ∀ u ∈ R1, ∀ w ∈ N1 ∪ N3, ¬ C.Adj u w := by
          intro u hu w hw hadj
          have huR0 := (Finset.mem_sdiff.mp hu).1
          have huR := (Finset.mem_sdiff.mp huR0).1
          rcases Finset.mem_union.mp hw with hw1' | hw3'
          · exact hR_no_N1 u huR w hw1' hadj
          · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨huR0, w, hw3', hadj⟩)
        refine ⟨insert v (N2 ∪ N4), (N1 ∪ N3) ∪ R1, ?_, ?_, hA0ind, ?_⟩
        · rw [← Finset.union_assoc, hWpart]
        · rw [Finset.disjoint_left]
          intro u hu1 hu2
          have hA0' : u = v ∨ u ∈ N2 ∨ u ∈ N4 := by simpa [Finset.mem_insert, Finset.mem_union] using hu1
          rcases Finset.mem_union.mp hu2 with hB0 | hR1
          · rcases hA0' with rfl | h2 | h4 <;> rcases Finset.mem_union.mp hB0 with h1 | h3
            · exact hLdisj.1 h1
            · exact hLdisj.2.2.1 h3
            · exact Finset.disjoint_left.mp hLdisj.2.2.2.2.1 h1 h2
            · exact Finset.disjoint_left.mp hLdisj.2.2.2.2.2.2.2.1 h2 h3
            · exact Finset.disjoint_left.mp hLdisj.2.2.2.2.2.2.1 h1 h4
            · exact Finset.disjoint_left.mp hLdisj.2.2.2.2.2.2.2.2.2 h3 h4
          · have huR0 := (Finset.mem_sdiff.mp hR1).1
            have huR := (Finset.mem_sdiff.mp huR0).1
            rcases hA0' with rfl | h2 | h4
            · exact (Finset.mem_sdiff.mp huR).2 (by simp)
            · exact (Finset.mem_sdiff.mp huR).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ h2))
            · exact (Finset.mem_sdiff.mp hR1).2 h4
        · intro x hx y hy hxy hadj
          rcases Finset.mem_union.mp hx with hxB | hxR <;> rcases Finset.mem_union.mp hy with hyB | hyR
          · exact hB0ind hxB hyB hxy hadj
          · exact hR1noB0 y hyR x hxB hadj.symm
          · exact hR1noB0 x hxR y hyB hadj
          · exact hR1ind hxR hyR hxy hadj

/-- Core 6-vertex embedding lemma for `M2`: given `a ≁ b` and a 6-set `W ⊆ V \ ({a,b} ∪ N(a) ∪ N(b))`,
either `M2` fits, or `W` is `K_{1,5}`, `K_{2,4}`, `K_{3,3}`, or `K_{3,3} - e`. -/
private lemma fits_M2_or_bad6 (C : SimpleGraph (Fin 15)) (hTri : C.CliqueFree 3)
    {a b : Fin 15} (hab : a ≠ b) (hnoab : ¬ C.Adj a b)
    {W : Finset (Fin 15)} (hW6 : W.card = 6)
    (haW : a ∉ W) (hbW : b ∉ W)
    (hnoa : ∀ x ∈ W, ¬ C.Adj a x) (hnob : ∀ x ∈ W, ¬ C.Adj b x) :
    Fits M2 C ∨
    (∃ A B : Finset (Fin 15), A ∪ B = W ∧ Disjoint A B ∧
      C.IsIndepSet (A : Set (Fin 15)) ∧ C.IsIndepSet (B : Set (Fin 15)) ∧
      ((A.card = 1 ∧ B.card = 5 ∧ ∀ x ∈ A, ∀ y ∈ B, C.Adj x y) ∨
       (A.card = 2 ∧ B.card = 4 ∧ ∀ x ∈ A, ∀ y ∈ B, C.Adj x y) ∨
       (A.card = 3 ∧ B.card = 3 ∧
         (∀ x ∈ A, 2 ≤ (B.filter (C.Adj x)).card) ∧
         (∀ y ∈ B, 2 ≤ (A.filter (C.Adj y)).card) ∧
         16 ≤ ∑ x ∈ A, (B.filter (C.Adj x)).card + ∑ y ∈ B, (A.filter (C.Adj y)).card))) := by
  have hgo : ∀ (g : Fin 6 → Fin 15), Function.Injective g → (∀ i, g i ∈ W) →
      (∀ i j : Fin 6, i < j → allowM2 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = false →
        ¬ C.Adj (g i) (g j)) → Fits M2 C := fun g hginj hgW hsub =>
    fits_M2_of_iso_pair C hab hnoab g hginj
      (fun i h => haW (h ▸ hgW i)) (fun i h => hbW (h ▸ hgW i))
      (fun i => hnoa _ (hgW i)) (fun i => hnob _ (hgW i)) hsub
  rcases fin6_bipartite_or_C5 C hTri W hW6 with ⟨A, B, hAB, hdisj, hAind, hBind⟩ | ⟨c, hcinj, hcW, hc01, hc12, hc23, hc34, hc40⟩
  · -- Bipartite case: WLOG A.card ≤ B.card
    suffices hsym : ∀ A B : Finset (Fin 15), A ∪ B = W → Disjoint A B →
        C.IsIndepSet (A : Set (Fin 15)) → C.IsIndepSet (B : Set (Fin 15)) → A.card ≤ B.card →
        Fits M2 C ∨
        (∃ A' B' : Finset (Fin 15), A' ∪ B' = W ∧ Disjoint A' B' ∧
          C.IsIndepSet (A' : Set (Fin 15)) ∧ C.IsIndepSet (B' : Set (Fin 15)) ∧
          ((A'.card = 1 ∧ B'.card = 5 ∧ ∀ x ∈ A', ∀ y ∈ B', C.Adj x y) ∨
           (A'.card = 2 ∧ B'.card = 4 ∧ ∀ x ∈ A', ∀ y ∈ B', C.Adj x y) ∨
           (A'.card = 3 ∧ B'.card = 3 ∧
             (∀ x ∈ A', 2 ≤ (B'.filter (C.Adj x)).card) ∧
             (∀ y ∈ B', 2 ≤ (A'.filter (C.Adj y)).card) ∧
             16 ≤ ∑ x ∈ A', (B'.filter (C.Adj x)).card + ∑ y ∈ B', (A'.filter (C.Adj y)).card))) by
      rcases le_total A.card B.card with hle | hle
      · exact hsym A B hAB hdisj hAind hBind hle
      · exact hsym B A (Finset.union_comm B A ▸ hAB) hdisj.symm hBind hAind hle
    intro A B hAB hdisj hAind hBind hAleB
    have hsum : A.card + B.card = 6 := by rw [← Finset.card_union_of_disjoint hdisj, hAB, hW6]
    have hcases : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
    rcases hcases with hA0 | hA1 | hA2 | hA3
    · -- A = ∅, W = B is independent
      left
      have hB6 : B.card = 6 := by omega
      let eB := (B.equivFinOfCardEq hB6).symm
      refine hgo (fun i => (eB i).val) (fun i j h => eB.injective (Subtype.ext h))
        (fun i => hAB ▸ Finset.mem_union_right _ (eB i).2) ?_
      intro i j hlt _
      exact hBind (eB i).2 (eB j).2 (fun h => hlt.ne (eB.injective (Subtype.ext h)))
    · -- A = {p}, B has size 5
      have hB5 : B.card = 5 := by omega
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hA1
      by_cases hall : ∀ y ∈ B, C.Adj p y
      · refine Or.inr ⟨A, B, hAB, hdisj, hAind, hBind, Or.inl ⟨hA1, hB5, fun x hx y hy => ?_⟩⟩
        have hxp : x = p := Finset.mem_singleton.mp (hp ▸ hx)
        exact hxp ▸ hall y hy
      · left
        push Not at hall
        obtain ⟨q0, hq0B, hno⟩ := hall
        have hB4 : (B.erase q0).card = 4 := by rw [Finset.card_erase_of_mem hq0B, hB5]
        let eB := ((B.erase q0).equivFinOfCardEq hB4).symm
        have hpB : p ∉ B := Finset.disjoint_left.mp hdisj (hp ▸ Finset.mem_singleton_self p)
        have hq0e (i : Fin 4) : (eB i).val ≠ q0 := (Finset.mem_erase.mp (eB i).2).1
        have hpe (i : Fin 4) : (eB i).val ≠ p := fun h => hpB (h ▸ Finset.mem_of_mem_erase (eB i).2)
        have hpq0 : p ≠ q0 := fun h => hpB (h ▸ hq0B)
        have hBne (i j : Fin 4) (hij : i ≠ j) : (eB i).val ≠ (eB j).val :=
          fun h => hij (eB.injective (Subtype.ext h))
        have hmemB (i : Fin 4) : (eB i).val ∈ B := Finset.mem_of_mem_erase (eB i).2
        refine fits_M2_of_iso_pair6 C hab hnoab haW hbW hnoa hnob
          (eB 0).val (eB 1).val q0 (eB 2).val p (eB 3).val ?_
          (hAB ▸ Finset.mem_union_right _ (hmemB 0)) (hAB ▸ Finset.mem_union_right _ (hmemB 1))
          (hAB ▸ Finset.mem_union_right _ hq0B) (hAB ▸ Finset.mem_union_right _ (hmemB 2))
          (hAB ▸ Finset.mem_union_left _ (hp ▸ Finset.mem_singleton_self p))
          (hAB ▸ Finset.mem_union_right _ (hmemB 3))
          (hBind (hmemB 0) (hmemB 1) (hBne 0 1 (by decide)))
          (hBind (hmemB 0) (hmemB 2) (hBne 0 2 (by decide)))
          (hBind (hmemB 0) (hmemB 3) (hBne 0 3 (by decide)))
          (hBind (hmemB 1) (hmemB 3) (hBne 1 3 (by decide)))
          (fun h => hno h.symm)
          (hBind hq0B (hmemB 3) (hq0e 3).symm)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hBne 0 1 (by decide), hq0e 0, hBne 0 2 (by decide), hpe 0, hBne 0 3 (by decide)⟩,
          ⟨hq0e 1, hBne 1 2 (by decide), hpe 1, hBne 1 3 (by decide)⟩,
          ⟨(hq0e 2).symm, hpq0.symm, (hq0e 3).symm⟩, ⟨hpe 2, hBne 2 3 (by decide)⟩, (hpe 3).symm⟩
    · -- A = {p0, p1}, B has size 4
      have hB4 : B.card = 4 := by omega
      by_cases hall : ∀ x ∈ A, ∀ y ∈ B, C.Adj x y
      · exact Or.inr ⟨A, B, hAB, hdisj, hAind, hBind, Or.inr (Or.inl ⟨hA2, hB4, hall⟩)⟩
      · left
        push Not at hall
        obtain ⟨p0, hp0A, q0, hq0B, hno⟩ := hall
        have hA1' : (A.erase p0).card = 1 := by rw [Finset.card_erase_of_mem hp0A, hA2]
        obtain ⟨p1, hp1eq⟩ := Finset.card_eq_one.mp hA1'
        have hp1A : p1 ∈ A := Finset.mem_of_mem_erase (hp1eq ▸ Finset.mem_singleton_self p1)
        have hp01 : p0 ≠ p1 := (Finset.mem_erase.mp (hp1eq ▸ Finset.mem_singleton_self p1)).1.symm
        have hB3 : (B.erase q0).card = 3 := by rw [Finset.card_erase_of_mem hq0B, hB4]
        let eB := ((B.erase q0).equivFinOfCardEq hB3).symm
        have hdisjAB (x : Fin 15) (hx : x ∈ A) (y : Fin 15) (hy : y ∈ B) : x ≠ y :=
          fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hy)
        have hq0e (i : Fin 3) : (eB i).val ≠ q0 := (Finset.mem_erase.mp (eB i).2).1
        have hBne (i j : Fin 3) (hij : i ≠ j) : (eB i).val ≠ (eB j).val :=
          fun h => hij (eB.injective (Subtype.ext h))
        have hmemB (i : Fin 3) : (eB i).val ∈ B := Finset.mem_of_mem_erase (eB i).2
        refine fits_M2_of_iso_pair6 C hab hnoab haW hbW hnoa hnob
          (eB 0).val (eB 1).val p0 (eB 2).val p1 q0 ?_
          (hAB ▸ Finset.mem_union_right _ (hmemB 0)) (hAB ▸ Finset.mem_union_right _ (hmemB 1))
          (hAB ▸ Finset.mem_union_left _ hp0A) (hAB ▸ Finset.mem_union_right _ (hmemB 2))
          (hAB ▸ Finset.mem_union_left _ hp1A) (hAB ▸ Finset.mem_union_right _ hq0B)
          (hBind (hmemB 0) (hmemB 1) (hBne 0 1 (by decide)))
          (hBind (hmemB 0) (hmemB 2) (hBne 0 2 (by decide)))
          (hBind (hmemB 0) hq0B (hq0e 0))
          (hBind (hmemB 1) hq0B (hq0e 1))
          (hAind hp0A hp1A hp01)
          hno
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hBne 0 1 (by decide), (hdisjAB _ hp0A _ (hmemB 0)).symm, hBne 0 2 (by decide),
            (hdisjAB _ hp1A _ (hmemB 0)).symm, hq0e 0⟩,
          ⟨(hdisjAB _ hp0A _ (hmemB 1)).symm, hBne 1 2 (by decide),
            (hdisjAB _ hp1A _ (hmemB 1)).symm, hq0e 1⟩,
          ⟨hdisjAB _ hp0A _ (hmemB 2), hp01, hdisjAB _ hp0A _ hq0B⟩,
          ⟨(hdisjAB _ hp1A _ (hmemB 2)).symm, hq0e 2⟩, hdisjAB _ hp1A _ hq0B⟩
    · -- A.card = 3, B.card = 3
      have hB3 : B.card = 3 := by omega
      -- Case 1: two vertex-disjoint non-edges between A and B
      by_cases h2ne : ∃ a0 ∈ A, ∃ a1 ∈ A, a0 ≠ a1 ∧ ∃ b0 ∈ B, ∃ b1 ∈ B, b0 ≠ b1 ∧
          ¬ C.Adj a0 b0 ∧ ¬ C.Adj a1 b1
      · left
        obtain ⟨a0, ha0A, a1, ha1A, ha01, b0, hb0B, b1, hb1B, hb01, hno0, hno1⟩ := h2ne
        have hA1' : ((A.erase a0).erase a1).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha01.symm, ha1A⟩),
              Finset.card_erase_of_mem ha0A, hA3]
        obtain ⟨a2, ha2eq⟩ := Finset.card_eq_one.mp hA1'
        have ha2m := ha2eq ▸ Finset.mem_singleton_self a2
        have ha2A : a2 ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha2m)
        have ha20 : a2 ≠ a0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha2m)).1
        have ha21 : a2 ≠ a1 := (Finset.mem_erase.mp ha2m).1
        have hB1' : ((B.erase b0).erase b1).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb01.symm, hb1B⟩),
              Finset.card_erase_of_mem hb0B, hB3]
        obtain ⟨b2, hb2eq⟩ := Finset.card_eq_one.mp hB1'
        have hb2m := hb2eq ▸ Finset.mem_singleton_self b2
        have hb2B : b2 ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb2m)
        have hb20 : b2 ≠ b0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb2m)).1
        have hb21 : b2 ≠ b1 := (Finset.mem_erase.mp hb2m).1
        have hdisjAB (x : Fin 15) (hx : x ∈ A) (y : Fin 15) (hy : y ∈ B) : x ≠ y :=
          fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hy)
        refine fits_M2_of_iso_pair6 C hab hnoab haW hbW hnoa hnob a0 a2 b1 b0 b2 a1 ?_
          (hAB ▸ Finset.mem_union_left _ ha0A) (hAB ▸ Finset.mem_union_left _ ha2A)
          (hAB ▸ Finset.mem_union_right _ hb1B) (hAB ▸ Finset.mem_union_right _ hb0B)
          (hAB ▸ Finset.mem_union_right _ hb2B) (hAB ▸ Finset.mem_union_left _ ha1A)
          (hAind ha0A ha2A ha20.symm) hno0 (hAind ha0A ha1A ha01)
          (hAind ha2A ha1A ha21) (hBind hb1B hb2B hb21.symm) (fun h => hno1 h.symm)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨ha20.symm, hdisjAB _ ha0A _ hb1B, hdisjAB _ ha0A _ hb0B, hdisjAB _ ha0A _ hb2B, ha01⟩,
          ⟨hdisjAB _ ha2A _ hb1B, hdisjAB _ ha2A _ hb0B, hdisjAB _ ha2A _ hb2B, ha21⟩,
          ⟨hb01.symm, hb21.symm, (hdisjAB _ ha1A _ hb1B).symm⟩,
          ⟨hb20.symm, (hdisjAB _ ha1A _ hb0B).symm⟩, (hdisjAB _ ha1A _ hb2B).symm⟩
      · -- No two vertex-disjoint non-edges: check if some vertex in A or B has ≤ 1 neighbor!
        have hlow_embed : ∀ P Q : Finset (Fin 15), P ∪ Q = W → Disjoint P Q →
            P.card = 3 → Q.card = 3 →
            C.IsIndepSet (P : Set (Fin 15)) → C.IsIndepSet (Q : Set (Fin 15)) →
            (∃ p0 ∈ P, (Q.filter (C.Adj p0)).card ≤ 1) → Fits M2 C := by
          intro P Q hPQ hPQd hP3 hQ3 hPind hQind ⟨p0, hp0P, hp0le1⟩
          have hmiss : 2 ≤ (Q.filter (fun q => ¬ C.Adj p0 q)).card := by
            have := card_filter_add_not (s := Q) (p := C.Adj p0)
            omega
          obtain ⟨q0, hq0m, q1, hq1m, hq01⟩ := Finset.one_lt_card.mp (by omega : 1 < (Q.filter (fun q => ¬ C.Adj p0 q)).card)
          have hq0Q : q0 ∈ Q := (Finset.mem_filter.mp hq0m).1
          have hq1Q : q1 ∈ Q := (Finset.mem_filter.mp hq1m).1
          have hno0 : ¬ C.Adj p0 q0 := (Finset.mem_filter.mp hq0m).2
          have hno1 : ¬ C.Adj p0 q1 := (Finset.mem_filter.mp hq1m).2
          have hQ1' : ((Q.erase q0).erase q1).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq01.symm, hq1Q⟩),
                Finset.card_erase_of_mem hq0Q, hQ3]
          obtain ⟨q2, hq2eq⟩ := Finset.card_eq_one.mp hQ1'
          have hq2m := hq2eq ▸ Finset.mem_singleton_self q2
          have hq2Q : q2 ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq2m)
          have hq20 : q2 ≠ q0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hq2m)).1
          have hq21 : q2 ≠ q1 := (Finset.mem_erase.mp hq2m).1
          have hP2' : (P.erase p0).card = 2 := by rw [Finset.card_erase_of_mem hp0P, hP3]
          obtain ⟨p1, hp1e, p2, hp2e, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < (P.erase p0).card)
          have hp1P : p1 ∈ P := Finset.mem_of_mem_erase hp1e
          have hp2P : p2 ∈ P := Finset.mem_of_mem_erase hp2e
          have hp10 : p1 ≠ p0 := (Finset.mem_erase.mp hp1e).1
          have hp20 : p2 ≠ p0 := (Finset.mem_erase.mp hp2e).1
          have hdisjPQ (x : Fin 15) (hx : x ∈ P) (y : Fin 15) (hy : y ∈ Q) : x ≠ y :=
            fun h => Finset.disjoint_left.mp hPQd hx (h ▸ hy)
          refine fits_M2_of_iso_pair6 C hab hnoab haW hbW hnoa hnob q0 q1 p1 q2 p2 p0 ?_
            (hPQ ▸ Finset.mem_union_right _ hq0Q) (hPQ ▸ Finset.mem_union_right _ hq1Q)
            (hPQ ▸ Finset.mem_union_left _ hp1P) (hPQ ▸ Finset.mem_union_right _ hq2Q)
            (hPQ ▸ Finset.mem_union_left _ hp2P) (hPQ ▸ Finset.mem_union_left _ hp0P)
            (hQind hq0Q hq1Q hq01) (hQind hq0Q hq2Q hq20.symm)
            (fun h => hno0 h.symm) (fun h => hno1 h.symm)
            (hPind hp1P hp2P hp12) (hPind hp1P hp0P hp10)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨hq01, (hdisjPQ _ hp1P _ hq0Q).symm, hq20.symm, (hdisjPQ _ hp2P _ hq0Q).symm, (hdisjPQ _ hp0P _ hq0Q).symm⟩,
            ⟨(hdisjPQ _ hp1P _ hq1Q).symm, hq21.symm, (hdisjPQ _ hp2P _ hq1Q).symm, (hdisjPQ _ hp0P _ hq1Q).symm⟩,
            ⟨hdisjPQ _ hp1P _ hq2Q, hp12, hp10⟩,
            ⟨(hdisjPQ _ hp2P _ hq2Q).symm, (hdisjPQ _ hp0P _ hq2Q).symm⟩, hp20⟩
        by_cases hlowA : ∃ x ∈ A, (B.filter (C.Adj x)).card ≤ 1
        · exact Or.inl (hlow_embed A B hAB hdisj hA3 hB3 hAind hBind hlowA)
        · by_cases hlowB : ∃ y ∈ B, (A.filter (C.Adj y)).card ≤ 1
          · exact Or.inl (hlow_embed B A (Finset.union_comm B A ▸ hAB) hdisj.symm hB3 hA3 hBind hAind hlowB)
          · push Not at hlowA hlowB h2ne
            -- Every x ∈ A has ≥ 2 neighbors in B, every y ∈ B has ≥ 2 neighbors in A, AND no 2 disjoint non-edges!
            -- So total non-edges ≤ 1! (If there are ≥ 2 non-edges, they must share an endpoint, giving deg ≤ 1, contradiction!)
            have hnon_le1 : ((A ×ˢ B).filter (fun p => ¬ C.Adj p.1 p.2)).card ≤ 1 := by
              by_contra hgt
              obtain ⟨⟨a0, b0⟩, hm0, ⟨a1, b1⟩, hm1, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < ((A ×ˢ B).filter (fun p => ¬ C.Adj p.1 p.2)).card)
              obtain ⟨hm0p, hno0⟩ := Finset.mem_filter.mp hm0
              obtain ⟨hm1p, hno1⟩ := Finset.mem_filter.mp hm1
              obtain ⟨ha0, hb0⟩ := Finset.mem_product.mp hm0p
              obtain ⟨ha1, hb1⟩ := Finset.mem_product.mp hm1p
              by_cases ha01 : a0 = a1
              · subst ha01
                have hb01 : b0 ≠ b1 := fun h => hne (by simp [h])
                have h2 : 2 ≤ (B.filter (fun y => ¬ C.Adj a0 y)).card :=
                  Finset.one_lt_card.mpr ⟨b0, Finset.mem_filter.mpr ⟨hb0, hno0⟩, b1, Finset.mem_filter.mpr ⟨hb1, hno1⟩, hb01⟩
                have hpart := card_filter_add_not (s := B) (p := C.Adj a0)
                have := hlowA a0 ha0; omega
              · by_cases hb01 : b0 = b1
                · subst hb01
                  have h2 : 2 ≤ (A.filter (fun x => ¬ C.Adj x b0)).card :=
                    Finset.one_lt_card.mpr ⟨a0, Finset.mem_filter.mpr ⟨ha0, hno0⟩, a1, Finset.mem_filter.mpr ⟨ha1, hno1⟩, ha01⟩
                  have hpart := card_filter_add_not (s := A) (p := C.Adj b0)
                  have heq : A.filter (fun x => ¬ C.Adj x b0) = A.filter (fun x => ¬ C.Adj b0 x) := by
                    ext x; simp only [Finset.mem_filter, C.adj_comm]
                  have := hlowB b0 hb0; rw [heq] at h2; omega
                · exact hno1 (h2ne a0 ha0 a1 ha1 ha01 b0 hb0 b1 hb1 hb01 hno0)
            have hE : 8 ≤ ((A ×ˢ B).filter (fun p => C.Adj p.1 p.2)).card := by
              have hpart := card_filter_add_not (s := A ×ˢ B) (p := fun p => C.Adj p.1 p.2)
              rw [Finset.card_product, hA3, hB3] at hpart
              omega
            have hsumA : ∑ x ∈ A, (B.filter (C.Adj x)).card = ((A ×ˢ B).filter (fun p => C.Adj p.1 p.2)).card := by
              rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
              refine Finset.sum_congr rfl fun x _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            have hsumB : ∑ y ∈ B, (A.filter (C.Adj y)).card = ((A ×ˢ B).filter (fun p => C.Adj p.1 p.2)).card := by
              rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
              refine Finset.sum_congr rfl fun y _ => by
                rw [Finset.card_eq_sum_ones, Finset.sum_filter]
                exact Finset.sum_congr rfl fun x _ => by simp only [C.adj_comm]
            exact Or.inr ⟨A, B, hAB, hdisj, hAind, hBind, Or.inr (Or.inr ⟨hA3, hB3,
              fun x hx => hlowA x hx, fun y hy => hlowB y hy, by omega⟩)⟩
  · -- Non-bipartite case: C_5 on c 0..c 4, plus 6th vertex c 5!
    left
    have hnoAdj : ∀ i : Fin 5, ¬ (C.Adj (c 5) (c ⟨i.val, by omega⟩) ∧
        C.Adj (c 5) (c ⟨(i.val + 1) % 5, by omega⟩)) := by
      intro i ⟨h1, h2⟩
      fin_cases i
      · exact no_tri C hTri h1 hc01 h2.symm
      · exact no_tri C hTri h1 hc12 h2.symm
      · exact no_tri C hTri h1 hc23 h2.symm
      · exact no_tri C hTri h1 hc34 h2.symm
      · exact no_tri C hTri h1 hc40 h2.symm
    have hrot : ∃ r : Fin 5, ¬ C.Adj (c 5) (c ⟨r.val, by omega⟩) ∧
        ¬ C.Adj (c 5) (c ⟨(r.val + 2) % 5, by omega⟩) ∧
        ¬ C.Adj (c 5) (c ⟨(r.val + 3) % 5, by omega⟩) := by
      by_cases h0 : C.Adj (c 5) (c 0)
      · have h1 : ¬ C.Adj (c 5) (c 1) := fun h => hnoAdj 0 ⟨h0, h⟩
        have h4 : ¬ C.Adj (c 5) (c 4) := fun h => hnoAdj 4 ⟨h, h0⟩
        by_cases h2 : C.Adj (c 5) (c 2)
        · exact ⟨1, h1, fun h => hnoAdj 2 ⟨h2, h⟩, h4⟩
        · exact ⟨4, h4, h1, h2⟩
      · by_cases h1 : C.Adj (c 5) (c 1)
        · have h2 : ¬ C.Adj (c 5) (c 2) := fun h => hnoAdj 1 ⟨h1, h⟩
          by_cases h3 : C.Adj (c 5) (c 3)
          · exact ⟨2, h2, fun h => hnoAdj 3 ⟨h3, h⟩, h0⟩
          · exact ⟨0, h0, h2, h3⟩
        · by_cases h2 : C.Adj (c 5) (c 2)
          · exact ⟨3, fun h => hnoAdj 2 ⟨h2, h⟩, h0, h1⟩
          · by_cases h3 : C.Adj (c 5) (c 3)
            · exact ⟨4, fun h => hnoAdj 3 ⟨h3, h⟩, h1, h2⟩
            · exact ⟨0, h0, h2, h3⟩
    obtain ⟨r, hr0, hr2, hr3⟩ := hrot
    let idx (k : ℕ) : Fin 6 := ⟨(r.val + k) % 5, by omega⟩
    have hadj_step (k : ℕ) : C.Adj (c (idx k)) (c (idx (k + 1))) := by
      have hmod : (r.val + k) % 5 = 0 ∨ (r.val + k) % 5 = 1 ∨ (r.val + k) % 5 = 2 ∨
          (r.val + k) % 5 = 3 ∨ (r.val + k) % 5 = 4 := by omega
      have hnext : (r.val + (k + 1)) % 5 = ((r.val + k) % 5 + 1) % 5 := by omega
      rcases hmod with h | h | h | h | h
      · simpa [idx, h, hnext] using hc01
      · simpa [idx, h, hnext] using hc12
      · simpa [idx, h, hnext] using hc23
      · simpa [idx, h, hnext] using hc34
      · simpa [idx, h, hnext] using hc40
    have hchord (k : ℕ) : ¬ C.Adj (c (idx k)) (c (idx (k + 2))) := fun h =>
      no_tri C hTri (hadj_step k) (hadj_step (k + 1)) h.symm
    have hchord3 (k : ℕ) : ¬ C.Adj (c (idx k)) (c (idx (k + 3))) := fun h => by
      have h5 : idx (k + 5) = idx k := Fin.ext (by simp [idx]; omega)
      have h34 := hadj_step (k + 3)
      have h45 := hadj_step (k + 4)
      rw [h5] at h45
      exact no_tri C hTri h h34 h45
    have hidx_ne (a b : ℕ) (ha : a < 5) (hb : b < 5) (hab : a ≠ b) : idx a ≠ idx b := by
      intro heq
      have hval : (r.val + a) % 5 = (r.val + b) % 5 := congrArg Fin.val heq
      omega
    have hidx_ne5 (a : ℕ) : idx a ≠ (5 : Fin 6) := by
      intro heq; have := congrArg Fin.val heq; simp [idx] at this; omega
    refine fits_M2_of_iso_pair6 C hab hnoab haW hbW hnoa hnob
      (c (idx 0)) (c 5) (c (idx 1)) (c (idx 2)) (c (idx 4)) (c (idx 3)) ?_
      (hcW _) (hcW _) (hcW _) (hcW _) (hcW _) (hcW _)
      (fun h => hr0 (by simpa [idx, Nat.mod_eq_of_lt r.isLt] using h.symm))
      (hchord 0) (hchord3 0) hr3 (hchord3 1) (hchord 1)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hcinj.ne (hidx_ne5 0), hcinj.ne (hidx_ne 0 1 (by omega) (by omega) (by omega)),
        hcinj.ne (hidx_ne 0 2 (by omega) (by omega) (by omega)),
        hcinj.ne (hidx_ne 0 4 (by omega) (by omega) (by omega)),
        hcinj.ne (hidx_ne 0 3 (by omega) (by omega) (by omega))⟩,
      ⟨hcinj.ne (hidx_ne5 1).symm, hcinj.ne (hidx_ne5 2).symm, hcinj.ne (hidx_ne5 4).symm, hcinj.ne (hidx_ne5 3).symm⟩,
      ⟨hcinj.ne (hidx_ne 1 2 (by omega) (by omega) (by omega)),
        hcinj.ne (hidx_ne 1 4 (by omega) (by omega) (by omega)),
        hcinj.ne (hidx_ne 1 3 (by omega) (by omega) (by omega))⟩,
      ⟨hcinj.ne (hidx_ne 2 4 (by omega) (by omega) (by omega)),
        hcinj.ne (hidx_ne 2 3 (by omega) (by omega) (by omega))⟩,
      hcinj.ne (hidx_ne 4 3 (by omega) (by omega) (by omega))⟩

/-- M2 Templates A and B on a 6-independent set `I`:
- Template A: `x ≁ y` outside `I` with `|N_I(x) ∪ N_I(y)| ≤ 4` and `|N_I(x)| ≤ 3`.
- Template B: `x ~ y` outside `I` with `|N_I(x)| ≤ 2` and `|N_I(y)| ≤ 2`.
In either case `M2` fits! -/
private lemma fits_M2_of_indep6_low2 (C : SimpleGraph (Fin 15)) (hTri : C.CliqueFree 3)
    {I : Finset (Fin 15)} (hI6 : I.card = 6) (hInd : C.IsIndepSet (I : Set (Fin 15)))
    {x y : Fin 15} (hxI : x ∉ I) (hyI : y ∉ I) (hxy : x ≠ y)
    (hx2 : (I.filter (C.Adj x)).card ≤ 2) (hy2 : (I.filter (C.Adj y)).card ≤ 2) :
    Fits M2 C := by
  let Nx := I.filter (C.Adj x)
  let Ny := I.filter (C.Adj y)
  have hNx2 : Nx.card ≤ 2 := hx2
  have hNy2 : Ny.card ≤ 2 := hy2
  have hxNotI (z : Fin 15) (hz : z ∈ I) : x ≠ z := fun h => hxI (h ▸ hz)
  have hyNotI (z : Fin 15) (hz : z ∈ I) : y ≠ z := fun h => hyI (h ▸ hz)
  by_cases hadj : C.Adj x y
  · -- Template B: x ↦ 4, y ↦ 5 (4 ~ 5 allowed in M2!), Nx ⊆ {2, 3}, Ny ⊆ {1, 6}, rest of I ↦ {0, 7}
    have hdisj : Disjoint Nx Ny := Finset.disjoint_left.mpr fun z hzx hzy =>
      no_tri C hTri hadj (Finset.mem_filter.mp hzy).2 (Finset.mem_filter.mp hzx).2.symm
    obtain ⟨Qx, hQxI, hQxc⟩ := Finset.exists_subset_card_eq (show 2 - Nx.card ≤ (I \ (Nx ∪ Ny)).card by
      rw [card_sdiff_sub (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          Finset.card_union_of_disjoint hdisj, hI6]; omega)
    let Px := Nx ∪ Qx
    have hPxI : Px ⊆ I := Finset.union_subset (Finset.filter_subset _ _) (hQxI.trans Finset.sdiff_subset)
    have hPx2 : Px.card = 2 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hQxI |>.mono_left Finset.subset_union_left), hQxc]; omega
    have hdisjPxNy : Disjoint Px Ny :=
      Finset.disjoint_union_left.mpr ⟨hdisj, Finset.disjoint_sdiff.mono_right hQxI |>.mono_left Finset.subset_union_right |>.symm⟩
    obtain ⟨Qy, hQyI, hQyc⟩ := Finset.exists_subset_card_eq (show 2 - Ny.card ≤ (I \ (Px ∪ Ny)).card by
      rw [card_sdiff_sub (Finset.union_subset hPxI (Finset.filter_subset _ _)),
          Finset.card_union_of_disjoint hdisjPxNy, hI6, hPx2]; omega)
    let Py := Ny ∪ Qy
    have hPyI : Py ⊆ I := Finset.union_subset (Finset.filter_subset _ _) (hQyI.trans Finset.sdiff_subset)
    have hPy2 : Py.card = 2 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hQyI |>.mono_left Finset.subset_union_right), hQyc]; omega
    have hdisjPxPy : Disjoint Px Py :=
      Finset.disjoint_union_right.mpr ⟨hdisjPxNy, Finset.disjoint_sdiff.mono_right hQyI |>.mono_left Finset.subset_union_left⟩
    let R := I \ (Px ∪ Py)
    have hR2 : R.card = 2 := by
      rw [card_sdiff_sub (Finset.union_subset hPxI hPyI), Finset.card_union_of_disjoint hdisjPxPy, hI6, hPx2, hPy2]
    let ePx := (Px.equivFinOfCardEq hPx2).symm
    let ePy := (Py.equivFinOfCardEq hPy2).symm
    let eR := (R.equivFinOfCardEq hR2).symm
    have hmPx (i : Fin 2) : (ePx i).val ∈ I := hPxI (ePx i).2
    have hmPy (i : Fin 2) : (ePy i).val ∈ I := hPyI (ePy i).2
    have hmR (i : Fin 2) : (eR i).val ∈ I := Finset.sdiff_subset (eR i).2
    have hno_x_Py (i : Fin 2) : ¬ C.Adj x (ePy i).val := fun h =>
      Finset.disjoint_left.mp hdisjPxPy (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmPy i, h⟩)) (ePy i).2
    have hno_x_R (i : Fin 2) : ¬ C.Adj x (eR i).val := fun h =>
      (Finset.mem_sdiff.mp (eR i).2).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmR i, h⟩)))
    have hno_y_Px (i : Fin 2) : ¬ C.Adj y (ePx i).val := fun h =>
      Finset.disjoint_left.mp hdisjPxPy (ePx i).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmPx i, h⟩))
    have hno_y_R (i : Fin 2) : ¬ C.Adj y (eR i).val := fun h =>
      (Finset.mem_sdiff.mp (eR i).2).2 (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmR i, h⟩)))
    have hPxPy_ne (i j : Fin 2) : (ePx i).val ≠ (ePy j).val := fun h =>
      Finset.disjoint_left.mp hdisjPxPy (ePx i).2 (h ▸ (ePy j).2)
    have hPxR_ne (i j : Fin 2) : (ePx i).val ≠ (eR j).val := fun h =>
      (Finset.mem_sdiff.mp (eR j).2).2 (Finset.mem_union_left _ (h ▸ (ePx i).2))
    have hPyR_ne (i j : Fin 2) : (ePy i).val ≠ (eR j).val := fun h =>
      (Finset.mem_sdiff.mp (eR j).2).2 (Finset.mem_union_right _ (h ▸ (ePy i).2))
    have hPxne : (ePx 0).val ≠ (ePx 1).val := fun h => absurd (ePx.injective (Subtype.ext h)) (by decide)
    have hPyne : (ePy 0).val ≠ (ePy 1).val := fun h => absurd (ePy.injective (Subtype.ext h)) (by decide)
    have hRne : (eR 0).val ≠ (eR 1).val := fun h => absurd (eR.injective (Subtype.ext h)) (by decide)
    let f := vec8 (eR 0).val (ePy 0).val (ePx 0).val (ePx 1).val x y (ePy 1).val (eR 1).val
    refine fits_M2_of_fun f (vec8_injective ?_) fun i j hlt hbit => ?_
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨(hPyR_ne 0 0).symm, (hPxR_ne 0 0).symm, (hPxR_ne 1 0).symm, (hxNotI _ (hmR 0)).symm, (hyNotI _ (hmR 0)).symm, (hPyR_ne 1 0).symm, hRne⟩,
        ⟨(hPxPy_ne 0 0).symm, (hPxPy_ne 1 0).symm, (hxNotI _ (hmPy 0)).symm, (hyNotI _ (hmPy 0)).symm, hPyne, hPyR_ne 0 1⟩,
        ⟨hPxne, (hxNotI _ (hmPx 0)).symm, (hyNotI _ (hmPx 0)).symm, hPxPy_ne 0 1, hPxR_ne 0 1⟩,
        ⟨(hxNotI _ (hmPx 1)).symm, (hyNotI _ (hmPx 1)).symm, hPxPy_ne 1 1, hPxR_ne 1 1⟩,
        ⟨hxy, hxNotI _ (hmPy 1), hxNotI _ (hmR 1)⟩,
        ⟨hyNotI _ (hmPy 1), hyNotI _ (hmR 1)⟩, hPyR_ne 1 1⟩
    · fin_cases i <;> fin_cases j <;>
        (try exact absurd hlt (by decide)) <;>
        (try exact absurd hbit (by decide)) <;>
        dsimp only [f, vec8]
      · exact hInd (hmR 0) (hmPy 0) (hPyR_ne 0 0).symm
      · exact hInd (hmR 0) (hmPx 0) (hPxR_ne 0 0).symm
      · exact hInd (hmR 0) (hmPx 1) (hPxR_ne 1 0).symm
      · exact fun h => hno_x_R 0 h.symm
      · exact fun h => hno_y_R 0 h.symm
      · exact hInd (hmR 0) (hmPy 1) (hPyR_ne 1 0).symm
      · exact hInd (hmR 0) (hmR 1) hRne
      · exact hInd (hmPy 0) (hmPx 0) (hPxPy_ne 0 0).symm
      · exact fun h => hno_x_Py 0 h.symm
      · exact hInd (hmPy 0) (hmPy 1) hPyne
      · exact hInd (hmPy 0) (hmR 1) (hPyR_ne 0 1)
      · exact hInd (hmPx 0) (hmPy 1) (hPxPy_ne 0 1)
      · exact hInd (hmPx 0) (hmR 1) (hPxR_ne 0 1)
      · exact fun h => hno_y_Px 1 h.symm
      · exact hInd (hmPx 1) (hmPy 1) (hPxPy_ne 1 1)
      · exact hInd (hmPx 1) (hmR 1) (hPxR_ne 1 1)
      · exact hno_x_R 1
      · exact hno_y_R 1
      · exact hInd (hmPy 1) (hmR 1) (hPyR_ne 1 1)
  · -- Template A: x ≁ y, x ↦ 3 (hits 1,2,4), y ↦ 5 (hits 1,2,4,6)!
    let U := Nx ∪ Ny
    have hUI : U ⊆ I := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hU4 : U.card ≤ 4 := (Finset.card_union_le Nx Ny).trans (by omega)
    obtain ⟨QU, hQUsub, hQUc⟩ := Finset.exists_subset_card_eq (show 4 - U.card ≤ (I \ U).card by
      rw [card_sdiff_sub hUI, hI6]; omega)
    let U4 := U ∪ QU
    have hU4I : U4 ⊆ I := Finset.union_subset hUI (hQUsub.trans Finset.sdiff_subset)
    have hU4c : U4.card = 4 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hQUsub), hQUc]; omega
    have hNxU4 : Nx ⊆ U4 := Finset.subset_union_left.trans Finset.subset_union_left
    have hNyU4 : Ny ⊆ U4 := Finset.subset_union_right.trans Finset.subset_union_left
    obtain ⟨q6, hq6m⟩ := Finset.card_pos.mp (show 0 < (U4 \ Nx).card by rw [card_sdiff_sub hNxU4, hU4c]; omega)
    have hq6U4 : q6 ∈ U4 := (Finset.mem_sdiff.mp hq6m).1
    have hq6Nx : q6 ∉ Nx := (Finset.mem_sdiff.mp hq6m).2
    let P3 := U4.erase q6
    have hP3c : P3.card = 3 := by rw [Finset.card_erase_of_mem hq6U4, hU4c]
    let R := I \ U4
    have hR2 : R.card = 2 := by rw [card_sdiff_sub hU4I, hI6, hU4c]
    let eP := (P3.equivFinOfCardEq hP3c).symm
    let eR := (R.equivFinOfCardEq hR2).symm
    have hmP (i : Fin 3) : (eP i).val ∈ I := hU4I (Finset.mem_of_mem_erase (eP i).2)
    have hmR (i : Fin 2) : (eR i).val ∈ I := Finset.sdiff_subset (eR i).2
    have hno_x_q6 : ¬ C.Adj x q6 := fun h => hq6Nx (Finset.mem_filter.mpr ⟨hU4I hq6U4, h⟩)
    have hno_x_R (i : Fin 2) : ¬ C.Adj x (eR i).val := fun h =>
      (Finset.mem_sdiff.mp (eR i).2).2 (hNxU4 (Finset.mem_filter.mpr ⟨hmR i, h⟩))
    have hno_y_R (i : Fin 2) : ¬ C.Adj y (eR i).val := fun h =>
      (Finset.mem_sdiff.mp (eR i).2).2 (hNyU4 (Finset.mem_filter.mpr ⟨hmR i, h⟩))
    have hPq6_ne (i : Fin 3) : (eP i).val ≠ q6 := (Finset.mem_erase.mp (eP i).2).1
    have hPR_ne (i : Fin 3) (j : Fin 2) : (eP i).val ≠ (eR j).val := fun h =>
      (Finset.mem_sdiff.mp (eR j).2).2 (h ▸ Finset.mem_of_mem_erase (eP i).2)
    have hq6R_ne (j : Fin 2) : q6 ≠ (eR j).val := fun h =>
      (Finset.mem_sdiff.mp (eR j).2).2 (h ▸ hq6U4)
    have hPne (i j : Fin 3) (hij : i ≠ j) : (eP i).val ≠ (eP j).val := fun h => hij (eP.injective (Subtype.ext h))
    have hRne : (eR 0).val ≠ (eR 1).val := fun h => absurd (eR.injective (Subtype.ext h)) (by decide)
    let f := vec8 (eR 0).val (eP 0).val (eP 1).val x (eP 2).val y q6 (eR 1).val
    refine fits_M2_of_fun f (vec8_injective ?_) fun i j hlt hbit => ?_
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨(hPR_ne 0 0).symm, (hPR_ne 1 0).symm, (hxNotI _ (hmR 0)).symm, (hPR_ne 2 0).symm, (hyNotI _ (hmR 0)).symm, (hq6R_ne 0).symm, hRne⟩,
        ⟨hPne 0 1 (by decide), (hxNotI _ (hmP 0)).symm, hPne 0 2 (by decide), (hyNotI _ (hmP 0)).symm, hPq6_ne 0, hPR_ne 0 1⟩,
        ⟨(hxNotI _ (hmP 1)).symm, hPne 1 2 (by decide), (hyNotI _ (hmP 1)).symm, hPq6_ne 1, hPR_ne 1 1⟩,
        ⟨hxNotI _ (hmP 2), hxy, hxNotI _ (hU4I hq6U4), hxNotI _ (hmR 1)⟩,
        ⟨(hyNotI _ (hmP 2)).symm, hPq6_ne 2, hPR_ne 2 1⟩,
        ⟨hyNotI _ (hU4I hq6U4), hyNotI _ (hmR 1)⟩, hq6R_ne 1⟩
    · fin_cases i <;> fin_cases j <;>
        (try exact absurd hlt (by decide)) <;>
        (try exact absurd hbit (by decide)) <;>
        dsimp only [f, vec8]
      · exact hInd (hmR 0) (hmP 0) (hPR_ne 0 0).symm
      · exact hInd (hmR 0) (hmP 1) (hPR_ne 1 0).symm
      · exact fun h => hno_x_R 0 h.symm
      · exact hInd (hmR 0) (hmP 2) (hPR_ne 2 0).symm
      · exact fun h => hno_y_R 0 h.symm
      · exact hInd (hmR 0) (hU4I hq6U4) (hq6R_ne 0).symm
      · exact hInd (hmR 0) (hmR 1) hRne
      · exact hInd (hmP 0) (hmP 1) (hPne 0 1 (by decide))
      · exact hInd (hmP 0) (hmP 2) (hPne 0 2 (by decide))
      · exact hInd (hmP 0) (hU4I hq6U4) (hPq6_ne 0)
      · exact hInd (hmP 0) (hmR 1) (hPR_ne 0 1)
      · exact hInd (hmP 1) (hU4I hq6U4) (hPq6_ne 1)
      · exact hInd (hmP 1) (hmR 1) (hPR_ne 1 1)
      · exact hadj
      · exact hno_x_q6
      · exact hno_x_R 1
      · exact hInd (hmP 2) (hmR 1) (hPR_ne 2 1)
      · exact hno_y_R 1
      · exact hInd (hU4I hq6U4) (hmR 1) (hq6R_ne 1)

/-- Every triangle-free graph `C` on `Fin 15` with `α(C) ≤ 6` has two non-adjacent vertices `a ≁ b`
with `|N(a) ∪ N(b)| ≤ 7` (equivalently `|V \ ({a, b} ∪ N(a) ∪ N(b))| ≥ 6`). -/
private lemma exists_nonadj_union_le_7 (C : SimpleGraph (Fin 15)) (hTri : C.CliqueFree 3)
    (hNo7 : ∀ I : Finset (Fin 15), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 15))) :
    ∃ a b : Fin 15, a ≠ b ∧ ¬ C.Adj a b ∧
      (Finset.univ.filter (fun z => C.Adj a z ∨ C.Adj b z)).card ≤ 7 := by
  have hdeg6 : ∀ v : Fin 15, (Finset.univ.filter (C.Adj v)).card ≤ 6 := by
    intro v; by_contra hgt
    obtain ⟨I, hIsub, hI7⟩ := Finset.exists_subset_card_eq (show 7 ≤ (Finset.univ.filter (C.Adj v)).card by omega)
    exact hNo7 I hI7 (indep_of_nbrs C hTri v I fun x hx => (Finset.mem_filter.mp (hIsub hx)).2)
  by_contra hnone
  push Not at hnone
  -- Case 1: ∃ v, deg(v) = 6
  by_cases h6 : ∃ v : Fin 15, (Finset.univ.filter (C.Adj v)).card = 6
  · obtain ⟨v, hv6⟩ := h6
    let I := Finset.univ.filter (C.Adj v)
    let R := (Finset.univ.erase v) \ I
    have hIind : C.IsIndepSet (I : Set (Fin 15)) :=
      indep_of_nbrs C hTri v I fun x hx => (Finset.mem_filter.mp hx).2
    have hvnotI : v ∉ I := fun h => C.loopless.irrefl v (Finset.mem_filter.mp h).2
    have hR8 : R.card = 8 := by
      rw [card_sdiff_sub (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hvnotI⟩),
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin, hv6]
    have hRdeg2 : ∀ u ∈ R, 2 ≤ (R.filter (C.Adj u)).card := by
      intro u hu
      have huv : u ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu).1).1
      have hnouv : ¬ C.Adj v u := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h8 := hnone v u huv.symm hnouv
      have hunion : Finset.univ.filter (fun z => C.Adj v z ∨ C.Adj u z) ⊆ I ∪ R.filter (C.Adj u) := by
        intro z hz
        rcases (Finset.mem_filter.mp hz).2 with hvz | huz
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz⟩)
        · by_cases hzI : z ∈ I
          · exact Finset.mem_union_left _ hzI
          · have hzv : z ≠ v := fun h => hnouv (h ▸ huz.symm)
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ _⟩, hzI⟩, huz⟩)
      have hle := (Finset.card_le_card hunion).trans (Finset.card_union_le I (R.filter (C.Adj u)))
      rw [hv6] at hle; omega
    -- For u ∈ R, m(u) = |I \ N_I(u)| = 6 - |N_I(u)| ≥ 2
    let miss (u : Fin 15) := I.filter (fun a => ¬ C.Adj u a)
    have hmiss_ge2 : ∀ u ∈ R, 2 ≤ (miss u).card := by
      intro u hu
      have hdisj : Disjoint (I.filter (C.Adj u)) (R.filter (C.Adj u)) :=
        Finset.disjoint_left.mpr fun z hzI hzR => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzR).1).2 (Finset.mem_filter.mp hzI).1
      have hsub : I.filter (C.Adj u) ∪ R.filter (C.Adj u) ⊆ Finset.univ.filter (C.Adj u) :=
        Finset.union_subset (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
          (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hle
      have h1 := hdeg6 u; have h2 := hRdeg2 u hu
      have hpart := card_filter_add_not (s := I) (p := C.Adj u)
      rw [hv6] at hpart; change _ + (miss u).card = 6 at hpart; omega
    -- Every pair {a, b} ⊆ I is missed by at most ONE u ∈ R!
    have hmiss_pair : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → (R.filter (fun u => ¬ C.Adj u a ∧ ¬ C.Adj u b)).card ≤ 1 := by
      intro a ha b hb hab
      by_contra hgt
      have hnoab : ¬ C.Adj a b := hIind ha hb hab
      have h8 := hnone a b hab hnoab
      have hsub : Finset.univ.filter (fun z => C.Adj a z ∨ C.Adj b z) ⊆
          insert v (R \ R.filter (fun u => ¬ C.Adj u a ∧ ¬ C.Adj u b)) := by
        intro z hz
        rcases (Finset.mem_filter.mp hz).2 with haz | hbz
        · by_cases hzv : z = v
          · subst hzv; exact Finset.mem_insert_self _ _
          · have hzI : z ∉ I := fun h => hIind ha h haz.ne haz
            refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ _⟩, hzI⟩, ?_⟩)
            intro h; exact (Finset.mem_filter.mp h).2.1 haz.symm
        · by_cases hzv : z = v
          · subst hzv; exact Finset.mem_insert_self _ _
          · have hzI : z ∉ I := fun h => hIind hb h hbz.ne hbz
            refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ _⟩, hzI⟩, ?_⟩)
            intro h; exact (Finset.mem_filter.mp h).2.2 hbz.symm
      have hle := Finset.card_le_card hsub
      have hle2 := hle.trans (Finset.card_insert_le _ _)
      rw [card_sdiff_sub (Finset.filter_subset _ _), hR8] at hle2
      omega
    -- Double count ordered pairs (u, (a, b)) with u ∈ R, a ≠ b ∈ I, ¬Adj u a, ¬Adj u b!
    -- On one hand ≤ ∑_{a ≠ b ∈ I} 1 = 30. On the other hand = ∑_{u ∈ R} m(u) * (m(u) - 1)!
    have hsum_le30 : ∑ u ∈ R, (miss u).card * ((miss u).card - 1) ≤ 30 := by
      let P := (I ×ˢ I).filter (fun p => p.1 ≠ p.2)
      have hP30 : P.card = 30 := by
        have hdiag : (I ×ˢ I).filter (fun p => p.1 = p.2) = I.image (fun a => (a, a)) := by
          ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨⟨hx, _⟩, hxy⟩ => ⟨x, hx, rfl, hxy⟩, fun ⟨a, ha, hx, hy⟩ => ⟨⟨hx ▸ ha, hy ▸ ha⟩, by rw [← hx, ← hy]⟩⟩
        have hpart := card_filter_add_not (s := I ×ˢ I) (p := fun p : Fin 15 × Fin 15 => p.1 = p.2)
        rw [hdiag, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_product, hv6] at hpart
        exact by simpa [P] using (show ((I ×ˢ I).filter (fun p : Fin 15 × Fin 15 => ¬ p.1 = p.2)).card = 30 by omega)
      let T := (R ×ˢ P).filter (fun q => ¬ C.Adj q.1 q.2.1 ∧ ¬ C.Adj q.1 q.2.2)
      have hT_le : T.card ≤ 30 := by
        have h1 : T.card = ∑ p ∈ P, (R.filter (fun u => ¬ C.Adj u p.1 ∧ ¬ C.Adj u p.2)).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
          refine Finset.sum_congr rfl fun p _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [h1]
        calc ∑ p ∈ P, (R.filter (fun u => ¬ C.Adj u p.1 ∧ ¬ C.Adj u p.2)).card
            ≤ ∑ _p ∈ P, 1 := Finset.sum_le_sum fun ⟨a, b⟩ hp =>
              hmiss_pair a (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
                b (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2 (Finset.mem_filter.mp hp).2
          _ = P.card := by simp
          _ = 30 := hP30
      have hT_eq : T.card = ∑ u ∈ R, (miss u).card * ((miss u).card - 1) := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hset : P.filter (fun p => ¬ C.Adj u p.1 ∧ ¬ C.Adj u p.2) =
            (miss u ×ˢ miss u).filter (fun p => p.1 ≠ p.2) := by
          ext ⟨a, b⟩; simp only [P, miss, Finset.mem_filter, Finset.mem_product]; tauto
        rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, hset]
        have hdiag : (miss u ×ˢ miss u).filter (fun p => p.1 = p.2) = (miss u).image (fun a => (a, a)) := by
          ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨⟨hx, _⟩, hxy⟩ => ⟨x, hx, rfl, hxy⟩, fun ⟨a, ha, hx, hy⟩ => ⟨⟨hx ▸ ha, hy ▸ ha⟩, by rw [← hx, ← hy]⟩⟩
        have hpart := card_filter_add_not (s := miss u ×ˢ miss u) (p := fun p : Fin 15 × Fin 15 => p.1 = p.2)
        rw [hdiag, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_product] at hpart
        have hmul : (miss u).card * ((miss u).card - 1) + (miss u).card = (miss u).card * (miss u).card := by
          rcases hn : (miss u).card with _ | k
          · simp
          · simp only [Nat.add_sub_cancel]; ring
        change _ + ((miss u ×ˢ miss u).filter (fun p : Fin 15 × Fin 15 => p.1 ≠ p.2)).card = _ at hpart
        omega
      omega
    -- On any edge u ~ w in R, N_I(u) ∩ N_I(w) = ∅ => |N_I(u)| + |N_I(w)| ≤ 6 => m(u) + m(w) ≥ 6!
    have hedge_m : ∀ u ∈ R, ∀ w ∈ R, C.Adj u w → 6 ≤ (miss u).card + (miss w).card := by
      intro u _ w _ huw
      have hdisj : Disjoint (I.filter (C.Adj u)) (I.filter (C.Adj w)) :=
        Finset.disjoint_left.mpr fun a hau haw =>
          no_tri C hTri huw (Finset.mem_filter.mp haw).2 (Finset.mem_filter.mp hau).2.symm
      have hun : (I.filter (C.Adj u)).card + (I.filter (C.Adj w)).card ≤ 6 := by
        rw [← Finset.card_union_of_disjoint hdisj, ← hv6]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have h1 := card_filter_add_not (s := I) (p := C.Adj u)
      have h2 := card_filter_add_not (s := I) (p := C.Adj w)
      rw [hv6] at h1 h2
      change _ + (miss u).card = 6 at h1
      change _ + (miss w).card = 6 at h2
      omega
    let H4 := R.filter (fun u => 4 ≤ (miss u).card)
    by_cases hH4 : 2 ≤ H4.card
    · -- ≥ 2 vertices with m ≥ 4 (contribute ≥ 12 each) + 6 others with m ≥ 2 (contribute ≥ 2 each) => ≥ 36 > 30!
      have hsum : 36 ≤ ∑ u ∈ R, (miss u).card * ((miss u).card - 1) := by
        have hsplit := Finset.sum_filter_add_sum_filter_not (s := R) (p := fun u => 4 ≤ (miss u).card)
          (f := fun u => (miss u).card * ((miss u).card - 1))
        have h1 : 12 * H4.card ≤ ∑ u ∈ H4, (miss u).card * ((miss u).card - 1) := by
          calc 12 * H4.card = ∑ _u ∈ H4, 12 := by simp [mul_comm]
            _ ≤ ∑ u ∈ H4, (miss u).card * ((miss u).card - 1) := Finset.sum_le_sum fun u hu => by
              have h4 : 4 ≤ (miss u).card := (Finset.mem_filter.mp hu).2
              show 4 * 3 ≤ _; exact Nat.mul_le_mul h4 (by omega)
        have h2 : 2 * (R.filter (fun u => ¬ 4 ≤ (miss u).card)).card ≤
            ∑ u ∈ R.filter (fun u => ¬ 4 ≤ (miss u).card), (miss u).card * ((miss u).card - 1) := by
          calc 2 * (R.filter (fun u => ¬ 4 ≤ (miss u).card)).card = ∑ _u ∈ R.filter (fun u => ¬ 4 ≤ (miss u).card), 2 := by simp [mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun u hu => by
              have h2' := hmiss_ge2 u (Finset.mem_filter.mp hu).1
              show 2 * 1 ≤ _; exact Nat.mul_le_mul h2' (by omega)
        have hcard := card_filter_add_not (s := R) (p := fun u => 4 ≤ (miss u).card)
        rw [hR8] at hcard; change H4.card + _ = 8 at hcard
        change ∑ u ∈ H4, _ + _ = _ at hsplit
        omega
      omega
    · -- H4.card ≤ 1 => no u ∈ R can have m(u) = 2 (its ≥ 2 neighbors in R would all be in H4!)
      have hge3 : ∀ u ∈ R, 3 ≤ (miss u).card := by
        intro u hu
        by_contra hlt
        have hm2 : (miss u).card = 2 := by have := hmiss_ge2 u hu; omega
        have hsub : R.filter (C.Adj u) ⊆ H4 := fun w hw => by
          obtain ⟨hwR, huw⟩ := Finset.mem_filter.mp hw
          have := hedge_m u hu w hwR huw
          exact Finset.mem_filter.mpr ⟨hwR, by omega⟩
        have h2 := hRdeg2 u hu
        have hle := Finset.card_le_card hsub
        omega
      have hsum : 48 ≤ ∑ u ∈ R, (miss u).card * ((miss u).card - 1) := by
        calc 48 = ∑ _u ∈ R, 6 := by rw [Finset.sum_const, hR8]; rfl
          _ ≤ ∑ u ∈ R, (miss u).card * ((miss u).card - 1) := Finset.sum_le_sum fun u hu => by
            have h3 := hge3 u hu; show 3 * 2 ≤ _; exact Nat.mul_le_mul h3 (by omega)
      omega
  · -- Case 2: ∀ v, deg(v) ≤ 5
    push Not at h6
    have hdeg5 : ∀ v : Fin 15, (Finset.univ.filter (C.Adj v)).card ≤ 5 := fun v => by
      have := hdeg6 v; have := h6 v; omega
    -- Since 15 * 5 = 75 is odd, there is v with deg(v) ≤ 4!
    have hex4 : ∃ v : Fin 15, (Finset.univ.filter (C.Adj v)).card ≤ 4 := by
      by_contra hall; push Not at hall
      have h5all : ∀ v : Fin 15, (Finset.univ.filter (C.Adj v)).card = 5 := fun v => by
        have := hdeg5 v; have := hall v; omega
      have hsum : ∑ v : Fin 15, C.degree v = 75 := by
        have : ∀ v : Fin 15, C.degree v = 5 := fun v => by
          rw [SimpleGraph.degree]; convert h5all v using 2; ext u; simp
        simp [this]
      have hhand := C.sum_degrees_eq_twice_card_edges
      omega
    obtain ⟨v, hv4⟩ := hex4
    let Nv := Finset.univ.filter (C.Adj v)
    let M := (Finset.univ.erase v) \ Nv
    have hvnotNv : v ∉ Nv := fun h => C.loopless.irrefl v (Finset.mem_filter.mp h).2
    have hMcard : M.card = 14 - Nv.card := by
      rw [card_sdiff_sub (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hvnotNv⟩),
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    have hMdeg : ∀ u ∈ M, 8 - Nv.card ≤ (M.filter (C.Adj u)).card := by
      intro u hu
      have huv : u ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu).1).1
      have hnouv : ¬ C.Adj v u := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h8 := hnone v u huv.symm hnouv
      have hunion : Finset.univ.filter (fun z => C.Adj v z ∨ C.Adj u z) ⊆ Nv ∪ M.filter (C.Adj u) := by
        intro z hz
        rcases (Finset.mem_filter.mp hz).2 with hvz | huz
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz⟩)
        · by_cases hzNv : z ∈ Nv
          · exact Finset.mem_union_left _ hzNv
          · have hzv : z ≠ v := fun h => hnouv (h ▸ huz.symm)
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ _⟩, hzNv⟩, huz⟩)
      have hle := (Finset.card_le_card hunion).trans (Finset.card_union_le Nv (M.filter (C.Adj u)))
      omega
    have hMdeg_le5 : ∀ u ∈ M, (M.filter (C.Adj u)).card ≤ 5 := fun u _ =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hdeg5 u)
    have hNv4 : Nv.card ≤ 4 := hv4
    have hNv_cases : Nv.card ≤ 2 ∨ Nv.card = 3 ∨ Nv.card = 4 := by omega
    rcases hNv_cases with hle2 | h3 | h4
    · obtain ⟨u, huM⟩ := Finset.card_pos.mp (show 0 < M.card by omega)
      have := hMdeg u huM; have := hMdeg_le5 u huM; omega
    · -- Nv.card = 3, M.card = 11, every u ∈ M has deg_M(u) = 5 -> 11 * 5 = 55 odd!
      have hM5 : ∀ u ∈ M, (M.filter (C.Adj u)).card = 5 := fun u hu => by
        have := hMdeg u hu; have := hMdeg_le5 u hu; omega
      have heven := sum_deg_even C M
      have hsum : ∑ u ∈ M, (M.filter (C.Adj u)).card = 55 := by
        rw [Finset.sum_congr rfl hM5, Finset.sum_const, hMcard, h3]; rfl
      rw [hsum] at heven; exact absurd heven (by decide)
    · -- Nv.card = 4, M.card = 10, every u ∈ M has deg_M(u) ∈ {4, 5}!
      have hM10 : M.card = 10 := by omega
      have hMge4 : ∀ u ∈ M, 4 ≤ (M.filter (C.Adj u)).card := fun u hu => by have := hMdeg u hu; omega
      -- Pick a ∈ M maximizing deg_M(a) (either 5 or 4)!
      obtain ⟨a, haM, hamax⟩ := Finset.exists_max_image M (fun u => (M.filter (C.Adj u)).card)
        (Finset.card_pos.mp (by omega))
      let Na := M.filter (C.Adj a)
      let K := (M.erase a) \ Na
      have haNotNa : a ∉ Na := fun h => C.loopless.irrefl a (Finset.mem_filter.mp h).2
      have hKcard : K.card = 9 - Na.card := by
        rw [card_sdiff_sub (Finset.subset_erase.mpr ⟨Finset.filter_subset _ _, haNotNa⟩),
            Finset.card_erase_of_mem haM, hM10]
      -- Double count edges between Na and K: each x ∈ Na has deg_M(x) ≥ 4, adj to a, and NO edges inside Na (TF!),
      -- so ≥ 3 edges to K!
      have hsumK : 3 * Na.card ≤ ∑ w ∈ K, (Na.filter (C.Adj w)).card := by
        rw [← sum_filter_adj_comm C Na K]
        calc 3 * Na.card = ∑ _x ∈ Na, 3 := by simp [mul_comm]
          _ ≤ ∑ x ∈ Na, (K.filter (C.Adj x)).card := Finset.sum_le_sum fun x hx => by
            have hxM : x ∈ M := (Finset.mem_filter.mp hx).1
            have hax : C.Adj a x := (Finset.mem_filter.mp hx).2
            have hsub : M.filter (C.Adj x) ⊆ insert a (K.filter (C.Adj x)) := by
              intro y hy
              obtain ⟨hyM, hxy⟩ := Finset.mem_filter.mp hy
              by_cases hya : y = a
              · subst hya; exact Finset.mem_insert_self _ _
              · have hyNa : y ∉ Na := fun h => no_tri C hTri hax hxy (Finset.mem_filter.mp h).2.symm
                exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hya, hyM⟩, hyNa⟩, hxy⟩)
            have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
            have := hMge4 x hxM; omega
      -- Now split on Na.card = 5 vs Na.card = 4!
      have hNa45 : Na.card = 4 ∨ Na.card = 5 := by
        have h1 : 4 ≤ Na.card := hMge4 a haM
        have h2 : Na.card ≤ 5 := hMdeg_le5 a haM
        omega
      rcases hNa45 with hNa4 | hNa5
      · -- Na.card = 4, K.card = 5, sum ≥ 12 => ∃ w ∈ K with |Na ∩ N(w)| ≥ 3!
        have hK5 : K.card = 5 := by omega
        have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨w, hwK, hwmax⟩ := Finset.exists_max_image K (fun w => (Na.filter (C.Adj w)).card) hKne
        have hw3 : 3 ≤ (Na.filter (C.Adj w)).card := by
          have hle : ∑ y ∈ K, (Na.filter (C.Adj y)).card ≤ 5 * (Na.filter (C.Adj w)).card := by
            calc ∑ y ∈ K, (Na.filter (C.Adj y)).card ≤ ∑ _y ∈ K, (Na.filter (C.Adj w)).card :=
                  Finset.sum_le_sum fun y hy => hwmax y hy
              _ = 5 * (Na.filter (C.Adj w)).card := by rw [Finset.sum_const, hK5, smul_eq_mul]
          omega
        have hwM : w ∈ M := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hwK).1
        have hwa : w ≠ a := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hwK).1).1
        have hnoaw : ¬ C.Adj a w := fun h => (Finset.mem_sdiff.mp hwK).2 (Finset.mem_filter.mpr ⟨hwM, h⟩)
        have h8 := hnone a w hwa.symm hnoaw
        have hcap : 3 ≤ (Finset.univ.filter (C.Adj a) ∩ Finset.univ.filter (C.Adj w)).card :=
          hw3.trans (Finset.card_le_card fun z hz => by
            obtain ⟨hzNa, hwz⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hzNa).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwz⟩⟩)
        have hun : (Finset.univ.filter (fun z => C.Adj a z ∨ C.Adj w z)).card +
            (Finset.univ.filter (C.Adj a) ∩ Finset.univ.filter (C.Adj w)).card =
            (Finset.univ.filter (C.Adj a)).card + (Finset.univ.filter (C.Adj w)).card := by
          have heq : Finset.univ.filter (fun z => C.Adj a z ∨ C.Adj w z) =
              Finset.univ.filter (C.Adj a) ∪ Finset.univ.filter (C.Adj w) := by ext z; simp
          rw [heq]; exact Finset.card_union_add_card_inter _ _
        have ha5 := hdeg5 a; have hw5 := hdeg5 w
        omega
      · -- Na.card = 5, K.card = 4, sum ≥ 15 => ∃ w ∈ K with |Na ∩ N(w)| ≥ 4!
        have hK4 : K.card = 4 := by omega
        have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨w, hwK, hwmax⟩ := Finset.exists_max_image K (fun w => (Na.filter (C.Adj w)).card) hKne
        have hw4 : 4 ≤ (Na.filter (C.Adj w)).card := by
          have hle : ∑ y ∈ K, (Na.filter (C.Adj y)).card ≤ 4 * (Na.filter (C.Adj w)).card := by
            calc ∑ y ∈ K, (Na.filter (C.Adj y)).card ≤ ∑ _y ∈ K, (Na.filter (C.Adj w)).card :=
                  Finset.sum_le_sum fun y hy => hwmax y hy
              _ = 4 * (Na.filter (C.Adj w)).card := by rw [Finset.sum_const, hK4, smul_eq_mul]
          omega
        have hwM : w ∈ M := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hwK).1
        have hwa : w ≠ a := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hwK).1).1
        have hnoaw : ¬ C.Adj a w := fun h => (Finset.mem_sdiff.mp hwK).2 (Finset.mem_filter.mpr ⟨hwM, h⟩)
        have h8 := hnone a w hwa.symm hnoaw
        have hcap : 4 ≤ (Finset.univ.filter (C.Adj a) ∩ Finset.univ.filter (C.Adj w)).card :=
          hw4.trans (Finset.card_le_card fun z hz => by
            obtain ⟨hzNa, hwz⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hzNa).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwz⟩⟩)
        have hun : (Finset.univ.filter (fun z => C.Adj a z ∨ C.Adj w z)).card +
            (Finset.univ.filter (C.Adj a) ∩ Finset.univ.filter (C.Adj w)).card =
            (Finset.univ.filter (C.Adj a)).card + (Finset.univ.filter (C.Adj w)).card := by
          have heq : Finset.univ.filter (fun z => C.Adj a z ∨ C.Adj w z) =
              Finset.univ.filter (C.Adj a) ∪ Finset.univ.filter (C.Adj w) := by ext z; simp
          rw [heq]; exact Finset.card_union_add_card_inter _ _
        have ha5 := hdeg5 a; have hw5 := hdeg5 w
        omega

/-- Helper: if `a ≁ b` and `W = V \ ({a,b} ∪ N(a) ∪ N(b))` contains a complete bipartite `K_{2,4}`,
and `C` has no 7-independent set, then `M2` fits. -/
private lemma fits_M2_of_K24 (C : SimpleGraph (Fin 15)) (hTri : C.CliqueFree 3)
    (h7 : ∀ I : Finset (Fin 15), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 15)))
    {a b : Fin 15} (hab : a ≠ b) (hnoab : ¬ C.Adj a b)
    {X Y : Finset (Fin 15)} (hXYd : Disjoint X Y) (hX2 : X.card = 2) (hY4 : Y.card = 4)
    (hXind : C.IsIndepSet (X : Set (Fin 15))) (hYind : C.IsIndepSet (Y : Set (Fin 15)))
    (hcomp : ∀ x ∈ X, ∀ y ∈ Y, C.Adj x y)
    (hXiso : ∀ x ∈ X, x ≠ a ∧ x ≠ b ∧ ¬ C.Adj a x ∧ ¬ C.Adj b x)
    (hYiso : ∀ y ∈ Y, y ≠ a ∧ y ≠ b ∧ ¬ C.Adj a y ∧ ¬ C.Adj b y) :
    Fits M2 C := by
  let W := Finset.univ.filter (fun z => z ≠ a ∧ z ≠ b ∧ ¬ C.Adj a z ∧ ¬ C.Adj b z)
  have hhaW : ∀ z ∈ W, z ≠ a ∧ z ≠ b ∧ ¬ C.Adj a z ∧ ¬ C.Adj b z := fun z hz => (Finset.mem_filter.mp hz).2
  have hXW : X ⊆ W := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXiso x hx⟩
  have hYW : Y ⊆ W := fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYiso y hy⟩
  have haY : a ∉ Y := fun h => (hYiso a h).1 rfl
  have hbY : b ∉ Y := fun h => (hYiso b h).2.1 rfl
  let I := insert a (insert b Y)
  have hI6 : I.card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hbY, hY4]
    simp [hab, haY]
  have hIind : C.IsIndepSet (I : Set (Fin 15)) := by
    intro u hu v hv huv hadj
    simp only [I, Finset.mem_coe, Finset.mem_insert] at hu hv
    rcases hu with rfl | rfl | huY <;> rcases hv with rfl | rfl | hvY
    · exact huv rfl
    · exact hnoab hadj
    · exact (hYiso v hvY).2.2.1 hadj
    · exact hnoab hadj.symm
    · exact huv rfl
    · exact (hYiso v hvY).2.2.2 hadj
    · exact (hYiso u huY).2.2.1 hadj.symm
    · exact (hYiso u huY).2.2.2 hadj.symm
    · exact hYind huY hvY huv hadj
  obtain ⟨x1, hx1X, x2, hx2X, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
  have hx12no : ¬ C.Adj x1 x2 := hXind hx1X hx2X hx12
  let S := Finset.univ.filter (fun s => C.Adj a s ∨ C.Adj b s)
  let NS := S.filter (fun s => C.Adj x1 s ∨ C.Adj x2 s)
  have hNS_low : ∀ s ∈ NS, (I.filter (C.Adj s)).card ≤ 2 := by
    intro s hs
    have hsub : I.filter (C.Adj s) ⊆ {a, b} := by
      intro z hz
      obtain ⟨hzI, hsz⟩ := Finset.mem_filter.mp hz
      simp only [I, Finset.mem_insert] at hzI
      rcases hzI with rfl | rfl | hzY
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exfalso
        rcases (Finset.mem_filter.mp hs).2 with hs1 | hs2
        · exact no_tri C hTri hs1 hsz (hcomp x1 hx1X z hzY).symm
        · exact no_tri C hTri hs2 hsz (hcomp x2 hx2X z hzY).symm
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hNS_notI : ∀ s ∈ NS, s ∉ I := by
    intro s hs hsI
    have hsS := (Finset.mem_filter.mp hs).1
    simp only [I, Finset.mem_insert] at hsI
    rcases hsI with rfl | rfl | hsY
    · rcases (Finset.mem_filter.mp hsS).2 with h | h
      · exact C.loopless.irrefl _ h
      · exact hnoab h.symm
    · rcases (Finset.mem_filter.mp hsS).2 with h | h
      · exact hnoab h
      · exact C.loopless.irrefl _ h
    · rcases (Finset.mem_filter.mp hsS).2 with h | h
      · exact (hYiso s hsY).2.2.1 h
      · exact (hYiso s hsY).2.2.2 h
  by_cases hNS2 : 2 ≤ NS.card
  · obtain ⟨s1, hs1, s2, hs2, hs12⟩ := Finset.one_lt_card.mp (by omega : 1 < NS.card)
    exact fits_M2_of_indep6_low2 C hTri hI6 hIind (hNS_notI s1 hs1) (hNS_notI s2 hs2) hs12
      (hNS_low s1 hs1) (hNS_low s2 hs2)
  · have hno_Wrem : ∀ z ∈ W, z ∉ X → z ∉ Y → ¬ C.Adj x1 z ∧ ¬ C.Adj x2 z := by
      intro z hzW hzX hzY
      constructor <;> intro hadj
      · refine h7 (insert z I) (by rw [Finset.card_insert_of_notMem, hI6]; simp [I, (hhaW z hzW).1, (hhaW z hzW).2.1, hzY]) ?_
        intro u hu v hv huv h
        simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
        rcases hu with rfl | huI <;> rcases hv with rfl | hvI
        · exact huv rfl
        · simp only [I, Finset.mem_insert] at hvI
          rcases hvI with rfl | rfl | hvY
          · exact (hhaW _ hzW).2.2.1 h.symm
          · exact (hhaW _ hzW).2.2.2 h.symm
          · exact no_tri C hTri hadj h (hcomp x1 hx1X v hvY).symm
        · simp only [I, Finset.mem_insert] at huI
          rcases huI with rfl | rfl | huY
          · exact (hhaW _ hzW).2.2.1 h
          · exact (hhaW _ hzW).2.2.2 h
          · exact no_tri C hTri hadj h.symm (hcomp x1 hx1X u huY).symm
        · exact hIind huI hvI huv h
      · refine h7 (insert z I) (by rw [Finset.card_insert_of_notMem, hI6]; simp [I, (hhaW z hzW).1, (hhaW z hzW).2.1, hzY]) ?_
        intro u hu v hv huv h
        simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
        rcases hu with rfl | huI <;> rcases hv with rfl | hvI
        · exact huv rfl
        · simp only [I, Finset.mem_insert] at hvI
          rcases hvI with rfl | rfl | hvY
          · exact (hhaW _ hzW).2.2.1 h.symm
          · exact (hhaW _ hzW).2.2.2 h.symm
          · exact no_tri C hTri hadj h (hcomp x2 hx2X v hvY).symm
        · simp only [I, Finset.mem_insert] at huI
          rcases huI with rfl | rfl | huY
          · exact (hhaW _ hzW).2.2.1 h
          · exact (hhaW _ hzW).2.2.2 h
          · exact no_tri C hTri hadj h.symm (hcomp x2 hx2X u huY).symm
        · exact hIind huI hvI huv h
    let W' := Finset.univ.filter (fun z => z ≠ x1 ∧ z ≠ x2 ∧ ¬ C.Adj x1 z ∧ ¬ C.Adj x2 z)
    have hW'sub : ∀ z ∈ W', z ≠ x1 ∧ z ≠ x2 ∧ ¬ C.Adj x1 z ∧ ¬ C.Adj x2 z := fun z hz => (Finset.mem_filter.mp hz).2
    have hN12sub : Finset.univ.filter (fun z => C.Adj x1 z ∨ C.Adj x2 z) ⊆ Y ∪ NS := by
      intro z hz
      have h12 := (Finset.mem_filter.mp hz).2
      by_cases hzY : z ∈ Y
      · exact Finset.mem_union_left _ hzY
      · by_cases hzS : z ∈ S
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzS, h12⟩)
        · exfalso
          have hza : z ≠ a := by rintro rfl; rcases h12 with h | h; exact (hXiso x1 hx1X).2.2.1 h.symm; exact (hXiso x2 hx2X).2.2.1 h.symm
          have hzb : z ≠ b := by rintro rfl; rcases h12 with h | h; exact (hXiso x1 hx1X).2.2.2 h.symm; exact (hXiso x2 hx2X).2.2.2 h.symm
          have hzW : z ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hza, hzb,
            fun h => hzS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩),
            fun h => hzS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)⟩
          have hzX : z ∉ X := fun h => by
            rcases h12 with h1 | h2
            · exact hXind hx1X h h1.ne h1
            · exact hXind hx2X h h2.ne h2
          rcases h12 with h1 | h2
          · exact (hno_Wrem z hzW hzX hzY).1 h1
          · exact (hno_Wrem z hzW hzX hzY).2 h2
    have hW'8 : 8 ≤ W'.card := by
      have hle := (Finset.card_le_card hN12sub).trans (Finset.card_union_le Y NS)
      have hpart : W'.card + (Finset.univ.filter (fun z => z = x1 ∨ z = x2 ∨ C.Adj x1 z ∨ C.Adj x2 z)).card = 15 := by
        have h1 := card_filter_add_not (s := (Finset.univ : Finset (Fin 15)))
          (p := fun z => z ≠ x1 ∧ z ≠ x2 ∧ ¬ C.Adj x1 z ∧ ¬ C.Adj x2 z)
        rw [Finset.card_univ, Fintype.card_fin] at h1
        have heq : Finset.univ.filter (fun z => z = x1 ∨ z = x2 ∨ C.Adj x1 z ∨ C.Adj x2 z) =
            Finset.univ.filter (fun z => ¬ (z ≠ x1 ∧ z ≠ x2 ∧ ¬ C.Adj x1 z ∧ ¬ C.Adj x2 z)) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [heq]; exact h1
      have hle2 : (Finset.univ.filter (fun z => z = x1 ∨ z = x2 ∨ C.Adj x1 z ∨ C.Adj x2 z)).card ≤
          2 + (Finset.univ.filter (fun z => C.Adj x1 z ∨ C.Adj x2 z)).card := by
        have hsub2 : Finset.univ.filter (fun z => z = x1 ∨ z = x2 ∨ C.Adj x1 z ∨ C.Adj x2 z) ⊆
            {x1, x2} ∪ Finset.univ.filter (fun z => C.Adj x1 z ∨ C.Adj x2 z) := by
          intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
        exact (Finset.card_le_card hsub2).trans ((Finset.card_union_le _ _).trans (by
          have := Finset.card_le_two (a := x1) (b := x2); omega))
      omega
    have haW' : a ∈ W' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hXiso x1 hx1X).1.symm,
      (hXiso x2 hx2X).1.symm, fun h => (hXiso x1 hx1X).2.2.1 h.symm, fun h => (hXiso x2 hx2X).2.2.1 h.symm⟩
    have hbW' : b ∈ W' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hXiso x1 hx1X).2.1.symm,
      (hXiso x2 hx2X).2.1.symm, fun h => (hXiso x1 hx1X).2.2.2 h.symm, fun h => (hXiso x2 hx2X).2.2.2 h.symm⟩
    obtain ⟨U6, hU6sub, hU6c⟩ := Finset.exists_subset_card_eq (show 6 ≤ ((W'.erase a).erase b).card by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbW'⟩),
          Finset.card_erase_of_mem haW']; omega)
    let U8 := insert a (insert b U6)
    have hU8sub : U8 ⊆ W' := by
      intro z hz; simp only [U8, Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz6
      · exact haW'
      · exact hbW'
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hU6sub hz6))
    have hU8c : U8.card = 8 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, hU6c]
      · exact fun h => (Finset.mem_erase.mp (hU6sub h)).1 rfl
      · simp only [Finset.mem_insert, not_or]
        exact ⟨hab, fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hU6sub h))).1 rfl⟩
    by_cases hgood : ∃ T ⊆ U8, T.card = 6 ∧ ¬ (∃ P Q : Finset (Fin 15), P ∪ Q = T ∧ Disjoint P Q ∧
        C.IsIndepSet (P : Set (Fin 15)) ∧ C.IsIndepSet (Q : Set (Fin 15)) ∧
        ((P.card = 1 ∧ Q.card = 5 ∧ ∀ x ∈ P, ∀ y ∈ Q, C.Adj x y) ∨
         (P.card = 2 ∧ Q.card = 4 ∧ ∀ x ∈ P, ∀ y ∈ Q, C.Adj x y) ∨
         (P.card = 3 ∧ Q.card = 3 ∧
           (∀ x ∈ P, 2 ≤ (Q.filter (C.Adj x)).card) ∧
           (∀ y ∈ Q, 2 ≤ (P.filter (C.Adj y)).card) ∧
           16 ≤ ∑ x ∈ P, (Q.filter (C.Adj x)).card + ∑ y ∈ Q, (P.filter (C.Adj y)).card)))
    · obtain ⟨T, hTU8, hT6, hTnot⟩ := hgood
      have hTW' := hTU8.trans hU8sub
      rcases fits_M2_or_bad6 C hTri hx12 hx12no hT6 (fun h => (hW'sub x1 (hTW' h)).1 rfl)
        (fun h => (hW'sub x2 (hTW' h)).2.1 rfl) (fun z hz => (hW'sub z (hTW' hz)).2.2.1)
        (fun z hz => (hW'sub z (hTW' hz)).2.2.2) with hfit | hbad'
      · exact hfit
      · exact absurd hbad' hTnot
    · push Not at hgood
      have hno5U8 : ∀ J ⊆ U8, J.card = 5 → ¬ C.IsIndepSet (J : Set (Fin 15)) := by
        intro J hJU8 hJ5 hJind
        have hx1J : x1 ∉ J := fun h => (hW'sub x1 (hU8sub (hJU8 h))).1 rfl
        have hx2J : x2 ∉ J := fun h => (hW'sub x2 (hU8sub (hJU8 h))).2.1 rfl
        refine h7 (insert x1 (insert x2 J)) ?_ ?_
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hx2J, hJ5]; simp [hx12, hx1J]
        · intro u hu v hv huv hadj
          simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
          rcases hu with rfl | rfl | huJ <;> rcases hv with rfl | rfl | hvJ
          · exact huv rfl
          · exact hx12no hadj
          · exact (hW'sub v (hU8sub (hJU8 hvJ))).2.2.1 hadj
          · exact hx12no hadj.symm
          · exact huv rfl
          · exact (hW'sub v (hU8sub (hJU8 hvJ))).2.2.2 hadj
          · exact (hW'sub u (hU8sub (hJU8 huJ))).2.2.1 hadj.symm
          · exact (hW'sub u (hU8sub (hJU8 huJ))).2.2.2 hadj.symm
          · exact hJind huJ hvJ huv hadj
      have hU8deg4 : ∀ u ∈ U8, 4 ≤ (U8.filter (C.Adj u)).card := by
        intro u hu; by_contra hlt
        have hnon : 4 ≤ ((U8.erase u).filter (fun z => ¬ C.Adj u z)).card := by
          have hpart := card_filter_add_not (s := U8.erase u) (p := C.Adj u)
          have heq : (U8.erase u).filter (C.Adj u) = U8.filter (C.Adj u) := by
            ext z; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun h' => C.loopless.irrefl u (h' ▸ h.2), h.1⟩, h.2⟩⟩
          rw [heq, Finset.card_erase_of_mem hu, hU8c] at hpart; omega
        obtain ⟨N4, hN4sub, hN4c⟩ := Finset.exists_subset_card_eq hnon
        obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (show 0 < ((U8.erase u) \ N4).card by
          rw [card_sdiff_sub (hN4sub.trans (Finset.filter_subset _ _)), Finset.card_erase_of_mem hu, hU8c, hN4c]; omega)
        let T := insert u (insert z0 N4)
        have hTsub : T ⊆ U8 := by
          intro z hz; simp only [T, Finset.mem_insert] at hz
          rcases hz with rfl | rfl | hz4
          · exact hu
          · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hz0).1
          · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hN4sub hz4)).1
        have hT6 : T.card = 6 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hz0).2, hN4c]
          simp only [Finset.mem_insert, not_or]
          exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hz0).1).1.symm,
            fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hN4sub h)).1).1 rfl⟩
        have huT_le1 : (T.filter (C.Adj u)).card ≤ 1 := by
          have hsub : T.filter (C.Adj u) ⊆ {z0} := by
            intro z hz; obtain ⟨hzT, huz⟩ := Finset.mem_filter.mp hz
            simp only [T, Finset.mem_insert] at hzT
            rcases hzT with rfl | rfl | hz4
            · exact absurd huz (C.loopless.irrefl _)
            · exact Finset.mem_singleton_self _
            · exact absurd huz (Finset.mem_filter.mp (hN4sub hz4)).2
          exact (Finset.card_le_card hsub).trans (by simp)
        obtain ⟨P, Q, hPQ, _, _, hQind, hbad⟩ := hgood T hTsub hT6
        rcases hbad with ⟨_, hQ5, _⟩ | ⟨hP2, hQ4, hcomp'⟩ | ⟨_, _, hPA, hQB, _⟩
        · exact hno5U8 Q ((hPQ ▸ Finset.subset_union_right).trans hTsub) hQ5 hQind
        · have huPQ : u ∈ P ∪ Q := hPQ.symm ▸ Finset.mem_insert_self u _
          rcases Finset.mem_union.mp huPQ with huP | huQ
          · have := Finset.card_le_card (show Q ⊆ T.filter (C.Adj u) from fun y hy => Finset.mem_filter.mpr ⟨hPQ ▸ Finset.mem_union_right _ hy, hcomp' u huP y hy⟩); omega
          · have := Finset.card_le_card (show P ⊆ T.filter (C.Adj u) from fun x hx => Finset.mem_filter.mpr ⟨hPQ ▸ Finset.mem_union_left _ hx, (hcomp' x hx u huQ).symm⟩); omega
        · have huPQ : u ∈ P ∪ Q := hPQ.symm ▸ Finset.mem_insert_self u _
          rcases Finset.mem_union.mp huPQ with huP | huQ
          · have := hPA u huP; have := Finset.card_le_card (Finset.filter_subset_filter (C.Adj u) (hPQ ▸ Finset.subset_union_right)); omega
          · have := hQB u huQ; have := Finset.card_le_card (Finset.filter_subset_filter (C.Adj u) (hPQ ▸ Finset.subset_union_left)); omega
      have hU8deg_eq4 : ∀ u ∈ U8, (U8.filter (C.Adj u)).card = 4 := by
        intro u hu; have hge := hU8deg4 u hu; by_contra hne
        obtain ⟨J, hJsub, hJ5⟩ := Finset.exists_subset_card_eq (show 5 ≤ (U8.filter (C.Adj u)).card by omega)
        exact hno5U8 J (hJsub.trans (Finset.filter_subset _ _)) hJ5
          (indep_of_nbrs C hTri u J fun z hz => (Finset.mem_filter.mp (hJsub hz)).2)
      let Q := U8.filter (C.Adj a)
      let P := U8 \ Q
      have hQ4 : Q.card = 4 := hU8deg_eq4 a (Finset.mem_insert_self a _)
      have hP4 : P.card = 4 := by rw [card_sdiff_sub (Finset.filter_subset _ _), hU8c, hQ4]
      have hQind : C.IsIndepSet (Q : Set (Fin 15)) := indep_of_nbrs C hTri a Q fun z hz => (Finset.mem_filter.mp hz).2
      have hPQcomp : ∀ p ∈ P, ∀ q ∈ Q, C.Adj p q := by
        intro p hp q hq
        have hsub : U8.filter (C.Adj q) ⊆ P := fun z hz => by
          obtain ⟨hzU, hqz⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_sdiff.mpr ⟨hzU, fun h => hQind hq h hqz.ne hqz⟩
        have heq : U8.filter (C.Adj q) = P := Finset.eq_of_subset_of_card_le hsub (by rw [hP4, hU8deg_eq4 q (Finset.mem_filter.mp hq).1])
        exact (Finset.mem_filter.mp (heq ▸ hp)).2.symm
      obtain ⟨q0, hq0Q⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
      have hPind : C.IsIndepSet (P : Set (Fin 15)) := indep_of_nbrs C hTri q0 P fun p hp => (hPQcomp p hp q0 hq0Q).symm
      have haP : a ∈ P := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self a _, fun h => C.loopless.irrefl a (Finset.mem_filter.mp h).2⟩
      have hbP : b ∈ P := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self b _), fun h => hnoab (Finset.mem_filter.mp h).2⟩
      obtain ⟨p3, hp3m⟩ := Finset.card_pos.mp (show 0 < ((P.erase a).erase b).card by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbP⟩), Finset.card_erase_of_mem haP, hP4]; omega)
      have hp3P : p3 ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp3m)
      have hp3a : p3 ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp3m)).1
      have hp3b : p3 ≠ b := (Finset.mem_erase.mp hp3m).1
      have hnoap3 : ¬ C.Adj a p3 := hPind haP hp3P hp3a.symm
      have hp3deg6 : (Finset.univ.filter (C.Adj p3)).card ≤ 6 := by
        by_contra hgt
        obtain ⟨J, hJsub, hJ7⟩ := Finset.exists_subset_card_eq (show 7 ≤ (Finset.univ.filter (C.Adj p3)).card by omega)
        exact h7 J hJ7 (indep_of_nbrs C hTri p3 J fun z hz => (Finset.mem_filter.mp (hJsub hz)).2)
      have hQdisjY : Disjoint Q Y := Finset.disjoint_left.mpr fun z hzQ hzY => (hYiso z hzY).2.2.1 (Finset.mem_filter.mp hzQ).2
      have hp3Y_le2 : (Y.filter (C.Adj p3)).card ≤ 2 := by
        have hsub : Q ∪ Y.filter (C.Adj p3) ⊆ Finset.univ.filter (C.Adj p3) :=
          Finset.union_subset (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPQcomp p3 hp3P q hq⟩)
            (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint (hQdisjY.mono_right (Finset.filter_subset _ _)), hQ4] at hle; omega
      obtain ⟨p4, hp4m⟩ := Finset.card_pos.mp (show 0 < (((P.erase a).erase b).erase p3).card by
        rw [Finset.card_erase_of_mem hp3m, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbP⟩),
            Finset.card_erase_of_mem haP, hP4]; omega)
      have hp4P : p4 ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp4m))
      have hp4a : p4 ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp4m))).1
      have hp4b : p4 ≠ b := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp4m)).1
      have hp43 : p4 ≠ p3 := (Finset.mem_erase.mp hp4m).1
      obtain ⟨y1, hy1m, y2, hy2m, hy12⟩ := Finset.one_lt_card.mp (show 1 < (Y.filter (fun y => ¬ C.Adj p3 y)).card by
        have := card_filter_add_not (s := Y) (p := C.Adj p3); omega)
      have hy1Y : y1 ∈ Y := (Finset.mem_filter.mp hy1m).1
      have hy2Y : y2 ∈ Y := (Finset.mem_filter.mp hy2m).1
      have hnop3y1 : ¬ C.Adj p3 y1 := (Finset.mem_filter.mp hy1m).2
      have hnop3y2 : ¬ C.Adj p3 y2 := (Finset.mem_filter.mp hy2m).2
      let T6 : Finset (Fin 15) := {b, p4, x1, x2, y1, y2}
      have hp4W' : p4 ∈ W' := hU8sub (Finset.mem_sdiff.mp hp4P).1
      have hp3W' : p3 ∈ W' := hU8sub (Finset.mem_sdiff.mp hp3P).1
      have hPdisjY : ∀ p ∈ P, ∀ y ∈ Y, p ≠ y := by
        intro p hp y hy hpy; subst hpy
        exact (hW'sub p (hU8sub (Finset.mem_sdiff.mp hp).1)).2.2.1 (hcomp x1 hx1X p hy)
      have hT6c : T6.card = 6 := by
        simp only [T6]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hy12]
        · simp [show x2 ≠ y1 by rintro rfl; exact Finset.disjoint_left.mp hXYd hx2X hy1Y,
                show x2 ≠ y2 by rintro rfl; exact Finset.disjoint_left.mp hXYd hx2X hy2Y]
        · simp [hx12, show x1 ≠ y1 by rintro rfl; exact Finset.disjoint_left.mp hXYd hx1X hy1Y,
                show x1 ≠ y2 by rintro rfl; exact Finset.disjoint_left.mp hXYd hx1X hy2Y]
        · simp [(hW'sub p4 hp4W').1, (hW'sub p4 hp4W').2.1, hPdisjY p4 hp4P y1 hy1Y, hPdisjY p4 hp4P y2 hy2Y]
        · simp [hp4b.symm, (hXiso x1 hx1X).2.1.symm, (hXiso x2 hx2X).2.1.symm, (hYiso y1 hy1Y).2.1.symm, (hYiso y2 hy2Y).2.1.symm]
      have haNotT6 : a ∉ T6 := by
        simp only [T6, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hab, hp4a.symm, (hXiso x1 hx1X).1.symm, (hXiso x2 hx2X).1.symm, (hYiso y1 hy1Y).1.symm, (hYiso y2 hy2Y).1.symm⟩
      have hp3NotT6 : p3 ∉ T6 := by
        simp only [T6, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hp3b, hp43.symm, (hW'sub p3 hp3W').1, (hW'sub p3 hp3W').2.1, hPdisjY p3 hp3P y1 hy1Y, hPdisjY p3 hp3P y2 hy2Y⟩
      have hnoaT6 : ∀ z ∈ T6, ¬ C.Adj a z := by
        intro z hz; simp only [T6, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hnoab
        · exact hPind haP hp4P hp4a.symm
        · exact (hXiso _ hx1X).2.2.1
        · exact (hXiso _ hx2X).2.2.1
        · exact (hYiso _ hy1Y).2.2.1
        · exact (hYiso _ hy2Y).2.2.1
      have hnop3T6 : ∀ z ∈ T6, ¬ C.Adj p3 z := by
        intro z hz; simp only [T6, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hPind hp3P hbP hp3b
        · exact hPind hp3P hp4P hp43.symm
        · exact fun h => (hW'sub p3 hp3W').2.2.1 h.symm
        · exact fun h => (hW'sub p3 hp3W').2.2.2 h.symm
        · exact hnop3y1
        · exact hnop3y2
      rcases fits_M2_or_bad6 C hTri hp3a.symm hnoap3 hT6c haNotT6 hp3NotT6 hnoaT6 hnop3T6 with
        hfit | ⟨PA, QB, hPQ, _, _, _, hbad6⟩
      · exact hfit
      · exfalso
        have hbIso : ∀ z ∈ T6, ¬ C.Adj b z := by
          intro z hz; simp only [T6, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
          · exact C.loopless.irrefl _
          · exact hPind hbP hp4P hp4b.symm
          · exact (hXiso _ hx1X).2.2.2
          · exact (hXiso _ hx2X).2.2.2
          · exact (hYiso _ hy1Y).2.2.2
          · exact (hYiso _ hy2Y).2.2.2
        have hbT6 : b ∈ PA ∪ QB := hPQ.symm ▸ Finset.mem_insert_self b _
        rcases hbad6 with ⟨hPA1, hQB5, hcomp'⟩ | ⟨hPA2, hQB4, hcomp'⟩ | ⟨_, _, hPA2, hQB2, _⟩
        · rcases Finset.mem_union.mp hbT6 with hbPA | hbQB
          · obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < QB.card)
            exact hbIso q (hPQ ▸ Finset.mem_union_right _ hq) (hcomp' b hbPA q hq)
          · obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < PA.card)
            exact hbIso p (hPQ ▸ Finset.mem_union_left _ hp) (hcomp' p hp b hbQB).symm
        · rcases Finset.mem_union.mp hbT6 with hbPA | hbQB
          · obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < QB.card)
            exact hbIso q (hPQ ▸ Finset.mem_union_right _ hq) (hcomp' b hbPA q hq)
          · obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < PA.card)
            exact hbIso p (hPQ ▸ Finset.mem_union_left _ hp) (hcomp' p hp b hbQB).symm
        · rcases Finset.mem_union.mp hbT6 with hbPA | hbQB
          · obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (QB.filter (C.Adj b)).card by have := hPA2 b hbPA; omega)
            exact hbIso q (hPQ ▸ Finset.mem_union_right _ (Finset.mem_filter.mp hq).1) (Finset.mem_filter.mp hq).2
          · obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (PA.filter (C.Adj b)).card by have := hQB2 b hbQB; omega)
            exact hbIso p (hPQ ▸ Finset.mem_union_left _ (Finset.mem_filter.mp hp).1) (Finset.mem_filter.mp hp).2

/-- Helper: `K_{3,3}` or `K_{3,3}-e` has no 4-element independent set. -/
private lemma no_indep4_of_K33_minus_e (C : SimpleGraph (Fin 15))
    {P Q J : Finset (Fin 15)} (hP3 : P.card = 3) (hQ3 : Q.card = 3)
    (hPA : ∀ x ∈ P, 2 ≤ (Q.filter (C.Adj x)).card)
    (hQB : ∀ y ∈ Q, 2 ≤ (P.filter (C.Adj y)).card)
    (hJsub : J ⊆ P ∪ Q) (hJ4 : J.card = 4) (hJind : C.IsIndepSet (J : Set (Fin 15))) : False := by
  have h1 : (J ∩ P).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
  have h2 : (J ∩ Q).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
  have hsum : (J ∩ P).card + (J ∩ Q).card ≥ 4 := by
    have hun : J ⊆ (J ∩ P) ∪ (J ∩ Q) := fun z hz => by
      rcases Finset.mem_union.mp (hJsub hz) with hzP | hzQ
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hzP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, hzQ⟩)
    exact (hJ4 ▸ Finset.card_le_card hun).trans (Finset.card_union_le _ _)
  by_cases hPge2 : 2 ≤ (J ∩ P).card
  · obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (J ∩ Q).card by omega)
    have hyJ := (Finset.mem_inter.mp hy).1
    have hyQ := (Finset.mem_inter.mp hy).2
    have hdisj : Disjoint (J ∩ P) (P.filter (C.Adj y)) := Finset.disjoint_left.mpr fun x hx1 hx2 =>
      hJind hyJ (Finset.mem_inter.mp hx1).1 (Finset.mem_filter.mp hx2).2.ne (Finset.mem_filter.mp hx2).2
    have hsub : (J ∩ P) ∪ P.filter (C.Adj y) ⊆ P := Finset.union_subset Finset.inter_subset_right (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hP3] at hle
    have := hQB y hyQ; omega
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (J ∩ P).card by omega)
    have hxJ := (Finset.mem_inter.mp hx).1
    have hxP := (Finset.mem_inter.mp hx).2
    have hQge2 : 2 ≤ (J ∩ Q).card := by omega
    have hdisj : Disjoint (J ∩ Q) (Q.filter (C.Adj x)) := Finset.disjoint_left.mpr fun y hy1 hy2 =>
      hJind hxJ (Finset.mem_inter.mp hy1).1 (Finset.mem_filter.mp hy2).2.ne (Finset.mem_filter.mp hy2).2
    have hsub : (J ∩ Q) ∪ Q.filter (C.Adj x) ⊆ Q := Finset.union_subset Finset.inter_subset_right (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hQ3] at hle
    have := hPA x hxP; omega

/-- Complete proof for `M2 = 70781333153792` on every triangle-free graph `C : SimpleGraph (Fin 15)`. -/
private theorem fits_M2 (C : SimpleGraph (Fin 15)) (hTri : C.CliqueFree 3) : Fits M2 C := by
  by_cases h7 : ∃ I : Finset (Fin 15), I.card = 7 ∧ C.IsIndepSet (I : Set (Fin 15))
  · obtain ⟨I, hI7, hIind⟩ := h7
    exact (fits_of_indep7 C hTri I hI7 hIind).2
  · push Not at h7
    have hK15_contra : ∀ a b : Fin 15, a ≠ b → ¬ C.Adj a b → ∀ B : Finset (Fin 15), B.card = 5 →
        C.IsIndepSet (B : Set (Fin 15)) → (∀ y ∈ B, y ≠ a ∧ y ≠ b ∧ ¬ C.Adj a y ∧ ¬ C.Adj b y) → False := by
      intro a b hab hnoab B hB5 hBind hBiso
      have haB : a ∉ B := fun h => (hBiso a h).1 rfl
      have hbB : b ∉ B := fun h => (hBiso b h).2.1 rfl
      refine h7 (insert a (insert b B)) (by rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hbB, hB5]; simp [hab, haB]) ?_
      intro u hu v hv huv hadj
      simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
      rcases hu with rfl | rfl | huB <;> rcases hv with rfl | rfl | hvB
      · exact huv rfl
      · exact hnoab hadj
      · exact (hBiso v hvB).2.2.1 hadj
      · exact hnoab hadj.symm
      · exact huv rfl
      · exact (hBiso v hvB).2.2.2 hadj
      · exact (hBiso u huB).2.2.1 hadj.symm
      · exact (hBiso u huB).2.2.2 hadj.symm
      · exact hBind huB hvB huv hadj
    have hge7 : ∀ a b : Fin 15, a ≠ b → ¬ C.Adj a b →
        7 ≤ (Finset.univ.filter (fun z => z ≠ a ∧ z ≠ b ∧ ¬ C.Adj a z ∧ ¬ C.Adj b z)).card →
        Fits M2 C := by
      intro a b hab hnoab hW7
      let W := Finset.univ.filter (fun z => z ≠ a ∧ z ≠ b ∧ ¬ C.Adj a z ∧ ¬ C.Adj b z)
      have hW7' : 7 ≤ W.card := hW7
      have hhaW : ∀ x ∈ W, x ≠ a ∧ x ≠ b ∧ ¬ C.Adj a x ∧ ¬ C.Adj b x := fun x hx => (Finset.mem_filter.mp hx).2
      obtain ⟨W6, hW6sub, hW6c⟩ := Finset.exists_subset_card_eq (show 6 ≤ W.card by omega)
      rcases fits_M2_or_bad6 C hTri hab hnoab hW6c (fun h => (hhaW a (hW6sub h)).1 rfl)
          (fun h => (hhaW b (hW6sub h)).2.1 rfl) (fun x hx => (hhaW x (hW6sub hx)).2.2.1)
          (fun x hx => (hhaW x (hW6sub hx)).2.2.2) with hfit | ⟨A, B, hAB, hdisj, hAind, hBind, hbad⟩
      · exact hfit
      · rcases hbad with ⟨_, hB5, _⟩ | ⟨hA2, hB4, hcomp⟩ | ⟨hA3, hB3, hAdeg, hBdeg, hsum16⟩
        · exact False.elim (hK15_contra a b hab hnoab B hB5 hBind fun y hy => hhaW y (hW6sub (hAB ▸ Finset.mem_union_right _ hy)))
        · exact fits_M2_of_K24 C hTri h7 hab hnoab hdisj hA2 hB4 hAind hBind hcomp
            (fun x hx => hhaW x (hW6sub (hAB ▸ Finset.mem_union_left _ hx)))
            (fun y hy => hhaW y (hW6sub (hAB ▸ Finset.mem_union_right _ hy)))
        · obtain ⟨w0, hw0m⟩ := Finset.card_pos.mp (show 0 < (W \ W6).card by rw [card_sdiff_sub hW6sub]; omega)
          have hw0W : w0 ∈ W := (Finset.mem_sdiff.mp hw0m).1
          have hw0not : w0 ∉ W6 := (Finset.mem_sdiff.mp hw0m).2
          have hAsub : A ⊆ W6 := hAB ▸ Finset.subset_union_left
          have hBsub : B ⊆ W6 := hAB ▸ Finset.subset_union_right
          have hnoSide : ∀ X Y : Finset (Fin 15), X ∪ Y = W6 → Disjoint X Y → X.card = 3 → Y.card = 3 →
              C.IsIndepSet (Y : Set (Fin 15)) → (∀ y ∈ Y, ¬ C.Adj w0 y) → Fits M2 C := by
            intro X Y hXY hXYd hX3 hY3 hYind hnowY
            obtain ⟨x1, hx1X⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
            let W6' := insert w0 (W6.erase x1)
            have hW6'sub : W6' ⊆ W := Finset.insert_subset hw0W ((Finset.erase_subset _ _).trans hW6sub)
            have hW6'c : W6'.card = 6 := by
              rw [Finset.card_insert_of_notMem (fun h => hw0not (Finset.mem_of_mem_erase h)),
                  Finset.card_erase_of_mem (hXY ▸ Finset.mem_union_left _ hx1X), hW6c]
            rcases fits_M2_or_bad6 C hTri hab hnoab hW6'c (fun h => (hhaW a (hW6'sub h)).1 rfl)
                (fun h => (hhaW b (hW6'sub h)).2.1 rfl) (fun z hz => (hhaW z (hW6'sub hz)).2.2.1)
                (fun z hz => (hhaW z (hW6'sub hz)).2.2.2) with hfit | ⟨P, Q, hPQ, hPQd, hPind, hQind, hbad'⟩
            · exact hfit
            · rcases hbad' with ⟨_, hQ5, _⟩ | ⟨hP2, hQ4, hcomp'⟩ | ⟨hP3, hQ3, hPA, hQB, _⟩
              · exact False.elim (hK15_contra a b hab hnoab Q hQ5 hQind fun y hy => hhaW y (hW6'sub (hPQ ▸ Finset.mem_union_right _ hy)))
              · exact fits_M2_of_K24 C hTri h7 hab hnoab hPQd hP2 hQ4 hPind hQind hcomp'
                  (fun x hx => hhaW x (hW6'sub (hPQ ▸ Finset.mem_union_left _ hx)))
                  (fun y hy => hhaW y (hW6'sub (hPQ ▸ Finset.mem_union_right _ hy)))
              · exfalso
                -- insert w0 Y is a 4-independent subset of W6' = P ∪ Q, impossible!
                have hJsub : insert w0 Y ⊆ P ∪ Q := by
                  rw [hPQ]; intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hzY
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                      ⟨fun h => Finset.disjoint_left.mp hXYd hx1X (h ▸ hzY), hXY ▸ Finset.mem_union_right _ hzY⟩)
                have hJ4 : (insert w0 Y).card = 4 := by
                  rw [Finset.card_insert_of_notMem (fun h => hw0not (hXY ▸ Finset.mem_union_right _ h)), hY3]
                have hJind : C.IsIndepSet ((insert w0 Y : Finset (Fin 15)) : Set (Fin 15)) := by
                  intro u hu v hv huv hadj
                  simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
                  rcases hu with rfl | huY <;> rcases hv with rfl | hvY
                  · exact huv rfl
                  · exact hnowY v hvY hadj
                  · exact hnowY u huY hadj.symm
                  · exact hYind huY hvY huv hadj
                exact no_indep4_of_K33_minus_e C hP3 hQ3 hPA hQB hJsub hJ4 hJind
          by_cases hA_adj : ∃ a0 ∈ A, C.Adj w0 a0
          · by_cases hB_adj : ∃ b0 ∈ B, C.Adj w0 b0
            · obtain ⟨a0, ha0A, hwa0⟩ := hA_adj
              obtain ⟨b0, hb0B, hwb0⟩ := hB_adj
              have hnoa0b0 : ¬ C.Adj a0 b0 := fun h => no_tri C hTri hwa0 h hwb0.symm
              have hall_other : ∀ x ∈ A, ∀ y ∈ B, (x ≠ a0 ∨ y ≠ b0) → C.Adj x y := by
                intro x hx y hy hne; by_contra hno
                have h2 : 2 ≤ ((A ×ˢ B).filter (fun p => ¬ C.Adj p.1 p.2)).card :=
                  Finset.one_lt_card.mpr ⟨(a0, b0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha0A, hb0B⟩, hnoa0b0⟩,
                    (x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hno⟩, by intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; tauto⟩
                have hpart := card_filter_add_not (s := A ×ˢ B) (p := fun p => C.Adj p.1 p.2)
                rw [Finset.card_product, hA3, hB3] at hpart
                have hsumA : ∑ u ∈ A, (B.filter (C.Adj u)).card = ((A ×ˢ B).filter (fun p => C.Adj p.1 p.2)).card := by
                  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
                  refine Finset.sum_congr rfl fun u _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
                have hsumB : ∑ v ∈ B, (A.filter (C.Adj v)).card = ((A ×ˢ B).filter (fun p => C.Adj p.1 p.2)).card := by
                  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
                  refine Finset.sum_congr rfl fun v _ => by
                    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
                    exact Finset.sum_congr rfl fun u _ => by simp only [C.adj_comm]
                omega
              obtain ⟨a1, ha1e, a2, ha2e, ha12⟩ := Finset.one_lt_card.mp (show 1 < (A.erase a0).card by rw [Finset.card_erase_of_mem ha0A, hA3]; omega)
              obtain ⟨b1, hb1e⟩ := Finset.card_pos.mp (show 0 < (B.erase b0).card by rw [Finset.card_erase_of_mem hb0B, hB3]; omega)
              have ha1A := Finset.mem_of_mem_erase ha1e
              have ha2A := Finset.mem_of_mem_erase ha2e
              have hb1B := Finset.mem_of_mem_erase hb1e
              have ha20 : a2 ≠ a0 := (Finset.mem_erase.mp ha2e).1
              have hb10 : b1 ≠ b0 := (Finset.mem_erase.mp hb1e).1
              let W6' := insert w0 (W6.erase a1)
              have hW6'sub : W6' ⊆ W := Finset.insert_subset hw0W ((Finset.erase_subset _ _).trans hW6sub)
              have hW6'c : W6'.card = 6 := by
                rw [Finset.card_insert_of_notMem (fun h => hw0not (Finset.mem_of_mem_erase h)),
                    Finset.card_erase_of_mem (hAsub ha1A), hW6c]
              rcases fits_M2_or_bad6 C hTri hab hnoab hW6'c (fun h => (hhaW a (hW6'sub h)).1 rfl)
                  (fun h => (hhaW b (hW6'sub h)).2.1 rfl) (fun x hx => (hhaW x (hW6'sub hx)).2.2.1)
                  (fun x hx => (hhaW x (hW6'sub hx)).2.2.2) with hfit | ⟨P, Q, hPQ, _, hPind, hQind, _⟩
              · exact hfit
              · exfalso
                have hw0m' : w0 ∈ P ∪ Q := hPQ.symm ▸ Finset.mem_insert_self w0 _
                have ha0m' : a0 ∈ P ∪ Q := hPQ.symm ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha1e).1.symm, hAsub ha0A⟩)
                have hb1m' : b1 ∈ P ∪ Q := hPQ.symm ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdisj ha1A (h ▸ hb1B), hBsub hb1B⟩)
                have ha2m' : a2 ∈ P ∪ Q := hPQ.symm ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha12.symm, hAsub ha2A⟩)
                have hb0m' : b0 ∈ P ∪ Q := hPQ.symm ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdisj ha1A (h ▸ hb0B), hBsub hb0B⟩)
                have e1 : C.Adj w0 a0 := hwa0
                have e2 : C.Adj a0 b1 := hall_other a0 ha0A b1 hb1B (Or.inr hb10)
                have e3 : C.Adj b1 a2 := (hall_other a2 ha2A b1 hb1B (Or.inl ha20)).symm
                have e4 : C.Adj a2 b0 := hall_other a2 ha2A b0 hb0B (Or.inl ha20)
                have e5 : C.Adj b0 w0 := hwb0.symm
                rcases Finset.mem_union.mp hw0m' with h1 | h1 <;>
                rcases Finset.mem_union.mp ha0m' with h2 | h2 <;>
                rcases Finset.mem_union.mp hb1m' with h3 | h3 <;>
                rcases Finset.mem_union.mp ha2m' with h4 | h4 <;>
                rcases Finset.mem_union.mp hb0m' with h5 | h5
                all_goals first
                  | exact hPind h1 h2 e1.ne e1 | exact hQind h1 h2 e1.ne e1
                  | exact hPind h2 h3 e2.ne e2 | exact hQind h2 h3 e2.ne e2
                  | exact hPind h3 h4 e3.ne e3 | exact hQind h3 h4 e3.ne e3
                  | exact hPind h4 h5 e4.ne e4 | exact hQind h4 h5 e4.ne e4
                  | exact hPind h5 h1 e5.ne e5 | exact hQind h5 h1 e5.ne e5
            · push Not at hB_adj
              exact hnoSide A B hAB hdisj hA3 hB3 hBind hB_adj
          · push Not at hA_adj
            exact hnoSide B A (Finset.union_comm B A ▸ hAB) hdisj.symm hB3 hA3 hAind hA_adj
    obtain ⟨a, b, hab, hnoab, hle7⟩ := exists_nonadj_union_le_7 C hTri h7
    let W := Finset.univ.filter (fun z => z ≠ a ∧ z ≠ b ∧ ¬ C.Adj a z ∧ ¬ C.Adj b z)
    have hW6ge : 6 ≤ W.card := by
      have hpart := card_filter_add_not (s := (Finset.univ : Finset (Fin 15)))
        (p := fun z => z ≠ a ∧ z ≠ b ∧ ¬ C.Adj a z ∧ ¬ C.Adj b z)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      have hsub : Finset.univ.filter (fun z => ¬ (z ≠ a ∧ z ≠ b ∧ ¬ C.Adj a z ∧ ¬ C.Adj b z)) ⊆
          {a, b} ∪ Finset.univ.filter (fun z => C.Adj a z ∨ C.Adj b z) := by
        intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : ({a, b} : Finset (Fin 15)).card ≤ 2 := Finset.card_le_two
      change W.card + _ = 15 at hpart
      omega
    by_cases hW7 : 7 ≤ W.card
    · exact hge7 a b hab hnoab hW7
    · have hW6 : W.card = 6 := by omega
      have hhaW : ∀ x ∈ W, x ≠ a ∧ x ≠ b ∧ ¬ C.Adj a x ∧ ¬ C.Adj b x := fun x hx => (Finset.mem_filter.mp hx).2
      rcases fits_M2_or_bad6 C hTri hab hnoab hW6 (fun h => (hhaW a h).1 rfl) (fun h => (hhaW b h).2.1 rfl)
          (fun x hx => (hhaW x hx).2.2.1) (fun x hx => (hhaW x hx).2.2.2) with hfit | ⟨A, B, hAB, hdisj, hAind, hBind, hbad⟩
      · exact hfit
      · rcases hbad with ⟨_, hB5, _⟩ | ⟨hA2, hB4, hcomp⟩ | ⟨hA3, hB3, hAdeg, hBdeg, hsum16⟩
        · exact False.elim (hK15_contra a b hab hnoab B hB5 hBind fun y hy => hhaW y (hAB ▸ Finset.mem_union_right _ hy))
        · exact fits_M2_of_K24 C hTri h7 hab hnoab hdisj hA2 hB4 hAind hBind hcomp
            (fun x hx => hhaW x (hAB ▸ Finset.mem_union_left _ hx))
            (fun y hy => hhaW y (hAB ▸ Finset.mem_union_right _ hy))
        · -- |W| = 6 and W is K_{3,3} or K_{3,3}-e!
          -- Find x1 ≠ x2 ∈ A with deg_B = 3, and y1 ≠ y2 ∈ B with deg_A = 3!
          have hA3_ge2 : 2 ≤ (A.filter (fun x => (B.filter (C.Adj x)).card = 3)).card := by
            by_contra hlt
            have hle1 : (A.filter (fun x => (B.filter (C.Adj x)).card = 3)).card ≤ 1 := by omega
            have hsumA_eq : ∑ x ∈ A, (B.filter (C.Adj x)).card = ∑ y ∈ B, (A.filter (C.Adj y)).card := by
              trans ((A ×ˢ B).filter (fun p => C.Adj p.1 p.2)).card
              · rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
                refine Finset.sum_congr rfl fun x _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
              · rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
                refine Finset.sum_congr rfl fun y _ => by
                  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
                  exact Finset.sum_congr rfl fun x _ => by simp only [C.adj_comm]
            have hsumA_le7 : ∑ x ∈ A, (B.filter (C.Adj x)).card ≤ 7 := by
              have hsplit := Finset.sum_filter_add_sum_filter_not (s := A)
                (p := fun x => (B.filter (C.Adj x)).card = 3) (f := fun x => (B.filter (C.Adj x)).card)
              have h1 : ∑ x ∈ A.filter (fun x => (B.filter (C.Adj x)).card = 3), (B.filter (C.Adj x)).card ≤
                  3 * (A.filter (fun x => (B.filter (C.Adj x)).card = 3)).card := by
                calc _ ≤ ∑ _x ∈ A.filter (fun x => (B.filter (C.Adj x)).card = 3), 3 :=
                      Finset.sum_le_sum fun x hx => le_of_eq (Finset.mem_filter.mp hx).2
                  _ = _ := by simp [mul_comm]
              have h2 : ∑ x ∈ A.filter (fun x => ¬ (B.filter (C.Adj x)).card = 3), (B.filter (C.Adj x)).card ≤
                  2 * (A.filter (fun x => ¬ (B.filter (C.Adj x)).card = 3)).card := by
                calc _ ≤ ∑ _x ∈ A.filter (fun x => ¬ (B.filter (C.Adj x)).card = 3), 2 :=
                      Finset.sum_le_sum fun x hx => by
                        have hle3 : (B.filter (C.Adj x)).card ≤ 3 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
                        have hne3 := (Finset.mem_filter.mp hx).2
                        omega
                  _ = _ := by simp [mul_comm]
              have hc := card_filter_add_not (s := A) (p := fun x => (B.filter (C.Adj x)).card = 3)
              rw [hA3] at hc; omega
            omega
          have hB3_ge2 : 2 ≤ (B.filter (fun y => (A.filter (C.Adj y)).card = 3)).card := by
            by_contra hlt
            have hle1 : (B.filter (fun y => (A.filter (C.Adj y)).card = 3)).card ≤ 1 := by omega
            have hsumA_eq : ∑ x ∈ A, (B.filter (C.Adj x)).card = ∑ y ∈ B, (A.filter (C.Adj y)).card := by
              trans ((A ×ˢ B).filter (fun p => C.Adj p.1 p.2)).card
              · rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
                refine Finset.sum_congr rfl fun x _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
              · rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
                refine Finset.sum_congr rfl fun y _ => by
                  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
                  exact Finset.sum_congr rfl fun x _ => by simp only [C.adj_comm]
            have hsumB_le7 : ∑ y ∈ B, (A.filter (C.Adj y)).card ≤ 7 := by
              have hsplit := Finset.sum_filter_add_sum_filter_not (s := B)
                (p := fun y => (A.filter (C.Adj y)).card = 3) (f := fun y => (A.filter (C.Adj y)).card)
              have h1 : ∑ y ∈ B.filter (fun y => (A.filter (C.Adj y)).card = 3), (A.filter (C.Adj y)).card ≤
                  3 * (B.filter (fun y => (A.filter (C.Adj y)).card = 3)).card := by
                calc _ ≤ ∑ _y ∈ B.filter (fun y => (A.filter (C.Adj y)).card = 3), 3 :=
                      Finset.sum_le_sum fun y hy => le_of_eq (Finset.mem_filter.mp hy).2
                  _ = _ := by simp [mul_comm]
              have h2 : ∑ y ∈ B.filter (fun y => ¬ (A.filter (C.Adj y)).card = 3), (A.filter (C.Adj y)).card ≤
                  2 * (B.filter (fun y => ¬ (A.filter (C.Adj y)).card = 3)).card := by
                calc _ ≤ ∑ _y ∈ B.filter (fun y => ¬ (A.filter (C.Adj y)).card = 3), 2 :=
                      Finset.sum_le_sum fun y hy => by
                        have hle3 : (A.filter (C.Adj y)).card ≤ 3 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
                        have hne3 := (Finset.mem_filter.mp hy).2
                        omega
                  _ = _ := by simp [mul_comm]
              have hc := card_filter_add_not (s := B) (p := fun y => (A.filter (C.Adj y)).card = 3)
              rw [hB3] at hc; omega
            omega
          obtain ⟨x1, hx1m, x2, hx2m, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < (A.filter (fun x => (B.filter (C.Adj x)).card = 3)).card)
          obtain ⟨y1, hy1m, y2, hy2m, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < (B.filter (fun y => (A.filter (C.Adj y)).card = 3)).card)
          have hx1A := (Finset.mem_filter.mp hx1m).1
          have hx2A := (Finset.mem_filter.mp hx2m).1
          have hy1B := (Finset.mem_filter.mp hy1m).1
          have hy2B := (Finset.mem_filter.mp hy2m).1
          have hx1all : ∀ y ∈ B, C.Adj x1 y := fun y hy => by
            have heq : B.filter (C.Adj x1) = B := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [(Finset.mem_filter.mp hx1m).2, hB3])
            exact (Finset.mem_filter.mp (heq ▸ hy)).2
          have hx2all : ∀ y ∈ B, C.Adj x2 y := fun y hy => by
            have heq : B.filter (C.Adj x2) = B := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [(Finset.mem_filter.mp hx2m).2, hB3])
            exact (Finset.mem_filter.mp (heq ▸ hy)).2
          let S := Finset.univ.filter (fun s => C.Adj a s ∨ C.Adj b s)
          let AS := S.filter (fun s => C.Adj x1 s ∨ C.Adj x2 s)
          let BS := S.filter (fun s => C.Adj y1 s ∨ C.Adj y2 s)
          have hABdisj : Disjoint AS BS := Finset.disjoint_left.mpr fun s hsA hsB => by
            rcases (Finset.mem_filter.mp hsA).2 with h1 | h2 <;> rcases (Finset.mem_filter.mp hsB).2 with h3 | h4
            · exact no_tri C hTri h1 h3.symm (hx1all y1 hy1B).symm
            · exact no_tri C hTri h1 h4.symm (hx1all y2 hy2B).symm
            · exact no_tri C hTri h2 h3.symm (hx2all y1 hy1B).symm
            · exact no_tri C hTri h2 h4.symm (hx2all y2 hy2B).symm
          have hASBS : AS.card + BS.card ≤ 7 := by
            rw [← Finset.card_union_of_disjoint hABdisj]
            exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans hle7
          have hW7_of_le3 : ∀ u v : Fin 15, u ≠ v → ¬ C.Adj u v →
              (Finset.univ.filter (fun z => C.Adj u z ∨ C.Adj v z)).card ≤ 6 → Fits M2 C := by
            intro u v huv hnouv h6
            refine hge7 u v huv hnouv ?_
            have hpart := card_filter_add_not (s := (Finset.univ : Finset (Fin 15)))
              (p := fun z => z ≠ u ∧ z ≠ v ∧ ¬ C.Adj u z ∧ ¬ C.Adj v z)
            rw [Finset.card_univ, Fintype.card_fin] at hpart
            have hsub : Finset.univ.filter (fun z => ¬ (z ≠ u ∧ z ≠ v ∧ ¬ C.Adj u z ∧ ¬ C.Adj v z)) ⊆
                {u, v} ∪ Finset.univ.filter (fun z => C.Adj u z ∨ C.Adj v z) := by
              intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
            have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have h2 : ({u, v} : Finset (Fin 15)).card ≤ 2 := Finset.card_le_two
            omega
          by_cases hAS3 : AS.card ≤ 3
          · refine hW7_of_le3 x1 x2 hx12 (hAind hx1A hx2A hx12) ?_
            have hsub : Finset.univ.filter (fun z => C.Adj x1 z ∨ C.Adj x2 z) ⊆ B ∪ AS := by
              intro z hz
              have h12 := (Finset.mem_filter.mp hz).2
              by_cases hzB : z ∈ B
              · exact Finset.mem_union_left _ hzB
              · by_cases hzS : z ∈ S
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzS, h12⟩)
                · exfalso
                  have hza : z ≠ a := by rintro rfl; rcases h12 with h | h; exact (hhaW x1 (hAB ▸ Finset.mem_union_left _ hx1A)).2.2.1 h.symm; exact (hhaW x2 (hAB ▸ Finset.mem_union_left _ hx2A)).2.2.1 h.symm
                  have hzb : z ≠ b := by rintro rfl; rcases h12 with h | h; exact (hhaW x1 (hAB ▸ Finset.mem_union_left _ hx1A)).2.2.2 h.symm; exact (hhaW x2 (hAB ▸ Finset.mem_union_left _ hx2A)).2.2.2 h.symm
                  have hzW : z ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hza, hzb,
                    fun h => hzS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩),
                    fun h => hzS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)⟩
                  have hzA : z ∈ A := by
                    rcases Finset.mem_union.mp (hAB.symm ▸ hzW) with h | h
                    · exact h
                    · exact absurd h hzB
                  rcases h12 with h1 | h2
                  · exact hAind hx1A hzA h1.ne h1
                  · exact hAind hx2A hzA h2.ne h2
            exact (Finset.card_le_card hsub).trans ((Finset.card_union_le B AS).trans (by omega))
          · have hBS3 : BS.card ≤ 3 := by omega
            refine hW7_of_le3 y1 y2 hy12 (hBind hy1B hy2B hy12) ?_
            have hsub : Finset.univ.filter (fun z => C.Adj y1 z ∨ C.Adj y2 z) ⊆ A ∪ BS := by
              intro z hz
              have h12 := (Finset.mem_filter.mp hz).2
              by_cases hzA : z ∈ A
              · exact Finset.mem_union_left _ hzA
              · by_cases hzS : z ∈ S
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzS, h12⟩)
                · exfalso
                  have hza : z ≠ a := by rintro rfl; rcases h12 with h | h; exact (hhaW y1 (hAB ▸ Finset.mem_union_right _ hy1B)).2.2.1 h.symm; exact (hhaW y2 (hAB ▸ Finset.mem_union_right _ hy2B)).2.2.1 h.symm
                  have hzb : z ≠ b := by rintro rfl; rcases h12 with h | h; exact (hhaW y1 (hAB ▸ Finset.mem_union_right _ hy1B)).2.2.2 h.symm; exact (hhaW y2 (hAB ▸ Finset.mem_union_right _ hy2B)).2.2.2 h.symm
                  have hzW : z ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hza, hzb,
                    fun h => hzS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩),
                    fun h => hzS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)⟩
                  have hzB : z ∈ B := by
                    rcases Finset.mem_union.mp (hAB.symm ▸ hzW) with h | h
                    · exact absurd h hzA
                    · exact h
                  rcases h12 with h1 | h2
                  · exact hBind hy1B hzB h1.ne h1
                  · exact hBind hy2B hzB h2.ne h2
            exact (Finset.card_le_card hsub).trans ((Finset.card_union_le A BS).trans (by omega))

/- ### Section 3: Complete Proof for `M1 = 36169948434793600` -/

/-- Direct 8-vertex embedding into `M1`:
- `{a, b}` isolated from `{a0, a1, a2, b0, b1, b2}` (`a ~ b` allowed!),
- `{a0, a1, a2}` independent, `{b0, b1, b2}` independent,
- `a0` non-adjacent to `b1` and `b2`. -/
private lemma fits_M1_of_33 (C : SimpleGraph (Fin 15))
    {a b a0 a1 a2 b0 b1 b2 : Fin 15}
    (hnodup : [a0, a, b, b1, b2, a1, a2, b0].Nodup)
    (ha_no : ¬ C.Adj a a0 ∧ ¬ C.Adj a a1 ∧ ¬ C.Adj a a2 ∧
             ¬ C.Adj a b0 ∧ ¬ C.Adj a b1 ∧ ¬ C.Adj a b2)
    (hb_no : ¬ C.Adj b a0 ∧ ¬ C.Adj b a1 ∧ ¬ C.Adj b a2 ∧
             ¬ C.Adj b b0 ∧ ¬ C.Adj b b1 ∧ ¬ C.Adj b b2)
    (hAind : ¬ C.Adj a0 a1 ∧ ¬ C.Adj a0 a2 ∧ ¬ C.Adj a1 a2)
    (hBind : ¬ C.Adj b0 b1 ∧ ¬ C.Adj b0 b2 ∧ ¬ C.Adj b1 b2)
    (ha0b1 : ¬ C.Adj a0 b1) (ha0b2 : ¬ C.Adj a0 b2) :
    Fits M1 C := by
  let f := vec8 a0 a b b1 b2 a1 a2 b0
  refine fits_M1_of_fun f (vec8_injective hnodup) fun i j hlt hbit => ?_
  fin_cases i <;> fin_cases j <;>
    (try exact absurd hlt (by decide)) <;>
    (try exact absurd hbit (by decide)) <;>
    dsimp only [f, vec8]
  · exact fun h => ha_no.1 h.symm
  · exact fun h => hb_no.1 h.symm
  · exact ha0b1
  · exact ha0b2
  · exact hAind.1
  · exact hAind.2.1
  · exact ha_no.2.2.2.2.1
  · exact ha_no.2.2.2.2.2
  · exact ha_no.2.1
  · exact ha_no.2.2.1
  · exact ha_no.2.2.2.1
  · exact hb_no.2.2.2.2.1
  · exact hb_no.2.2.2.2.2
  · exact hb_no.2.1
  · exact hb_no.2.2.1
  · exact hb_no.2.2.2.1
  · exact hBind.2.2
  · exact fun h => hBind.1 h.symm
  · exact fun h => hBind.2.1 h.symm
  · exact hAind.2.2

/-- Set-level version of `fits_M1_of_33`: given `a ≠ b` and disjoint independent 3-sets `A, B`
isolated from `{a, b}` with some `u ∈ A` having `deg_B(u) ≤ 1`, `M1` fits. -/
private lemma fits_M1_of_iso_pair_33_deg1 (C : SimpleGraph (Fin 15))
    {a b : Fin 15} (hab : a ≠ b)
    {A B : Finset (Fin 15)} (hdisj : Disjoint A B)
    (hA3 : A.card = 3) (hB3 : B.card = 3)
    (haA : a ∉ A) (haB : a ∉ B) (hbA : b ∉ A) (hbB : b ∉ B)
    (hnoa : ∀ x ∈ A ∪ B, ¬ C.Adj a x) (hnob : ∀ x ∈ A ∪ B, ¬ C.Adj b x)
    (hAind : C.IsIndepSet (A : Set (Fin 15))) (hBind : C.IsIndepSet (B : Set (Fin 15)))
    {a0 : Fin 15} (ha0A : a0 ∈ A) (hdeg1 : (B.filter (C.Adj a0)).card ≤ 1) :
    Fits M1 C := by
  have hb0ex : ∃ b0 ∈ B, ∀ y ∈ B, C.Adj a0 y → y = b0 := by
    by_cases hne : (B.filter (C.Adj a0)).Nonempty
    · obtain ⟨b0, hb0f⟩ := hne
      refine ⟨b0, (Finset.mem_filter.mp hb0f).1, fun y hy hAdj => ?_⟩
      by_contra hyne
      have h2 : 2 ≤ (B.filter (C.Adj a0)).card :=
        Finset.one_lt_card.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hAdj⟩, b0, hb0f, hyne⟩
      omega
    · obtain ⟨b0, hb0B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      exact ⟨b0, hb0B, fun y hy hAdj => absurd ⟨y, Finset.mem_filter.mpr ⟨hy, hAdj⟩⟩ hne⟩
  obtain ⟨b0, hb0B, hb0uniq⟩ := hb0ex
  have hA2 : (A.erase a0).card = 2 := by rw [Finset.card_erase_of_mem ha0A, hA3]
  obtain ⟨a1, ha1e, a2, ha2e, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < (A.erase a0).card)
  have ha1A : a1 ∈ A := Finset.mem_of_mem_erase ha1e
  have ha2A : a2 ∈ A := Finset.mem_of_mem_erase ha2e
  have ha10 : a1 ≠ a0 := (Finset.mem_erase.mp ha1e).1
  have ha20 : a2 ≠ a0 := (Finset.mem_erase.mp ha2e).1
  have hB2 : (B.erase b0).card = 2 := by rw [Finset.card_erase_of_mem hb0B, hB3]
  obtain ⟨b1, hb1e, b2, hb2e, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < (B.erase b0).card)
  have hb1B : b1 ∈ B := Finset.mem_of_mem_erase hb1e
  have hb2B : b2 ∈ B := Finset.mem_of_mem_erase hb2e
  have hb10 : b1 ≠ b0 := (Finset.mem_erase.mp hb1e).1
  have hb20 : b2 ≠ b0 := (Finset.mem_erase.mp hb2e).1
  have hABne (x : Fin 15) (hx : x ∈ A) (y : Fin 15) (hy : y ∈ B) : x ≠ y :=
    fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hy)
  have haNeA (x : Fin 15) (hx : x ∈ A) : a ≠ x := fun h => haA (h ▸ hx)
  have haNeB (y : Fin 15) (hy : y ∈ B) : a ≠ y := fun h => haB (h ▸ hy)
  have hbNeA (x : Fin 15) (hx : x ∈ A) : b ≠ x := fun h => hbA (h ▸ hx)
  have hbNeB (y : Fin 15) (hy : y ∈ B) : b ≠ y := fun h => hbB (h ▸ hy)
  refine fits_M1_of_33 C (a := a) (b := b) (a0 := a0) (a1 := a1) (a2 := a2)
    (b0 := b0) (b1 := b1) (b2 := b2) ?_
    ⟨hnoa _ (Finset.mem_union_left _ ha0A), hnoa _ (Finset.mem_union_left _ ha1A),
     hnoa _ (Finset.mem_union_left _ ha2A), hnoa _ (Finset.mem_union_right _ hb0B),
     hnoa _ (Finset.mem_union_right _ hb1B), hnoa _ (Finset.mem_union_right _ hb2B)⟩
    ⟨hnob _ (Finset.mem_union_left _ ha0A), hnob _ (Finset.mem_union_left _ ha1A),
     hnob _ (Finset.mem_union_left _ ha2A), hnob _ (Finset.mem_union_right _ hb0B),
     hnob _ (Finset.mem_union_right _ hb1B), hnob _ (Finset.mem_union_right _ hb2B)⟩
    ⟨hAind ha0A ha1A ha10.symm, hAind ha0A ha2A ha20.symm, hAind ha1A ha2A ha12⟩
    ⟨hBind hb0B hb1B hb10.symm, hBind hb0B hb2B hb20.symm, hBind hb1B hb2B hb12⟩
    (fun h => hb10 (hb0uniq b1 hb1B h))
    (fun h => hb20 (hb0uniq b2 hb2B h))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨(haNeA _ ha0A).symm, (hbNeA _ ha0A).symm, hABne _ ha0A _ hb1B, hABne _ ha0A _ hb2B,
      ha10.symm, ha20.symm, hABne _ ha0A _ hb0B⟩,
    ⟨hab, haNeB _ hb1B, haNeB _ hb2B, haNeA _ ha1A, haNeA _ ha2A, haNeB _ hb0B⟩,
    ⟨hbNeB _ hb1B, hbNeB _ hb2B, hbNeA _ ha1A, hbNeA _ ha2A, hbNeB _ hb0B⟩,
    ⟨hb12, (hABne _ ha1A _ hb1B).symm, (hABne _ ha2A _ hb1B).symm, hb10⟩,
    ⟨(hABne _ ha1A _ hb2B).symm, (hABne _ ha2A _ hb2B).symm, hb20⟩,
    ⟨ha12, hABne _ ha1A _ hb0B⟩, hABne _ ha2A _ hb0B⟩

/-- 6-vertex low-edge lemma for `M1`: assuming `α(C) ≤ 5`, for ANY `a ≠ b` and 6-set `W` isolated
from `{a, b}` with `∑_{x ∈ W} deg_W(x) ≤ 8` (i.e. `e(W) ≤ 4`), EITHER `M1` fits OR `W = K_{1,3} + K_2`
(specifically, there exist adjacent `z1, z2 ∈ W` both of degree `1` in `W`, and `∑_{x ∈ W} deg_W(x) = 8`). -/
private lemma fits_M1_of_iso_pair_le4 (C : SimpleGraph (Fin 15)) (hTri : C.CliqueFree 3)
    (hNo6 : ¬ ∃ I : Finset (Fin 15), I.card = 6 ∧ C.IsIndepSet (I : Set (Fin 15)))
    {a b : Fin 15} (hab : a ≠ b)
    {W : Finset (Fin 15)} (hW6 : W.card = 6)
    (haW : a ∉ W) (hbW : b ∉ W)
    (hnoa : ∀ x ∈ W, ¬ C.Adj a x) (hnob : ∀ x ∈ W, ¬ C.Adj b x)
    (he4 : ∑ x ∈ W, (W.filter (C.Adj x)).card ≤ 8) :
    Fits M1 C ∨
    (∑ x ∈ W, (W.filter (C.Adj x)).card = 8 ∧
      ∃ z1 ∈ W, ∃ z2 ∈ W, C.Adj z1 z2 ∧
        (W.filter (C.Adj z1)).card = 1 ∧ (W.filter (C.Adj z2)).card = 1) := by
  -- First, W cannot contain a C_5 (which has 5 edges => degree sum ≥ 10 > 8)!
  have hbip : ∃ A B : Finset (Fin 15), A ∪ B = W ∧ Disjoint A B ∧
      C.IsIndepSet (A : Set (Fin 15)) ∧ C.IsIndepSet (B : Set (Fin 15)) := by
    rcases fin6_bipartite_or_C5 C hTri W hW6 with h | ⟨c, hcinj, hcW, hc01, hc12, hc23, hc34, hc40⟩
    · exact h
    · exfalso
      let S5 : Finset (Fin 15) := (Finset.univ : Finset (Fin 5)).image (fun i => c ⟨i.val, by omega⟩)
      have hS5sub : S5 ⊆ W := by
        intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hcW _
      have hS5card : S5.card = 5 := by
        rw [Finset.card_image_of_injective _ (fun i j hij => by
          have := congrArg Fin.val (hcinj hij); exact Fin.ext this)]
        simp
      have hdeg2 : ∀ x ∈ S5, 2 ≤ (W.filter (C.Adj x)).card := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        fin_cases i
        · exact Finset.one_lt_card.mpr ⟨c 1, Finset.mem_filter.mpr ⟨hcW _, hc01⟩,
            c 4, Finset.mem_filter.mpr ⟨hcW _, hc40.symm⟩, hcinj.ne (by decide)⟩
        · exact Finset.one_lt_card.mpr ⟨c 0, Finset.mem_filter.mpr ⟨hcW _, hc01.symm⟩,
            c 2, Finset.mem_filter.mpr ⟨hcW _, hc12⟩, hcinj.ne (by decide)⟩
        · exact Finset.one_lt_card.mpr ⟨c 1, Finset.mem_filter.mpr ⟨hcW _, hc12.symm⟩,
            c 3, Finset.mem_filter.mpr ⟨hcW _, hc23⟩, hcinj.ne (by decide)⟩
        · exact Finset.one_lt_card.mpr ⟨c 2, Finset.mem_filter.mpr ⟨hcW _, hc23.symm⟩,
            c 4, Finset.mem_filter.mpr ⟨hcW _, hc34⟩, hcinj.ne (by decide)⟩
        · exact Finset.one_lt_card.mpr ⟨c 3, Finset.mem_filter.mpr ⟨hcW _, hc34.symm⟩,
            c 0, Finset.mem_filter.mpr ⟨hcW _, hc40⟩, hcinj.ne (by decide)⟩
      have h10 : 10 ≤ ∑ x ∈ W, (W.filter (C.Adj x)).card := by
        calc 10 = ∑ _ ∈ S5, 2 := by rw [Finset.sum_const, hS5card]; rfl
          _ ≤ ∑ x ∈ S5, (W.filter (C.Adj x)).card := Finset.sum_le_sum hdeg2
          _ ≤ ∑ x ∈ W, (W.filter (C.Adj x)).card := Finset.sum_le_sum_of_subset hS5sub
      omega
  obtain ⟨A0, B0, hAB0, hdisj0, hAind0, hBind0⟩ := hbip
  -- WLOG A.card ≤ B.card
  suffices hsym : ∀ A B : Finset (Fin 15), A ∪ B = W → Disjoint A B →
      C.IsIndepSet (A : Set (Fin 15)) → C.IsIndepSet (B : Set (Fin 15)) → A.card ≤ B.card →
      Fits M1 C ∨ (∑ x ∈ W, (W.filter (C.Adj x)).card = 8 ∧
        ∃ z1 ∈ W, ∃ z2 ∈ W, C.Adj z1 z2 ∧
          (W.filter (C.Adj z1)).card = 1 ∧ (W.filter (C.Adj z2)).card = 1) by
    rcases le_total A0.card B0.card with hle | hle
    · exact hsym A0 B0 hAB0 hdisj0 hAind0 hBind0 hle
    · exact hsym B0 A0 (Finset.union_comm B0 A0 ▸ hAB0) hdisj0.symm hBind0 hAind0 hle
  intro A B hAB hdisj hAind hBind hAleB
  have hsumAB : A.card + B.card = 6 := by rw [← Finset.card_union_of_disjoint hdisj, hAB, hW6]
  have hB_le4 : B.card ≤ 4 := by
    by_contra hgt
    by_cases hB6 : B.card = 6
    · exact hNo6 ⟨B, hB6, hBind⟩
    · have hB5 : B.card = 5 := by omega
      have haB : a ∉ B := fun h => haW (hAB ▸ Finset.mem_union_right _ h)
      refine hNo6 ⟨insert a B, by rw [Finset.card_insert_of_notMem haB, hB5], ?_⟩
      intro x hx y hy hxy hadj
      rcases Finset.mem_insert.mp hx with rfl | hxB <;> rcases Finset.mem_insert.mp hy with rfl | hyB
      · exact hxy rfl
      · exact hnoa y (hAB ▸ Finset.mem_union_right _ hyB) hadj
      · exact hnoa x (hAB ▸ Finset.mem_union_right _ hxB) hadj.symm
      · exact hBind hxB hyB hxy hadj
  have hdeg_split : ∀ x ∈ A, W.filter (C.Adj x) = B.filter (C.Adj x) := by
    intro x hx; ext y; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hyW, hxy⟩
      rcases Finset.mem_union.mp (hAB.symm ▸ hyW) with hyA | hyB
      · exact absurd hxy (hAind hx hyA hxy.ne)
      · exact ⟨hyB, hxy⟩
    · rintro ⟨hyB, hxy⟩; exact ⟨hAB ▸ Finset.mem_union_right _ hyB, hxy⟩
  have hdeg_splitB : ∀ y ∈ B, W.filter (C.Adj y) = A.filter (C.Adj y) := by
    intro y hy; ext x; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hxW, hyx⟩
      rcases Finset.mem_union.mp (hAB.symm ▸ hxW) with hxA | hxB
      · exact ⟨hxA, hyx⟩
      · exact absurd hyx (hBind hy hxB hyx.ne)
    · rintro ⟨hxA, hyx⟩; exact ⟨hAB ▸ Finset.mem_union_left _ hxA, hyx⟩
  have hsumA_eq_sumB : ∑ x ∈ A, (B.filter (C.Adj x)).card = ∑ y ∈ B, (A.filter (C.Adj y)).card := by
    have h1 : ∑ x ∈ A, (B.filter (C.Adj x)).card = ((A ×ˢ B).filter (fun p => C.Adj p.1 p.2)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun x _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have h2 : ∑ y ∈ B, (A.filter (C.Adj y)).card = ((A ×ˢ B).filter (fun p => C.Adj p.1 p.2)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun y _ => by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_congr rfl fun x _ => by simp only [C.adj_comm]
    omega
  have hsumW_eq : ∑ x ∈ W, (W.filter (C.Adj x)).card = 2 * ∑ x ∈ A, (B.filter (C.Adj x)).card := by
    have h1 : ∑ x ∈ W, (W.filter (C.Adj x)).card = ∑ x ∈ A ∪ B, (W.filter (C.Adj x)).card := by rw [hAB]
    rw [h1, Finset.sum_union hdisj,
      Finset.sum_congr rfl (fun x hx => congrArg Finset.card (hdeg_split x hx)),
      Finset.sum_congr rfl (fun y hy => congrArg Finset.card (hdeg_splitB y hy)), hsumA_eq_sumB]
    omega
  have heAB : ∑ x ∈ A, (B.filter (C.Adj x)).card ≤ 4 := by omega
  have hA23 : A.card = 2 ∨ A.card = 3 := by omega
  rcases hA23 with hA2 | hA3
  · -- A.card = 2, B.card = 4
    have hB4 : B.card = 4 := by omega
    by_cases hiso : ∃ y ∈ B, (A.filter (C.Adj y)).card = 0
    · left
      obtain ⟨y0, hy0B, hy0deg⟩ := hiso
      have hy0noA : ∀ x ∈ A, ¬ C.Adj x y0 := fun x hx hxy => by
        have hpos : 0 < (A.filter (C.Adj y0)).card :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxy.symm⟩⟩
        omega
      let A' := insert y0 A
      let B' := B.erase y0
      have hy0A : y0 ∉ A := fun h => Finset.disjoint_left.mp hdisj h hy0B
      have hA'B' : A' ∪ B' = W := by
        rw [← hAB]; ext z; simp only [A', B', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        by_cases hz : z = y0
        · subst hz; simp [hy0B]
        · simp [hz]
      refine fits_M1_of_iso_pair_33_deg1 C hab
        (Finset.disjoint_left.mpr fun z hzA' hzB' => by
          rcases Finset.mem_insert.mp hzA' with rfl | hzA
          · exact (Finset.mem_erase.mp hzB').1 rfl
          · exact Finset.disjoint_left.mp hdisj hzA (Finset.mem_of_mem_erase hzB'))
        (by rw [Finset.card_insert_of_notMem hy0A, hA2])
        (by rw [Finset.card_erase_of_mem hy0B, hB4])
        (fun h => haW (hA'B' ▸ Finset.mem_union_left _ h))
        (fun h => haW (hA'B' ▸ Finset.mem_union_right _ h))
        (fun h => hbW (hA'B' ▸ Finset.mem_union_left _ h))
        (fun h => hbW (hA'B' ▸ Finset.mem_union_right _ h))
        (fun x hx => hnoa x (hA'B' ▸ hx)) (fun x hx => hnob x (hA'B' ▸ hx))
        (fun x hx y hy hxy hadj => by
          rcases Finset.mem_insert.mp hx with rfl | hxA <;> rcases Finset.mem_insert.mp hy with rfl | hyA
          · exact hxy rfl
          · exact hy0noA y hyA hadj.symm
          · exact hy0noA x hxA hadj
          · exact hAind hxA hyA hxy hadj)
        (fun x hx y hy hxy hadj => hBind (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy hadj)
        (Finset.mem_insert_self y0 A) ?_
      have h0 : B'.filter (C.Adj y0) = ∅ := Finset.filter_eq_empty_iff.mpr fun y hy =>
        hBind hy0B (Finset.mem_of_mem_erase hy) (Finset.mem_erase.mp hy).1.symm
      rw [h0]; simp
    · push Not at hiso
      have hBge1 : ∀ y ∈ B, 1 ≤ (A.filter (C.Adj y)).card := fun y hy => Nat.pos_of_ne_zero (hiso y hy)
      have hsumB4 : ∑ y ∈ B, (A.filter (C.Adj y)).card = 4 := by
        have h4 : 4 ≤ ∑ y ∈ B, (A.filter (C.Adj y)).card := by
          calc 4 = ∑ _ ∈ B, 1 := by rw [Finset.sum_const, hB4]; rfl
            _ ≤ ∑ y ∈ B, (A.filter (C.Adj y)).card := Finset.sum_le_sum hBge1
        omega
      have hBeq1 : ∀ y ∈ B, (A.filter (C.Adj y)).card = 1 := fun y hy => by
        by_contra hne
        have hge2 : 2 ≤ (A.filter (C.Adj y)).card := by have := hBge1 y hy; omega
        have hgt4 : 5 ≤ ∑ z ∈ B, (A.filter (C.Adj z)).card := by
          rw [← Finset.add_sum_erase _ _ hy]
          have hrest : 3 ≤ ∑ z ∈ B.erase y, (A.filter (C.Adj z)).card := by
            calc 3 = ∑ _ ∈ B.erase y, 1 := by rw [Finset.sum_const, Finset.card_erase_of_mem hy, hB4]; rfl
              _ ≤ ∑ z ∈ B.erase y, (A.filter (C.Adj z)).card := Finset.sum_le_sum fun z hz => hBge1 z (Finset.mem_of_mem_erase hz)
          omega
        omega
      obtain ⟨p1, hp1A, p2, hp2A, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
      have hAeq : A = {p1, p2} := Finset.eq_of_subset_of_card_le
        (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
        (by rw [Finset.card_pair hp12, hA2]) |>.symm
      have hp12_sum : (B.filter (C.Adj p1)).card + (B.filter (C.Adj p2)).card = 4 := by
        have h1 : ∑ x ∈ A, (B.filter (C.Adj x)).card = (B.filter (C.Adj p1)).card + (B.filter (C.Adj p2)).card := by
          rw [hAeq, Finset.sum_pair hp12]
        omega
      have hdisjN : Disjoint (B.filter (C.Adj p1)) (B.filter (C.Adj p2)) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        have h2 : 2 ≤ (A.filter (C.Adj y)).card := Finset.one_lt_card.mpr
          ⟨p1, Finset.mem_filter.mpr ⟨hp1A, (Finset.mem_filter.mp hy1).2.symm⟩,
           p2, Finset.mem_filter.mpr ⟨hp2A, (Finset.mem_filter.mp hy2).2.symm⟩, hp12⟩
        have := hBeq1 y (Finset.mem_filter.mp hy1).1; omega
      have hunionN : B.filter (C.Adj p1) ∪ B.filter (C.Adj p2) = B := by
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        · rw [Finset.card_union_of_disjoint hdisjN, hp12_sum, hB4]
      by_cases hp1_0 : (B.filter (C.Adj p1)).card = 0
      · exfalso
        have hp1noB : ∀ y ∈ B, ¬ C.Adj p1 y := fun y hy h => by
          have : 0 < (B.filter (C.Adj p1)).card := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, h⟩⟩
          omega
        have hp1B : p1 ∉ B := fun h => Finset.disjoint_left.mp hdisj hp1A h
        have ha1 : a ∉ insert p1 B := fun h => by
          rcases Finset.mem_insert.mp h with rfl | hB
          · exact haW (hAB ▸ Finset.mem_union_left _ hp1A)
          · exact haW (hAB ▸ Finset.mem_union_right _ hB)
        refine hNo6 ⟨insert a (insert p1 B), by rw [Finset.card_insert_of_notMem ha1, Finset.card_insert_of_notMem hp1B, hB4], ?_⟩
        intro x hx y hy hxy hadj
        simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with rfl | rfl | hxB <;> rcases hy with rfl | rfl | hyB
        · exact hxy rfl
        · exact hnoa _ (hAB ▸ Finset.mem_union_left _ hp1A) hadj
        · exact hnoa y (hAB ▸ Finset.mem_union_right _ hyB) hadj
        · exact hnoa _ (hAB ▸ Finset.mem_union_left _ hp1A) hadj.symm
        · exact hxy rfl
        · exact hp1noB y hyB hadj
        · exact hnoa x (hAB ▸ Finset.mem_union_right _ hxB) hadj.symm
        · exact hp1noB x hxB hadj.symm
        · exact hBind hxB hyB hxy hadj
      · by_cases hp2_0 : (B.filter (C.Adj p2)).card = 0
        · exfalso
          have hp2noB : ∀ y ∈ B, ¬ C.Adj p2 y := fun y hy h => by
            have : 0 < (B.filter (C.Adj p2)).card := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, h⟩⟩
            omega
          have hp2B : p2 ∉ B := fun h => Finset.disjoint_left.mp hdisj hp2A h
          have ha2 : a ∉ insert p2 B := fun h => by
            rcases Finset.mem_insert.mp h with rfl | hB
            · exact haW (hAB ▸ Finset.mem_union_left _ hp2A)
            · exact haW (hAB ▸ Finset.mem_union_right _ hB)
          refine hNo6 ⟨insert a (insert p2 B), by rw [Finset.card_insert_of_notMem ha2, Finset.card_insert_of_notMem hp2B, hB4], ?_⟩
          intro x hx y hy hxy hadj
          simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
          rcases hx with rfl | rfl | hxB <;> rcases hy with rfl | rfl | hyB
          · exact hxy rfl
          · exact hnoa _ (hAB ▸ Finset.mem_union_left _ hp2A) hadj
          · exact hnoa y (hAB ▸ Finset.mem_union_right _ hyB) hadj
          · exact hnoa _ (hAB ▸ Finset.mem_union_left _ hp2A) hadj.symm
          · exact hxy rfl
          · exact hp2noB y hyB hadj
          · exact hnoa x (hAB ▸ Finset.mem_union_right _ hxB) hadj.symm
          · exact hp2noB x hxB hadj.symm
          · exact hBind hxB hyB hxy hadj
        · by_cases hp1_2 : (B.filter (C.Adj p1)).card = 2
          · -- 2 P_3: swap p2 with N_B(p2)! A' = insert p1 N_B(p2), B' = insert p2 N_B(p1)
            left
            let N1 := B.filter (C.Adj p1)
            let N2 := B.filter (C.Adj p2)
            have hN2card : N2.card = 2 := by change (B.filter (C.Adj p2)).card = 2; omega
            let A' := insert p1 N2
            let B' := insert p2 N1
            have hp1N2 : p1 ∉ N2 := fun h => Finset.disjoint_left.mp hdisj hp1A (Finset.mem_filter.mp h).1
            have hp2N1 : p2 ∉ N1 := fun h => Finset.disjoint_left.mp hdisj hp2A (Finset.mem_filter.mp h).1
            have hA'B' : A' ∪ B' = W := by
              rw [← hAB, hAeq, ← hunionN]
              ext z; simp only [A', B', N1, N2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            obtain ⟨y2, hy2N2⟩ := Finset.card_pos.mp (by omega : 0 < N2.card)
            refine fits_M1_of_iso_pair_33_deg1 C hab
              (Finset.disjoint_left.mpr fun z hzA' hzB' => by
                rcases Finset.mem_insert.mp hzA' with rfl | hz2 <;> rcases Finset.mem_insert.mp hzB' with rfl | hz1
                · exact hp12 rfl
                · exact Finset.disjoint_left.mp hdisj hp1A (Finset.mem_filter.mp hz1).1
                · exact Finset.disjoint_left.mp hdisj hp2A (Finset.mem_filter.mp hz2).1
                · exact Finset.disjoint_left.mp hdisjN hz1 hz2)
              (by rw [Finset.card_insert_of_notMem hp1N2, hN2card])
              (by rw [Finset.card_insert_of_notMem hp2N1, hp1_2])
              (fun h => haW (hA'B' ▸ Finset.mem_union_left _ h))
              (fun h => haW (hA'B' ▸ Finset.mem_union_right _ h))
              (fun h => hbW (hA'B' ▸ Finset.mem_union_left _ h))
              (fun h => hbW (hA'B' ▸ Finset.mem_union_right _ h))
              (fun x hx => hnoa x (hA'B' ▸ hx)) (fun x hx => hnob x (hA'B' ▸ hx))
              (fun x hx y hy hxy hadj => by
                rcases Finset.mem_insert.mp hx with rfl | hx2 <;> rcases Finset.mem_insert.mp hy with rfl | hy2
                · exact hxy rfl
                · exact Finset.disjoint_left.mp hdisjN (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy2).1, hadj⟩) hy2
                · exact Finset.disjoint_left.mp hdisjN (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx2).1, hadj.symm⟩) hx2
                · exact hBind (Finset.mem_filter.mp hx2).1 (Finset.mem_filter.mp hy2).1 hxy hadj)
              (fun x hx y hy hxy hadj => by
                rcases Finset.mem_insert.mp hx with rfl | hx1 <;> rcases Finset.mem_insert.mp hy with rfl | hy1
                · exact hxy rfl
                · exact Finset.disjoint_left.mp hdisjN hy1 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy1).1, hadj⟩)
                · exact Finset.disjoint_left.mp hdisjN hx1 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx1).1, hadj.symm⟩)
                · exact hBind (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hy1).1 hxy hadj)
              (Finset.mem_insert_of_mem hy2N2) ?_
            have hsub : B'.filter (C.Adj y2) ⊆ {p2} := by
              intro z hz
              obtain ⟨hzB', hy2z⟩ := Finset.mem_filter.mp hz
              rcases Finset.mem_insert.mp hzB' with rfl | hz1
              · exact Finset.mem_singleton_self _
              · exact absurd hy2z (hBind (Finset.mem_filter.mp hy2N2).1 (Finset.mem_filter.mp hz1).1 hy2z.ne)
            exact (Finset.card_le_card hsub).trans (by simp)
          · -- K_{1,3} + K_2! Either deg_B(p1) = 1 or deg_B(p2) = 1
            right
            refine ⟨by omega, ?_⟩
            have h1or1 : (B.filter (C.Adj p1)).card = 1 ∨ (B.filter (C.Adj p2)).card = 1 := by omega
            rcases h1or1 with h1 | h1
            · obtain ⟨q1, hq1⟩ := Finset.card_eq_one.mp h1
              have hq1m : q1 ∈ B.filter (C.Adj p1) := hq1 ▸ Finset.mem_singleton_self q1
              exact ⟨p1, hAB ▸ Finset.mem_union_left _ hp1A,
                q1, hAB ▸ Finset.mem_union_right _ (Finset.mem_filter.mp hq1m).1,
                (Finset.mem_filter.mp hq1m).2,
                by rw [hdeg_split p1 hp1A, h1],
                by rw [hdeg_splitB q1 (Finset.mem_filter.mp hq1m).1, hBeq1 q1 (Finset.mem_filter.mp hq1m).1]⟩
            · obtain ⟨q2, hq2⟩ := Finset.card_eq_one.mp h1
              have hq2m : q2 ∈ B.filter (C.Adj p2) := hq2 ▸ Finset.mem_singleton_self q2
              exact ⟨p2, hAB ▸ Finset.mem_union_left _ hp2A,
                q2, hAB ▸ Finset.mem_union_right _ (Finset.mem_filter.mp hq2m).1,
                (Finset.mem_filter.mp hq2m).2,
                by rw [hdeg_split p2 hp2A, h1],
                by rw [hdeg_splitB q2 (Finset.mem_filter.mp hq2m).1, hBeq1 q2 (Finset.mem_filter.mp hq2m).1]⟩
  · -- A.card = 3, B.card = 3: ∑_{x ∈ A} deg_B(x) ≤ 4 => some x ∈ A has deg_B(x) ≤ 1!
    left
    have hB3 : B.card = 3 := by omega
    have hex1 : ∃ x ∈ A, (B.filter (C.Adj x)).card ≤ 1 := by
      by_contra hall; push Not at hall
      have h6 : 6 ≤ ∑ x ∈ A, (B.filter (C.Adj x)).card := by
        calc 6 = ∑ _ ∈ A, 2 := by rw [Finset.sum_const, hA3]; rfl
          _ ≤ ∑ x ∈ A, (B.filter (C.Adj x)).card := Finset.sum_le_sum hall
      omega
    obtain ⟨a0, ha0A, ha0deg⟩ := hex1
    exact fits_M1_of_iso_pair_33_deg1 C hab hdisj hA3 hB3
      (fun h => haW (hAB ▸ Finset.mem_union_left _ h))
      (fun h => haW (hAB ▸ Finset.mem_union_right _ h))
      (fun h => hbW (hAB ▸ Finset.mem_union_left _ h))
      (fun h => hbW (hAB ▸ Finset.mem_union_right _ h))
      (fun x hx => hnoa x (hAB ▸ hx)) (fun x hx => hnob x (hAB ▸ hx))
      hAind hBind ha0A ha0deg

/-- Every 7-vertex triangle-free set `W` is bipartite, contains a `C_5`, or contains a `C_7`. -/
private lemma fin7_bipartite_or_C5_or_C7 (C : SimpleGraph (Fin 15)) (hTri : C.CliqueFree 3)
    (W : Finset (Fin 15)) (hW7 : W.card = 7) :
    (∃ A B : Finset (Fin 15), A ∪ B = W ∧ Disjoint A B ∧
      C.IsIndepSet (A : Set (Fin 15)) ∧ C.IsIndepSet (B : Set (Fin 15))) ∨
    (∃ c : Fin 5 → Fin 15, Function.Injective c ∧ (∀ i, c i ∈ W) ∧
      C.Adj (c 0) (c 1) ∧ C.Adj (c 1) (c 2) ∧ C.Adj (c 2) (c 3) ∧
      C.Adj (c 3) (c 4) ∧ C.Adj (c 4) (c 0)) ∨
    (∃ c : Fin 7 → Fin 15, Function.Injective c ∧ (∀ i, c i ∈ W) ∧
      C.Adj (c 0) (c 1) ∧ C.Adj (c 1) (c 2) ∧ C.Adj (c 2) (c 3) ∧
      C.Adj (c 3) (c 4) ∧ C.Adj (c 4) (c 5) ∧ C.Adj (c 5) (c 6) ∧ C.Adj (c 6) (c 0)) := by
  obtain ⟨u, huW⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  have hW6 : (W.erase u).card = 6 := by rw [Finset.card_erase_of_mem huW, hW7]
  rcases fin6_bipartite_or_C5 C hTri (W.erase u) hW6 with
      ⟨A, B, hAB, hdisj, hAind, hBind⟩ | ⟨c, hcinj, hcW, hc01, hc12, hc23, hc34, hc40⟩
  · -- W.erase u is bipartite (A, B). Run 5-step BFS from S0 = N_A(u).
    let S0 := A.filter (C.Adj u)
    let S1 := B.filter (fun b => ∃ a ∈ S0, C.Adj a b)
    let S2 := S0 ∪ A.filter (fun a => ∃ b ∈ S1, C.Adj b a)
    let S3 := S1 ∪ B.filter (fun b => ∃ a ∈ S2, C.Adj a b)
    let S4 := S2 ∪ A.filter (fun a => ∃ b ∈ S3, C.Adj b a)
    let S5 := S3 ∪ B.filter (fun b => ∃ a ∈ S4, C.Adj a b)
    have hS0A : S0 ⊆ A := Finset.filter_subset _ _
    have hS1B : S1 ⊆ B := Finset.filter_subset _ _
    have hS2A : S2 ⊆ A := Finset.union_subset hS0A (Finset.filter_subset _ _)
    have hS3B : S3 ⊆ B := Finset.union_subset hS1B (Finset.filter_subset _ _)
    have hS4A : S4 ⊆ A := Finset.union_subset hS2A (Finset.filter_subset _ _)
    have hS5B : S5 ⊆ B := Finset.union_subset hS3B (Finset.filter_subset _ _)
    have hS02 : S0 ⊆ S2 := Finset.subset_union_left
    have hS24 : S2 ⊆ S4 := Finset.subset_union_left
    have hS13 : S1 ⊆ S3 := Finset.subset_union_left
    have hS35 : S3 ⊆ S5 := Finset.subset_union_left
    have hAsubW : A ⊆ W.erase u := hAB ▸ Finset.subset_union_left
    have hBsubW : B ⊆ W.erase u := hAB ▸ Finset.subset_union_right
    have huA : u ∉ A := fun h => (Finset.mem_erase.mp (hAsubW h)).1 rfl
    have huB : u ∉ B := fun h => (Finset.mem_erase.mp (hBsubW h)).1 rfl
    by_cases hhit : ∃ b ∈ S5, C.Adj u b
    · obtain ⟨b, hbS5, hub⟩ := hhit
      by_cases hb1 : b ∈ S1
      · obtain ⟨_, a0, ha0S0, ha0b⟩ := Finset.mem_filter.mp hb1
        exact absurd (no_tri C hTri (Finset.mem_filter.mp ha0S0).2 ha0b hub.symm) id
      · by_cases hb3 : b ∈ S3
        · -- b ∈ S3 \ S1 => C_5!
          have hb3' : b ∈ B.filter (fun b => ∃ a ∈ S2, C.Adj a b) := by
            rcases Finset.mem_union.mp hb3 with h | h
            · exact absurd h hb1
            · exact h
          obtain ⟨hbB, a1, ha1S2, ha1b⟩ := Finset.mem_filter.mp hb3'
          have ha1not0 : a1 ∉ S0 := fun h => hb1 (Finset.mem_filter.mpr ⟨hbB, a1, h, ha1b⟩)
          have ha1' : a1 ∈ A.filter (fun a => ∃ b ∈ S1, C.Adj b a) := by
            rcases Finset.mem_union.mp ha1S2 with h | h
            · exact absurd h ha1not0
            · exact h
          obtain ⟨ha1A, b1, hb1S1, hb1a1⟩ := Finset.mem_filter.mp ha1'
          obtain ⟨hb1B, a0, ha0S0, ha0b1⟩ := Finset.mem_filter.mp hb1S1
          obtain ⟨ha0A, hua0⟩ := Finset.mem_filter.mp ha0S0
          right; left
          let c : Fin 5 → Fin 15
            | 0 => u | 1 => a0 | 2 => b1 | 3 => a1 | 4 => b
          refine ⟨c, ?_, ?_, hua0, ha0b1, hb1a1, ha1b, hub.symm⟩
          · have ha01 : a0 ≠ a1 := fun h => ha1not0 (h ▸ ha0S0)
            have hb1b : b1 ≠ b := fun h => hb1 (h ▸ hb1S1)
            have huNeA (x : Fin 15) (hx : x ∈ A) : u ≠ x := fun h => huA (h ▸ hx)
            have huNeB (y : Fin 15) (hy : y ∈ B) : u ≠ y := fun h => huB (h ▸ hy)
            have hABne (x : Fin 15) (hx : x ∈ A) (y : Fin 15) (hy : y ∈ B) : x ≠ y :=
              fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hy)
            intro i j hij
            fin_cases i <;> fin_cases j <;> dsimp only [c] at hij
            all_goals
              first
              | rfl
              | exact absurd hij (huNeA _ ha0A) | exact absurd hij.symm (huNeA _ ha0A)
              | exact absurd hij (huNeA _ ha1A) | exact absurd hij.symm (huNeA _ ha1A)
              | exact absurd hij (huNeB _ hb1B) | exact absurd hij.symm (huNeB _ hb1B)
              | exact absurd hij (huNeB _ hbB) | exact absurd hij.symm (huNeB _ hbB)
              | exact absurd hij ha01 | exact absurd hij.symm ha01
              | exact absurd hij hb1b | exact absurd hij.symm hb1b
              | exact absurd hij (hABne _ ha0A _ hb1B) | exact absurd hij.symm (hABne _ ha0A _ hb1B)
              | exact absurd hij (hABne _ ha0A _ hbB) | exact absurd hij.symm (hABne _ ha0A _ hbB)
              | exact absurd hij (hABne _ ha1A _ hb1B) | exact absurd hij.symm (hABne _ ha1A _ hb1B)
              | exact absurd hij (hABne _ ha1A _ hbB) | exact absurd hij.symm (hABne _ ha1A _ hbB)
          · intro i; fin_cases i
            · exact huW
            · exact Finset.mem_of_mem_erase (hAsubW ha0A)
            · exact Finset.mem_of_mem_erase (hBsubW hb1B)
            · exact Finset.mem_of_mem_erase (hAsubW ha1A)
            · exact Finset.mem_of_mem_erase (hBsubW hbB)
        · -- b ∈ S5 \ S3 => C_7!
          have hb5' : b ∈ B.filter (fun b => ∃ a ∈ S4, C.Adj a b) := by
            rcases Finset.mem_union.mp hbS5 with h | h
            · exact absurd h hb3
            · exact h
          obtain ⟨hbB, a2, ha2S4, ha2b⟩ := Finset.mem_filter.mp hb5'
          have ha2not2 : a2 ∉ S2 := fun h => hb3 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbB, a2, h, ha2b⟩))
          have ha2' : a2 ∈ A.filter (fun a => ∃ b ∈ S3, C.Adj b a) := by
            rcases Finset.mem_union.mp ha2S4 with h | h
            · exact absurd h ha2not2
            · exact h
          obtain ⟨ha2A, b2, hb2S3, hb2a2⟩ := Finset.mem_filter.mp ha2'
          have hb2not1 : b2 ∉ S1 := fun h => ha2not2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha2A, b2, h, hb2a2⟩))
          have hb2' : b2 ∈ B.filter (fun b => ∃ a ∈ S2, C.Adj a b) := by
            rcases Finset.mem_union.mp hb2S3 with h | h
            · exact absurd h hb2not1
            · exact h
          obtain ⟨hb2B, a1, ha1S2, ha1b2⟩ := Finset.mem_filter.mp hb2'
          have ha1not0 : a1 ∉ S0 := fun h => hb2not1 (Finset.mem_filter.mpr ⟨hb2B, a1, h, ha1b2⟩)
          have ha1' : a1 ∈ A.filter (fun a => ∃ b ∈ S1, C.Adj b a) := by
            rcases Finset.mem_union.mp ha1S2 with h | h
            · exact absurd h ha1not0
            · exact h
          obtain ⟨ha1A, b1, hb1S1, hb1a1⟩ := Finset.mem_filter.mp ha1'
          obtain ⟨hb1B, a0, ha0S0, ha0b1⟩ := Finset.mem_filter.mp hb1S1
          obtain ⟨ha0A, hua0⟩ := Finset.mem_filter.mp ha0S0
          right; right
          let c : Fin 7 → Fin 15
            | 0 => u | 1 => a0 | 2 => b1 | 3 => a1 | 4 => b2 | 5 => a2 | 6 => b
          refine ⟨c, ?_, ?_, hua0, ha0b1, hb1a1, ha1b2, hb2a2, ha2b, hub.symm⟩
          · have ha01 : a0 ≠ a1 := fun h => ha1not0 (h ▸ ha0S0)
            have ha02 : a0 ≠ a2 := fun h => ha2not2 (h ▸ hS02 ha0S0)
            have ha12 : a1 ≠ a2 := fun h => ha2not2 (h ▸ ha1S2)
            have hb12 : b1 ≠ b2 := fun h => hb2not1 (h ▸ hb1S1)
            have hb1b : b1 ≠ b := fun h => hb3 (h ▸ hS13 hb1S1)
            have hb2b : b2 ≠ b := fun h => hb3 (h ▸ hb2S3)
            have huNeA (x : Fin 15) (hx : x ∈ A) : u ≠ x := fun h => huA (h ▸ hx)
            have huNeB (y : Fin 15) (hy : y ∈ B) : u ≠ y := fun h => huB (h ▸ hy)
            have hABne (x : Fin 15) (hx : x ∈ A) (y : Fin 15) (hy : y ∈ B) : x ≠ y :=
              fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hy)
            intro i j hij
            fin_cases i <;> fin_cases j <;> dsimp only [c] at hij
            all_goals
              first
              | rfl
              | exact absurd hij (huNeA _ ha0A) | exact absurd hij.symm (huNeA _ ha0A)
              | exact absurd hij (huNeA _ ha1A) | exact absurd hij.symm (huNeA _ ha1A)
              | exact absurd hij (huNeA _ ha2A) | exact absurd hij.symm (huNeA _ ha2A)
              | exact absurd hij (huNeB _ hb1B) | exact absurd hij.symm (huNeB _ hb1B)
              | exact absurd hij (huNeB _ hb2B) | exact absurd hij.symm (huNeB _ hb2B)
              | exact absurd hij (huNeB _ hbB) | exact absurd hij.symm (huNeB _ hbB)
              | exact absurd hij ha01 | exact absurd hij.symm ha01
              | exact absurd hij ha02 | exact absurd hij.symm ha02
              | exact absurd hij ha12 | exact absurd hij.symm ha12
              | exact absurd hij hb12 | exact absurd hij.symm hb12
              | exact absurd hij hb1b | exact absurd hij.symm hb1b
              | exact absurd hij hb2b | exact absurd hij.symm hb2b
              | exact absurd hij (hABne _ ha0A _ hb1B) | exact absurd hij.symm (hABne _ ha0A _ hb1B)
              | exact absurd hij (hABne _ ha0A _ hb2B) | exact absurd hij.symm (hABne _ ha0A _ hb2B)
              | exact absurd hij (hABne _ ha0A _ hbB) | exact absurd hij.symm (hABne _ ha0A _ hbB)
              | exact absurd hij (hABne _ ha1A _ hb1B) | exact absurd hij.symm (hABne _ ha1A _ hb1B)
              | exact absurd hij (hABne _ ha1A _ hb2B) | exact absurd hij.symm (hABne _ ha1A _ hb2B)
              | exact absurd hij (hABne _ ha1A _ hbB) | exact absurd hij.symm (hABne _ ha1A _ hbB)
              | exact absurd hij (hABne _ ha2A _ hb1B) | exact absurd hij.symm (hABne _ ha2A _ hb1B)
              | exact absurd hij (hABne _ ha2A _ hb2B) | exact absurd hij.symm (hABne _ ha2A _ hb2B)
              | exact absurd hij (hABne _ ha2A _ hbB) | exact absurd hij.symm (hABne _ ha2A _ hbB)
          · intro i; fin_cases i
            · exact huW
            · exact Finset.mem_of_mem_erase (hAsubW ha0A)
            · exact Finset.mem_of_mem_erase (hBsubW hb1B)
            · exact Finset.mem_of_mem_erase (hAsubW ha1A)
            · exact Finset.mem_of_mem_erase (hBsubW hb2B)
            · exact Finset.mem_of_mem_erase (hAsubW ha2A)
            · exact Finset.mem_of_mem_erase (hBsubW hbB)
    · -- No edge from u to S5: flip (S4, S5) and put u in A'!
      push Not at hhit
      left
      have hno_S4_B : ∀ a ∈ S4, ∀ b ∈ B \ S5, ¬ C.Adj a b := fun a ha b hb hadj =>
        (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, a, ha, hadj⟩))
      have hno_S5_A : ∀ b ∈ S5, ∀ a ∈ A \ S4, ¬ C.Adj b a := by
        intro b hb a ha hadj
        have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
        have haNot4 : a ∉ S4 := (Finset.mem_sdiff.mp ha).2
        have hbNot3 : b ∉ S3 := fun h => haNot4 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haA, b, h, hadj⟩))
        have hb5' : b ∈ B.filter (fun b => ∃ a ∈ S4, C.Adj a b) := by
          rcases Finset.mem_union.mp hb with h | h
          · exact absurd h hbNot3
          · exact h
        obtain ⟨_, a2, ha2S4, ha2b⟩ := Finset.mem_filter.mp hb5'
        have ha2not2 : a2 ∉ S2 := fun h => hbNot3 (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb5').1, a2, h, ha2b⟩))
        have ha2' : a2 ∈ A.filter (fun a => ∃ b ∈ S3, C.Adj b a) := by
          rcases Finset.mem_union.mp ha2S4 with h | h
          · exact absurd h ha2not2
          · exact h
        obtain ⟨_, b2, hb2S3, hb2a2⟩ := Finset.mem_filter.mp ha2'
        have hb2not1 : b2 ∉ S1 := fun h => ha2not2 (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha2').1, b2, h, hb2a2⟩))
        have hb2' : b2 ∈ B.filter (fun b => ∃ a ∈ S2, C.Adj a b) := by
          rcases Finset.mem_union.mp hb2S3 with h | h
          · exact absurd h hb2not1
          · exact h
        obtain ⟨_, a1, ha1S2, ha1b2⟩ := Finset.mem_filter.mp hb2'
        have ha1not0 : a1 ∉ S0 := fun h => hb2not1 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb2').1, a1, h, ha1b2⟩)
        have ha1' : a1 ∈ A.filter (fun a => ∃ b ∈ S1, C.Adj b a) := by
          rcases Finset.mem_union.mp ha1S2 with h | h
          · exact absurd h ha1not0
          · exact h
        obtain ⟨_, b1, hb1S1, _⟩ := Finset.mem_filter.mp ha1'
        obtain ⟨_, a0, ha0S0, _⟩ := Finset.mem_filter.mp hb1S1
        have hS0pos : 1 ≤ S0.card := Finset.card_pos.mpr ⟨a0, ha0S0⟩
        have hS2ge2 : 2 ≤ S2.card := by
          have : S0.card < S2.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hS02, fun h => ha1not0 (h ▸ ha1S2)⟩)
          omega
        have hS4ge3 : 3 ≤ S4.card := by
          have : S2.card < S4.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hS24, fun h => ha2not2 (h ▸ ha2S4)⟩)
          omega
        have hS1pos : 1 ≤ S1.card := Finset.card_pos.mpr ⟨b1, hb1S1⟩
        have hS3ge2 : 2 ≤ S3.card := by
          have : S1.card < S3.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hS13, fun h => hb2not1 (h ▸ hb2S3)⟩)
          omega
        have hS5ge3 : 3 ≤ S5.card := by
          have : S3.card < S5.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hS35, fun h => hbNot3 (h ▸ hb)⟩)
          omega
        have hA4 : S4.card < A.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hS4A, fun h => haNot4 (h ▸ haA)⟩)
        have hB5 : S5.card ≤ B.card := Finset.card_le_card hS5B
        have hABcard : A.card + B.card = 6 := by rw [← Finset.card_union_of_disjoint hdisj, hAB, hW6]
        omega
      let A' := insert u ((A \ S4) ∪ S5)
      let B' := (B \ S5) ∪ S4
      refine ⟨A', B', ?_, ?_, ?_, ?_⟩
      · ext z; simp only [A', B', Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff]
        constructor
        · rintro ((rfl | ⟨hzA, _⟩ | hz5) | (⟨hzB, _⟩ | hz4))
          · exact huW
          · exact Finset.mem_of_mem_erase (hAsubW hzA)
          · exact Finset.mem_of_mem_erase (hBsubW (hS5B hz5))
          · exact Finset.mem_of_mem_erase (hBsubW hzB)
          · exact Finset.mem_of_mem_erase (hAsubW (hS4A hz4))
        · intro hzW
          by_cases hzu : z = u
          · exact Or.inl (Or.inl hzu)
          · rcases Finset.mem_union.mp (hAB.symm ▸ Finset.mem_erase.mpr ⟨hzu, hzW⟩) with hzA | hzB
            · by_cases h4 : z ∈ S4
              · exact Or.inr (Or.inr h4)
              · exact Or.inl (Or.inr (Or.inl ⟨hzA, h4⟩))
            · by_cases h5 : z ∈ S5
              · exact Or.inl (Or.inr (Or.inr h5))
              · exact Or.inr (Or.inl ⟨hzB, h5⟩)
      · rw [Finset.disjoint_left]
        intro z hzA' hzB'
        have hz1 : z = u ∨ z ∈ A \ S4 ∨ z ∈ S5 := by simpa [A', Finset.mem_insert, Finset.mem_union] using hzA'
        rcases hz1 with rfl | hzAS | hz5 <;> rcases Finset.mem_union.mp hzB' with hzBS | hz4
        · exact huB (Finset.mem_sdiff.mp hzBS).1
        · exact huA (hS4A hz4)
        · exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp hzAS).1 (Finset.mem_sdiff.mp hzBS).1
        · exact (Finset.mem_sdiff.mp hzAS).2 hz4
        · exact (Finset.mem_sdiff.mp hzBS).2 hz5
        · exact Finset.disjoint_left.mp hdisj (hS4A hz4) (hS5B hz5)
      · intro x hx y hy hxy hadj
        have hx1 : x = u ∨ x ∈ A \ S4 ∨ x ∈ S5 := by simpa [A', Finset.mem_insert, Finset.mem_union] using hx
        have hy1 : y = u ∨ y ∈ A \ S4 ∨ y ∈ S5 := by simpa [A', Finset.mem_insert, Finset.mem_union] using hy
        rcases hx1 with rfl | hxA | hx5 <;> rcases hy1 with rfl | hyA | hy5
        · exact hxy rfl
        · exact (Finset.mem_sdiff.mp hyA).2 (hS24 (hS02 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hyA).1, hadj⟩)))
        · exact hhit y hy5 hadj
        · exact (Finset.mem_sdiff.mp hxA).2 (hS24 (hS02 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxA).1, hadj.symm⟩)))
        · exact hAind (Finset.mem_sdiff.mp hxA).1 (Finset.mem_sdiff.mp hyA).1 hxy hadj
        · exact hno_S5_A y hy5 x hxA hadj.symm
        · exact hhit x hx5 hadj.symm
        · exact hno_S5_A x hx5 y hyA hadj
        · exact hBind (hS5B hx5) (hS5B hy5) hxy hadj
      · intro x hx y hy hxy hadj
        rcases Finset.mem_union.mp hx with hxB | hx4 <;> rcases Finset.mem_union.mp hy with hyB | hy4
        · exact hBind (Finset.mem_sdiff.mp hxB).1 (Finset.mem_sdiff.mp hyB).1 hxy hadj
        · exact hno_S4_B y hy4 x hxB hadj.symm
        · exact hno_S4_B x hx4 y hyB hadj
        · exact hAind (hS4A hx4) (hS4A hy4) hxy hadj
  · right; left
    refine ⟨fun i => c ⟨i.val, by omega⟩,
      fun i j hij => by have := congrArg Fin.val (hcinj hij); exact Fin.ext this,
      fun i => Finset.mem_of_mem_erase (hcW _), hc01, hc12, hc23, hc34, hc40⟩

/-- The 11 independent sets of `C_5` on `Fin 5` as a pure `Bool` lookup. -/
private def ind5Has : Fin 11 → Fin 5 → Bool
  | 0, _ => false
  | 1, 0 => true | 2, 1 => true | 3, 2 => true | 4, 3 => true | 5, 4 => true
  | 6, 0 | 6, 2 => true
  | 7, 1 | 7, 3 => true
  | 8, 2 | 8, 4 => true
  | 9, 0 | 9, 3 => true
  | 10, 1 | 10, 4 => true
  | _, _ => false

private def ind5Disj (ix iy : Fin 11) : Bool :=
  !(ind5Has ix 0 && ind5Has iy 0) &&
  !(ind5Has ix 1 && ind5Has iy 1) &&
  !(ind5Has ix 2 && ind5Has iy 2) &&
  !(ind5Has ix 3 && ind5Has iy 3) &&
  !(ind5Has ix 4 && ind5Has iy 4)

private def adjC5Plus2 (ix iy : Fin 11) (exy : Bool) (u v : Fin 7) : Bool :=
  if hu : u.val < 5 then
    if v.val < 5 then
      (u.val + 1) % 5 == v.val || (v.val + 1) % 5 == u.val
    else if v.val == 5 then ind5Has ix ⟨u.val, hu⟩
    else ind5Has iy ⟨u.val, hu⟩
  else if hv : v.val < 5 then
    if u.val == 5 then ind5Has ix ⟨v.val, hv⟩
    else ind5Has iy ⟨v.val, hv⟩
  else if u.val != v.val then exy
  else false

private def validC5Wit (ix iy : Fin 11) (exy : Bool)
    (w : Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7) : Bool :=
  let (a0, a1, a2, b0, b1, b2) := w
  let adj := adjC5Plus2 ix iy exy
  !adj a0 a1 && !adj a0 a2 && !adj a1 a2 &&
  !adj b0 b1 && !adj b0 b2 && !adj b1 b2 &&
  !adj a0 b1 && !adj a0 b2

private def c5Plus2Wits : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7) :=
  [(1, 3, 5, 2, 4, 6), (0, 3, 6, 4, 2, 5), (3, 0, 6, 4, 1, 5), (2, 4, 6, 3, 0, 5),
   (4, 2, 5, 3, 1, 6), (2, 0, 6, 1, 4, 5), (3, 1, 6, 2, 0, 5), (0, 2, 6, 1, 3, 5),
   (3, 0, 5, 4, 1, 6), (2, 0, 5, 1, 4, 6), (1, 3, 6, 2, 4, 5), (4, 2, 6, 3, 1, 5)]

private def nodup6 (w : Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7) : Bool :=
  let (a0, a1, a2, b0, b1, b2) := w
  a0 != a1 && a0 != a2 && a0 != b0 && a0 != b1 && a0 != b2 &&
  a1 != a2 && a1 != b0 && a1 != b1 && a1 != b2 &&
  a2 != b0 && a2 != b1 && a2 != b2 &&
  b0 != b1 && b0 != b2 && b1 != b2

private lemma c5Plus2Wits_nodup : c5Plus2Wits.all nodup6 = true := by
  decide

private def checkAllC5 : Bool :=
  (List.finRange 11).all fun ix =>
    (List.finRange 11).all fun iy =>
      [false, true].all fun exy =>
        if (exy && !ind5Disj ix iy) || (!exy && ix == iy && decide (6 ≤ ix.val)) then true
        else c5Plus2Wits.any (validC5Wit ix iy exy)

private lemma checkAllC5_true : checkAllC5 = true := by
  decide

private lemma c5Plus2_exists_wit (ix iy : Fin 11) (exy : Bool)
    (hdisj : exy = true → ind5Disj ix iy = true)
    (hnottwin : ¬ (exy = false ∧ ix = iy ∧ 6 ≤ ix.val)) :
    ∃ w ∈ c5Plus2Wits, validC5Wit ix iy exy w = true := by
  have h1 := List.all_eq_true.mp checkAllC5_true ix (List.mem_finRange ix)
  have h2 := List.all_eq_true.mp h1 iy (List.mem_finRange iy)
  have h3 := List.all_eq_true.mp h2 exy (by cases exy <;> simp)
  have hcond : ((exy && !ind5Disj ix iy) || (!exy && (ix == iy) && decide (6 ≤ ix.val))) = false := by
    cases exy
    · simp only [Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and, Bool.and_eq_false_iff,
        beq_eq_false_iff_ne, decide_eq_false_iff_not]
      by_cases heq : ix = iy
      · right; intro h6; exact hnottwin ⟨rfl, heq, h6⟩
      · left; exact heq
    · simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false, Bool.not_eq_false']
      exact hdisj rfl
  rw [hcond] at h3
  exact List.any_eq_true.mp h3

/-- 7-vertex embedding lemma for `M1`: given `a ≠ b` and a 7-set `W` isolated from `{a, b}`,
if EITHER `W` has no 4-independent set OR (`W` has no 5-independent set AND `∑_{x ∈ W} deg_W(x) ≤ 16`),
then `M1` fits! -/
private lemma fits_M1_of_iso_pair_7 (C : SimpleGraph (Fin 15)) (hTri : C.CliqueFree 3)
    {a b : Fin 15} (hab : a ≠ b)
    {W : Finset (Fin 15)} (hW7 : W.card = 7)
    (haW : a ∉ W) (hbW : b ∉ W)
    (hnoa : ∀ x ∈ W, ¬ C.Adj a x) (hnob : ∀ x ∈ W, ¬ C.Adj b x)
    (hcond : (¬ ∃ I ⊆ W, I.card = 4 ∧ C.IsIndepSet (I : Set (Fin 15))) ∨
      ((¬ ∃ I ⊆ W, I.card = 5 ∧ C.IsIndepSet (I : Set (Fin 15))) ∧
        ∑ x ∈ W, (W.filter (C.Adj x)).card ≤ 16)) :
    Fits M1 C := by
  -- Helper: if W contains a C_5, use our 12-witness kernel lemma!
  have hC5_win : (∃ c : Fin 5 → Fin 15, Function.Injective c ∧ (∀ i, c i ∈ W) ∧
      C.Adj (c 0) (c 1) ∧ C.Adj (c 1) (c 2) ∧ C.Adj (c 2) (c 3) ∧
      C.Adj (c 3) (c 4) ∧ C.Adj (c 4) (c 0)) → Fits M1 C := by
    rintro ⟨c5, hc5inj, hc5W, h01, h12, h23, h34, h40⟩
    let S5 : Finset (Fin 15) := (Finset.univ : Finset (Fin 5)).image c5
    have hS5sub : S5 ⊆ W := fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hc5W i
    have hS5card : S5.card = 5 := by rw [Finset.card_image_of_injective _ hc5inj]; simp
    have hrem2 : (W \ S5).card = 2 := by rw [card_sdiff_sub hS5sub, hW7, hS5card]
    obtain ⟨v5, hv5m, v6, hv6m, hv56⟩ := Finset.one_lt_card.mp (by omega : 1 < (W \ S5).card)
    have hv5W : v5 ∈ W := (Finset.mem_sdiff.mp hv5m).1
    have hv6W : v6 ∈ W := (Finset.mem_sdiff.mp hv6m).1
    have hv5not : ∀ i : Fin 5, v5 ≠ c5 i := fun i h => (Finset.mem_sdiff.mp hv5m).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)
    have hv6not : ∀ i : Fin 5, v6 ≠ c5 i := fun i h => (Finset.mem_sdiff.mp hv6m).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)
    let c : Fin 7 → Fin 15
      | 0 => c5 0 | 1 => c5 1 | 2 => c5 2 | 3 => c5 3 | 4 => c5 4 | 5 => v5 | 6 => v6
    have hcinj : Function.Injective c := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [c] at hij
      all_goals
        first
        | rfl
        | exact absurd (hc5inj hij) (by decide)
        | exact absurd hij (hv5not _) | exact absurd hij.symm (hv5not _)
        | exact absurd hij (hv6not _) | exact absurd hij.symm (hv6not _)
        | exact absurd hij hv56 | exact absurd hij.symm hv56
    have hcW (i : Fin 7) : c i ∈ W := by
      fin_cases i
      · exact hc5W 0
      · exact hc5W 1
      · exact hc5W 2
      · exact hc5W 3
      · exact hc5W 4
      · exact hv5W
      · exact hv6W
    have hC5_no_chord : ∀ i j : Fin 5, (i.val + 1) % 5 ≠ j.val → (j.val + 1) % 5 ≠ i.val →
        ¬ C.Adj (c5 i) (c5 j) := by
      intro i j h1 h2 hadj
      fin_cases i <;> fin_cases j
      all_goals try exact C.loopless.irrefl _ hadj
      all_goals try exact absurd rfl h1
      all_goals try exact absurd rfl h2
      · exact no_tri C hTri h01 h12 hadj.symm
      · exact no_tri C hTri hadj h34 h40
      · exact no_tri C hTri h12 h23 hadj.symm
      · exact no_tri C hTri h40 h01 hadj
      · exact no_tri C hTri h01 h12 hadj
      · exact no_tri C hTri h23 h34 hadj.symm
      · exact no_tri C hTri h34 h40 hadj.symm
      · exact no_tri C hTri h12 h23 hadj
      · exact no_tri C hTri h40 h01 hadj.symm
      · exact no_tri C hTri h23 h34 hadj
    have hC5_adj : ∀ i j : Fin 5,
        ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val) → C.Adj (c5 i) (c5 j) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp at h
      · exact h01
      · exact h40.symm
      · exact h01.symm
      · exact h12
      · exact h12.symm
      · exact h23
      · exact h23.symm
      · exact h34
      · exact h40
      · exact h34.symm
    -- Represent N_{C5}(x) as an index ix : Fin 11
    have hex_mask : ∀ x : Fin 15, ∃ ix : Fin 11, ∀ i : Fin 5, C.Adj x (c5 i) ↔ ind5Has ix i = true := by
      intro x
      by_cases h0 : C.Adj x (c5 0)
      · have h1 : ¬ C.Adj x (c5 1) := fun h => no_tri C hTri h0 h01 h.symm
        have h4 : ¬ C.Adj x (c5 4) := fun h => no_tri C hTri h h40 h0.symm
        by_cases h2 : C.Adj x (c5 2)
        · have h3 : ¬ C.Adj x (c5 3) := fun h => no_tri C hTri h2 h23 h.symm
          refine ⟨6, fun i => by fin_cases i <;> simp [ind5Has, h0, h1, h2, h3, h4]⟩
        · by_cases h3 : C.Adj x (c5 3)
          · refine ⟨9, fun i => by fin_cases i <;> simp [ind5Has, h0, h1, h2, h3, h4]⟩
          · refine ⟨1, fun i => by fin_cases i <;> simp [ind5Has, h0, h1, h2, h3, h4]⟩
      · by_cases h1 : C.Adj x (c5 1)
        · have h2 : ¬ C.Adj x (c5 2) := fun h => no_tri C hTri h1 h12 h.symm
          by_cases h3 : C.Adj x (c5 3)
          · have h4 : ¬ C.Adj x (c5 4) := fun h => no_tri C hTri h3 h34 h.symm
            refine ⟨7, fun i => by fin_cases i <;> simp [ind5Has, h0, h1, h2, h3, h4]⟩
          · by_cases h4 : C.Adj x (c5 4)
            · refine ⟨10, fun i => by fin_cases i <;> simp [ind5Has, h0, h1, h2, h3, h4]⟩
            · refine ⟨2, fun i => by fin_cases i <;> simp [ind5Has, h0, h1, h2, h3, h4]⟩
        · by_cases h2 : C.Adj x (c5 2)
          · have h3 : ¬ C.Adj x (c5 3) := fun h => no_tri C hTri h2 h23 h.symm
            by_cases h4 : C.Adj x (c5 4)
            · refine ⟨8, fun i => by fin_cases i <;> simp [ind5Has, h0, h1, h2, h3, h4]⟩
            · refine ⟨3, fun i => by fin_cases i <;> simp [ind5Has, h0, h1, h2, h3, h4]⟩
          · by_cases h3 : C.Adj x (c5 3)
            · have h4 : ¬ C.Adj x (c5 4) := fun h => no_tri C hTri h3 h34 h.symm
              refine ⟨4, fun i => by fin_cases i <;> simp [ind5Has, h0, h1, h2, h3, h4]⟩
            · by_cases h4 : C.Adj x (c5 4)
              · refine ⟨5, fun i => by fin_cases i <;> simp [ind5Has, h0, h1, h2, h3, h4]⟩
              · refine ⟨0, fun i => by fin_cases i <;> simp [ind5Has, h0, h1, h2, h3, h4]⟩
    obtain ⟨ix, hix⟩ := hex_mask v5
    obtain ⟨iy, hiy⟩ := hex_mask v6
    let exy : Bool := decide (C.Adj v5 v6)
    have hdisj_xy : exy = true → ind5Disj ix iy = true := by
      intro hex
      have hadj56 : C.Adj v5 v6 := of_decide_eq_true hex
      have hno (k : Fin 5) : (ind5Has ix k && ind5Has iy k) = false := by
        by_contra hne
        have hboth : ind5Has ix k = true ∧ ind5Has iy k = true := by
          revert hne; cases ind5Has ix k <;> cases ind5Has iy k <;> decide
        exact no_tri C hTri hadj56 ((hiy k).mpr hboth.2) ((hix k).mpr hboth.1).symm
      dsimp only [ind5Disj]
      rw [hno 0, hno 1, hno 2, hno 3, hno 4]; rfl
    have hnot_twin : ¬ (exy = false ∧ ix = iy ∧ 6 ≤ ix.val) := by
      rintro ⟨hex, rfl, hix6⟩
      have hno56 : ¬ C.Adj v5 v6 := of_decide_eq_false hex
      rcases hcond with hNo4 | ⟨_, he16⟩
      · -- Build 4-independent set {c5 p, c5 q, v5, v6} depending on ix ∈ {6,7,8,9,10}!
        have hmk4 : ∀ p q : Fin 5, p ≠ q → ¬ C.Adj (c5 p) (c5 q) →
            ¬ C.Adj v5 (c5 p) → ¬ C.Adj v5 (c5 q) →
            ¬ C.Adj v6 (c5 p) → ¬ C.Adj v6 (c5 q) → False := by
          intro p q hpq hcpq h5p h5q h6p h6q
          refine hNo4 ⟨{c5 p, c5 q, v5, v6}, ?_, ?_, ?_⟩
          · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact hc5W p
            · exact hc5W q
            · exact hv5W
            · exact hv6W
          · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hv56]
            · simp [(hv5not q).symm, (hv6not q).symm]
            · simp [hc5inj.ne hpq, (hv5not p).symm, (hv6not p).symm]
          · intro x hx y hy hxy hadj
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
            all_goals
              first
              | exact hxy rfl | exact hcpq hadj | exact hcpq hadj.symm
              | exact h5p hadj | exact h5p hadj.symm | exact h5q hadj | exact h5q hadj.symm
              | exact h6p hadj | exact h6p hadj.symm | exact h6q hadj | exact h6q hadj.symm
              | exact hno56 hadj | exact hno56 hadj.symm
        fin_cases ix <;> dsimp only at hix6 hix hiy
        all_goals try (exfalso; omega)
        · exact hmk4 1 3 (by decide) (hC5_no_chord 1 3 (by decide) (by decide))
            (by rw [hix 1]; decide) (by rw [hix 3]; decide) (by rw [hiy 1]; decide) (by rw [hiy 3]; decide)
        · exact hmk4 2 4 (by decide) (hC5_no_chord 2 4 (by decide) (by decide))
            (by rw [hix 2]; decide) (by rw [hix 4]; decide) (by rw [hiy 2]; decide) (by rw [hiy 4]; decide)
        · exact hmk4 0 3 (by decide) (hC5_no_chord 0 3 (by decide) (by decide))
            (by rw [hix 0]; decide) (by rw [hix 3]; decide) (by rw [hiy 0]; decide) (by rw [hiy 3]; decide)
        · exact hmk4 1 4 (by decide) (hC5_no_chord 1 4 (by decide) (by decide))
            (by rw [hix 1]; decide) (by rw [hix 4]; decide) (by rw [hiy 1]; decide) (by rw [hiy 4]; decide)
        · exact hmk4 0 2 (by decide) (hC5_no_chord 0 2 (by decide) (by decide))
            (by rw [hix 0]; decide) (by rw [hix 2]; decide) (by rw [hiy 0]; decide) (by rw [hiy 2]; decide)
      · -- Degree sum in W is ≥ 18 > 16: C_5 gives 5*2=10, plus v5,v6 each touch 2 vertices c5 p, c5 q (+8)!
        have hdeg_ge18 : ∀ p q : Fin 5, p ≠ q →
            C.Adj v5 (c5 p) → C.Adj v5 (c5 q) → C.Adj v6 (c5 p) → C.Adj v6 (c5 q) → False := by
          intro p q hpq h5p h5q h6p h6q
          have hW_eq : W = S5 ∪ {v5, v6} := by
            ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hz
              by_cases hzS : z ∈ S5
              · exact Or.inl hzS
              · have hpair : ({v5, v6} : Finset (Fin 15)) = W \ S5 := Finset.eq_of_subset_of_card_le
                  (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
                  (by rw [Finset.card_pair hv56, hrem2])
                exact Or.inr (by simpa [← hpair] using Finset.mem_sdiff.mpr ⟨hz, hzS⟩)
            · rintro (hzS | rfl | rfl)
              · exact hS5sub hzS
              · exact hv5W
              · exact hv6W
          have hdj : Disjoint S5 {v5, v6} := Finset.disjoint_left.mpr fun z hzS hz2 => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzS
            rcases hz2 with h | h
            · exact hv5not i h.symm
            · exact hv6not i h.symm
          have hsum_split : ∑ x ∈ W, (W.filter (C.Adj x)).card =
              (∑ x ∈ S5, (W.filter (C.Adj x)).card) + ((W.filter (C.Adj v5)).card + (W.filter (C.Adj v6)).card) := by
            rw [hW_eq, Finset.sum_union hdj, Finset.sum_pair hv56]
          have hv5_ge2 : 2 ≤ (W.filter (C.Adj v5)).card := Finset.one_lt_card.mpr
            ⟨c5 p, Finset.mem_filter.mpr ⟨hc5W p, h5p⟩, c5 q, Finset.mem_filter.mpr ⟨hc5W q, h5q⟩, hc5inj.ne hpq⟩
          have hv6_ge2 : 2 ≤ (W.filter (C.Adj v6)).card := Finset.one_lt_card.mpr
            ⟨c5 p, Finset.mem_filter.mpr ⟨hc5W p, h6p⟩, c5 q, Finset.mem_filter.mpr ⟨hc5W q, h6q⟩, hc5inj.ne hpq⟩
          have hC5_deg : ∀ i : Fin 5, 2 ≤ (S5.filter (C.Adj (c5 i))).card := fun i => by
            fin_cases i
            · exact Finset.one_lt_card.mpr ⟨c5 1, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩, h01⟩,
                c5 4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩, h40.symm⟩, hc5inj.ne (by decide)⟩
            · exact Finset.one_lt_card.mpr ⟨c5 0, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, h01.symm⟩,
                c5 2, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩, h12⟩, hc5inj.ne (by decide)⟩
            · exact Finset.one_lt_card.mpr ⟨c5 1, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩, h12.symm⟩,
                c5 3, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩, h23⟩, hc5inj.ne (by decide)⟩
            · exact Finset.one_lt_card.mpr ⟨c5 2, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩, h23.symm⟩,
                c5 4, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩, h34⟩, hc5inj.ne (by decide)⟩
            · exact Finset.one_lt_card.mpr ⟨c5 3, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩, h34.symm⟩,
                c5 0, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, h40⟩, hc5inj.ne (by decide)⟩
          have hS5_ge2 : ∀ x ∈ S5, 2 ≤ (W.filter (C.Adj x)).card := fun x hx => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            exact (hC5_deg i).trans (Finset.card_le_card (Finset.filter_subset_filter _ hS5sub))
          have hge4 (r : Fin 5) (h5r : C.Adj v5 (c5 r)) (h6r : C.Adj v6 (c5 r)) : 4 ≤ (W.filter (C.Adj (c5 r))).card := by
            have hsub : S5.filter (C.Adj (c5 r)) ∪ {v5, v6} ⊆ W.filter (C.Adj (c5 r)) :=
              Finset.union_subset (Finset.filter_subset_filter _ hS5sub) (fun z hz => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨hv5W, h5r.symm⟩
                · exact Finset.mem_filter.mpr ⟨hv6W, h6r.symm⟩)
            have hle := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint (hdj.mono_left (Finset.filter_subset _ _)), Finset.card_pair hv56] at hle
            have := hC5_deg r; omega
          have hpS5 : c5 p ∈ S5 := Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
          have hqS5 : c5 q ∈ S5 := Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
          have hS5_14 : 14 ≤ ∑ x ∈ S5, (W.filter (C.Adj x)).card := by
            rw [← Finset.add_sum_erase _ _ hpS5,
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hc5inj.ne hpq.symm, hqS5⟩)]
            have hrest : 6 ≤ ∑ x ∈ (S5.erase (c5 p)).erase (c5 q), (W.filter (C.Adj x)).card := by
              calc 6 = ∑ _ ∈ (S5.erase (c5 p)).erase (c5 q), 2 := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc5inj.ne hpq.symm, hqS5⟩),
                        Finset.card_erase_of_mem hpS5, hS5card]; rfl
                _ ≤ _ := Finset.sum_le_sum fun x hx => hS5_ge2 x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
            have h4p := hge4 p h5p h6p; have h4q := hge4 q h5q h6q
            omega
          omega
        fin_cases ix <;> dsimp only at hix6 hix hiy
        all_goals try (exfalso; omega)
        · exact hdeg_ge18 0 2 (by decide) ((hix 0).mpr (by decide)) ((hix 2).mpr (by decide)) ((hiy 0).mpr (by decide)) ((hiy 2).mpr (by decide))
        · exact hdeg_ge18 1 3 (by decide) ((hix 1).mpr (by decide)) ((hix 3).mpr (by decide)) ((hiy 1).mpr (by decide)) ((hiy 3).mpr (by decide))
        · exact hdeg_ge18 2 4 (by decide) ((hix 2).mpr (by decide)) ((hix 4).mpr (by decide)) ((hiy 2).mpr (by decide)) ((hiy 4).mpr (by decide))
        · exact hdeg_ge18 0 3 (by decide) ((hix 0).mpr (by decide)) ((hix 3).mpr (by decide)) ((hiy 0).mpr (by decide)) ((hiy 3).mpr (by decide))
        · exact hdeg_ge18 1 4 (by decide) ((hix 1).mpr (by decide)) ((hix 4).mpr (by decide)) ((hiy 1).mpr (by decide)) ((hiy 4).mpr (by decide))
    obtain ⟨w, hwMem, hwValid⟩ := c5Plus2_exists_wit ix iy exy hdisj_xy hnot_twin
    rcases w with ⟨a0, a1, a2, b0, b1, b2⟩
    have hwnodup := List.all_eq_true.mp c5Plus2Wits_nodup (a0, a1, a2, b0, b1, b2) hwMem
    have hc_lt5 : ∀ (u : Fin 7) (hu : u.val < 5), c u = c5 ⟨u.val, hu⟩ := by
      intro u hu; fin_cases u <;> dsimp only at hu <;> first | rfl | omega
    have hno_edge : ∀ u v : Fin 7, adjC5Plus2 ix iy exy u v = false → ¬ C.Adj (c u) (c v) := by
      intro u v hbf hadj
      by_cases hu : u.val < 5
      · by_cases hv : v.val < 5
        · simp only [adjC5Plus2, dif_pos hu, if_pos hv, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbf
          rw [hc_lt5 u hu, hc_lt5 v hv] at hadj
          exact hC5_no_chord ⟨u.val, hu⟩ ⟨v.val, hv⟩ hbf.1 hbf.2 hadj
        · by_cases hv5 : v.val = 5
          · have hv' : v = 5 := Fin.ext hv5
            simp only [adjC5Plus2, dif_pos hu, if_neg hv] at hbf
            simp only [hv5, beq_self_eq_true, ↓reduceIte] at hbf
            rw [hc_lt5 u hu, hv'] at hadj
            have ht := (hix ⟨u.val, hu⟩).mp hadj.symm
            rw [hbf] at ht; exact Bool.false_ne_true ht
          · have hv6 : v = 6 := Fin.ext (by omega)
            have hv5b : (v.val == 5) = false := beq_false_of_ne hv5
            simp only [adjC5Plus2, dif_pos hu, if_neg hv, hv5b, Bool.false_eq_true, ↓reduceIte] at hbf
            rw [hc_lt5 u hu, hv6] at hadj
            have ht := (hiy ⟨u.val, hu⟩).mp hadj.symm
            rw [hbf] at ht; exact Bool.false_ne_true ht
      · by_cases hv : v.val < 5
        · by_cases hu5 : u.val = 5
          · have hu' : u = 5 := Fin.ext hu5
            simp only [adjC5Plus2, dif_neg hu, dif_pos hv] at hbf
            simp only [hu5, beq_self_eq_true, ↓reduceIte] at hbf
            rw [hu', hc_lt5 v hv] at hadj
            have ht := (hix ⟨v.val, hv⟩).mp hadj
            rw [hbf] at ht; exact Bool.false_ne_true ht
          · have hu6 : u = 6 := Fin.ext (by omega)
            have hu5b : (u.val == 5) = false := beq_false_of_ne hu5
            simp only [adjC5Plus2, dif_neg hu, dif_pos hv, hu5b, Bool.false_eq_true, ↓reduceIte] at hbf
            rw [hu6, hc_lt5 v hv] at hadj
            have ht := (hiy ⟨v.val, hv⟩).mp hadj
            rw [hbf] at ht; exact Bool.false_ne_true ht
        · by_cases huv : u = v
          · subst huv; exact C.loopless.irrefl _ hadj
          · have hne : (u.val != v.val) = true := by simp [Fin.val_ne_of_ne huv]
            simp only [adjC5Plus2, dif_neg hu, dif_neg hv, hne, ↓reduceIte] at hbf
            have hno56 : ¬ C.Adj v5 v6 := of_decide_eq_false hbf
            have hcases : (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5) := by
              have : (u.val = 5 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 5) := by
                have := Fin.val_ne_of_ne huv; omega
              rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
              · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hno56 hadj
            · exact hno56 hadj.symm
    simp only [validC5Wit, Bool.and_eq_true, Bool.not_eq_true'] at hwValid
    rcases hwValid with ⟨⟨⟨⟨⟨⟨⟨hA01, hA02⟩, hA12⟩, hB01⟩, hB02⟩, hB12⟩, hA0B1⟩, hA0B2⟩
    simp only [nodup6, Bool.and_eq_true, bne_iff_ne] at hwnodup
    rcases hwnodup with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha01, ha02⟩, ha0b0⟩, ha0b1⟩, ha0b2⟩, ha12⟩, ha1b0⟩, ha1b1⟩, ha1b2⟩,
      ha2b0⟩, ha2b1⟩, ha2b2⟩, hb01⟩, hb02⟩, hb12⟩
    have haNe (i : Fin 7) : a ≠ c i := fun h => haW (h ▸ hcW i)
    have hbNe (i : Fin 7) : b ≠ c i := fun h => hbW (h ▸ hcW i)
    refine fits_M1_of_33 C (a := a) (b := b) (a0 := c a0) (a1 := c a1) (a2 := c a2)
      (b0 := c b0) (b1 := c b1) (b2 := c b2) ?_
      ⟨hnoa _ (hcW _), hnoa _ (hcW _), hnoa _ (hcW _), hnoa _ (hcW _), hnoa _ (hcW _), hnoa _ (hcW _)⟩
      ⟨hnob _ (hcW _), hnob _ (hcW _), hnob _ (hcW _), hnob _ (hcW _), hnob _ (hcW _), hnob _ (hcW _)⟩
      ⟨hno_edge _ _ hA01, hno_edge _ _ hA02, hno_edge _ _ hA12⟩
      ⟨hno_edge _ _ hB01, hno_edge _ _ hB02, hno_edge _ _ hB12⟩
      (hno_edge _ _ hA0B1) (hno_edge _ _ hA0B2)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨(haNe _).symm, (hbNe _).symm, hcinj.ne ha0b1, hcinj.ne ha0b2, hcinj.ne ha01, hcinj.ne ha02, hcinj.ne ha0b0⟩,
      ⟨hab, haNe _, haNe _, haNe _, haNe _, haNe _⟩,
      ⟨hbNe _, hbNe _, hbNe _, hbNe _, hbNe _⟩,
      ⟨hcinj.ne hb12, hcinj.ne ha1b1.symm, hcinj.ne ha2b1.symm, hcinj.ne hb01.symm⟩,
      ⟨hcinj.ne ha1b2.symm, hcinj.ne ha2b2.symm, hcinj.ne hb02.symm⟩,
      ⟨hcinj.ne ha12, hcinj.ne ha1b0⟩, hcinj.ne ha2b0⟩
  rcases fin7_bipartite_or_C5_or_C7 C hTri W hW7 with ⟨A0, B0, hAB0, hdisj0, hAind0, hBind0⟩ | hC5 | ⟨c, hcinj, hcW, h01, h12, h23, h34, h45, h56, h60⟩
  · -- Bipartite case: WLOG A.card ≤ B.card, so A.card = 3, B.card = 4 and e(W) ≤ 8!
    suffices hsym : ∀ A B : Finset (Fin 15), A ∪ B = W → Disjoint A B →
        C.IsIndepSet (A : Set (Fin 15)) → C.IsIndepSet (B : Set (Fin 15)) → A.card ≤ B.card →
        Fits M1 C by
      rcases le_total A0.card B0.card with hle | hle
      · exact hsym A0 B0 hAB0 hdisj0 hAind0 hBind0 hle
      · exact hsym B0 A0 (Finset.union_comm B0 A0 ▸ hAB0) hdisj0.symm hBind0 hAind0 hle
    intro A B hAB hdisj hAind hBind hAleB
    have hsumAB : A.card + B.card = 7 := by rw [← Finset.card_union_of_disjoint hdisj, hAB, hW7]
    have hBge4 : 4 ≤ B.card := by omega
    rcases hcond with hNo4 | ⟨hNo5, he16⟩
    · exfalso
      obtain ⟨I, hIB, hI4⟩ := Finset.exists_subset_card_eq hBge4
      exact hNo4 ⟨I, hIB.trans (hAB ▸ Finset.subset_union_right), hI4,
        fun x hx y hy hxy => hBind (hIB hx) (hIB hy) hxy⟩
    · have hBle4 : B.card ≤ 4 := by
        by_contra hgt
        obtain ⟨I, hIB, hI5⟩ := Finset.exists_subset_card_eq (show 5 ≤ B.card by omega)
        exact hNo5 ⟨I, hIB.trans (hAB ▸ Finset.subset_union_right), hI5,
          fun x hx y hy hxy => hBind (hIB hx) (hIB hy) hxy⟩
      have hA3 : A.card = 3 := by omega
      have hB4 : B.card = 4 := by omega
      have hdegA_eq : ∀ x ∈ A, W.filter (C.Adj x) = B.filter (C.Adj x) := by
        intro x hx; ext y; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hyW, hxy⟩
          rcases Finset.mem_union.mp (hAB.symm ▸ hyW) with hyA | hyB
          · exact absurd hxy (hAind hx hyA hxy.ne)
          · exact ⟨hyB, hxy⟩
        · rintro ⟨hyB, hxy⟩; exact ⟨hAB ▸ Finset.mem_union_right _ hyB, hxy⟩
      have hdegB_eq : ∀ y ∈ B, W.filter (C.Adj y) = A.filter (C.Adj y) := by
        intro y hy; ext x; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hxW, hyx⟩
          rcases Finset.mem_union.mp (hAB.symm ▸ hxW) with hxA | hxB
          · exact ⟨hxA, hyx⟩
          · exact absurd hyx (hBind hy hxB hyx.ne)
        · rintro ⟨hxA, hyx⟩; exact ⟨hAB ▸ Finset.mem_union_left _ hxA, hyx⟩
      have hsumA_eq_B : ∑ x ∈ A, (B.filter (C.Adj x)).card = ∑ y ∈ B, (A.filter (C.Adj y)).card := by
        have h1 : ∑ x ∈ A, (B.filter (C.Adj x)).card = ((A ×ˢ B).filter (fun p => C.Adj p.1 p.2)).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
          exact Finset.sum_congr rfl fun x _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        have h2 : ∑ y ∈ B, (A.filter (C.Adj y)).card = ((A ×ˢ B).filter (fun p => C.Adj p.1 p.2)).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
          refine Finset.sum_congr rfl fun y _ => by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            exact Finset.sum_congr rfl fun x _ => by simp only [C.adj_comm]
        omega
      have he8 : ∑ x ∈ A, (B.filter (C.Adj x)).card ≤ 8 := by
        have hsumW : ∑ x ∈ W, (W.filter (C.Adj x)).card = 2 * ∑ x ∈ A, (B.filter (C.Adj x)).card := by
          have h1 : ∑ x ∈ W, (W.filter (C.Adj x)).card = ∑ x ∈ A ∪ B, (W.filter (C.Adj x)).card := by rw [hAB]
          rw [h1, Finset.sum_union hdisj,
            Finset.sum_congr rfl (fun x hx => congrArg Finset.card (hdegA_eq x hx)),
            Finset.sum_congr rfl (fun y hy => congrArg Finset.card (hdegB_eq y hy)), hsumA_eq_B]
          omega
        omega
      have hex2 : ∃ x ∈ A, (B.filter (C.Adj x)).card ≤ 2 := by
        by_contra hall; push Not at hall
        have h9 : 9 ≤ ∑ x ∈ A, (B.filter (C.Adj x)).card := by
          calc 9 = ∑ _ ∈ A, 3 := by rw [Finset.sum_const, hA3]; rfl
            _ ≤ ∑ x ∈ A, (B.filter (C.Adj x)).card := Finset.sum_le_sum hall
        omega
      obtain ⟨x0, hx0A, hx0le2⟩ := hex2
      have hy0ex : ∃ y0 ∈ B, ((B.erase y0).filter (C.Adj x0)).card ≤ 1 := by
        by_cases hpos : (B.filter (C.Adj x0)).Nonempty
        · obtain ⟨y0, hy0f⟩ := hpos
          refine ⟨y0, (Finset.mem_filter.mp hy0f).1, ?_⟩
          have heq : (B.erase y0).filter (C.Adj x0) = (B.filter (C.Adj x0)).erase y0 := by
            ext z; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem hy0f]; omega
        · obtain ⟨y0, hy0B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
          refine ⟨y0, hy0B, ?_⟩
          have h0 : (B.filter (C.Adj x0)).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hpos)
          have hle := Finset.card_le_card (Finset.filter_subset_filter (C.Adj x0) (Finset.erase_subset y0 B))
          omega
      obtain ⟨y0, hy0B, hdeg1⟩ := hy0ex
      refine fits_M1_of_iso_pair_33_deg1 C hab (hdisj.mono_right (Finset.erase_subset y0 B))
        hA3 (by rw [Finset.card_erase_of_mem hy0B, hB4])
        (fun h => haW (hAB ▸ Finset.mem_union_left _ h))
        (fun h => haW (hAB ▸ Finset.mem_union_right _ (Finset.mem_of_mem_erase h)))
        (fun h => hbW (hAB ▸ Finset.mem_union_left _ h))
        (fun h => hbW (hAB ▸ Finset.mem_union_right _ (Finset.mem_of_mem_erase h)))
        (fun x hx => hnoa x (by
          rcases Finset.mem_union.mp hx with h | h
          · exact hAB ▸ Finset.mem_union_left _ h
          · exact hAB ▸ Finset.mem_union_right _ (Finset.mem_of_mem_erase h)))
        (fun x hx => hnob x (by
          rcases Finset.mem_union.mp hx with h | h
          · exact hAB ▸ Finset.mem_union_left _ h
          · exact hAB ▸ Finset.mem_union_right _ (Finset.mem_of_mem_erase h)))
        hAind (fun x hx y hy hxy => hBind (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy)
        hx0A hdeg1
  · exact hC5_win hC5
  · -- C_7 case: if any chord creates a C_5, use hC5_win; else P_6 on c0..c5 fits directly!
    by_cases h03 : C.Adj (c 0) (c 3)
    · let idx5 : Fin 5 → Fin 7 | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6
      have hidx_inj : Function.Injective idx5 := by decide
      exact hC5_win ⟨fun i => c (idx5 i), hcinj.comp hidx_inj, fun i => hcW _, h03, h34, h45, h56, h60⟩
    · by_cases h04 : C.Adj (c 0) (c 4)
      · let idx5 : Fin 5 → Fin 7 | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4
        have hidx_inj : Function.Injective idx5 := by decide
        exact hC5_win ⟨fun i => c (idx5 i), hcinj.comp hidx_inj, fun i => hcW _, h01, h12, h23, h34, h04.symm⟩
      · by_cases h15 : C.Adj (c 1) (c 5)
        · let idx5 : Fin 5 → Fin 7 | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5
          have hidx_inj : Function.Injective idx5 := by decide
          exact hC5_win ⟨fun i => c (idx5 i), hcinj.comp hidx_inj, fun i => hcW _, h12, h23, h34, h45, h15.symm⟩
        · have haNe (i : Fin 7) : a ≠ c i := fun h => haW (h ▸ hcW i)
          have hbNe (i : Fin 7) : b ≠ c i := fun h => hbW (h ▸ hcW i)
          refine fits_M1_of_33 C (a := a) (b := b)
            (a0 := c 0) (a1 := c 2) (a2 := c 4) (b0 := c 1) (b1 := c 3) (b2 := c 5) ?_
            ⟨hnoa _ (hcW 0), hnoa _ (hcW 2), hnoa _ (hcW 4), hnoa _ (hcW 1), hnoa _ (hcW 3), hnoa _ (hcW 5)⟩
            ⟨hnob _ (hcW 0), hnob _ (hcW 2), hnob _ (hcW 4), hnob _ (hcW 1), hnob _ (hcW 3), hnob _ (hcW 5)⟩
            ⟨fun h => no_tri C hTri h01 h12 h.symm, h04, fun h => no_tri C hTri h23 h34 h.symm⟩
            ⟨fun h => no_tri C hTri h12 h23 h.symm, h15, fun h => no_tri C hTri h34 h45 h.symm⟩
            h03 (fun h => no_tri C hTri h56 h60 h)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨(haNe 0).symm, (hbNe 0).symm, hcinj.ne (by decide), hcinj.ne (by decide),
              hcinj.ne (by decide), hcinj.ne (by decide), hcinj.ne (by decide)⟩,
            ⟨hab, haNe 3, haNe 5, haNe 2, haNe 4, haNe 1⟩,
            ⟨hbNe 3, hbNe 5, hbNe 2, hbNe 4, hbNe 1⟩,
            ⟨hcinj.ne (by decide), hcinj.ne (by decide), hcinj.ne (by decide), hcinj.ne (by decide)⟩,
            ⟨hcinj.ne (by decide), hcinj.ne (by decide), hcinj.ne (by decide)⟩,
            ⟨hcinj.ne (by decide), hcinj.ne (by decide)⟩, hcinj.ne (by decide)⟩

/-- Decompose any even-sized set `U` of max degree `≤ 1` into `n` disjoint pairs covering all edges in `U`. -/
private lemma decompose_maxDeg1 (C : SimpleGraph (Fin 15)) :
    ∀ n : ℕ, ∀ U : Finset (Fin 15), U.card = 2 * n →
      (∀ x ∈ U, (U.filter (C.Adj x)).card ≤ 1) →
      ∃ L : List (Fin 15 × Fin 15), L.length = n ∧
        (L.flatMap (fun p => [p.1, p.2])).Nodup ∧
        (∀ p ∈ L, p.1 ∈ U ∧ p.2 ∈ U) ∧
        (∀ p ∈ L, ∀ q ∈ L, p ≠ q →
          ¬ C.Adj p.1 q.1 ∧ ¬ C.Adj p.1 q.2 ∧ ¬ C.Adj p.2 q.1 ∧ ¬ C.Adj p.2 q.2) := by
  intro n
  induction n with
  | zero =>
    intro U _ _
    exact ⟨[], rfl, by simp, by simp, by simp⟩
  | succ k ih =>
    intro U hUcard hdeg
    have hpair : ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧
        ∀ z ∈ U, z ≠ x → z ≠ y → ¬ C.Adj x z ∧ ¬ C.Adj y z := by
      by_cases hedge : ∃ x ∈ U, ∃ y ∈ U, C.Adj x y
      · obtain ⟨x, hxU, y, hyU, hxy⟩ := hedge
        refine ⟨x, hxU, y, hyU, hxy.ne, fun z hzU hzx hzy => ⟨?_, ?_⟩⟩
        · intro hxz
          have h2 : 2 ≤ (U.filter (C.Adj x)).card := Finset.one_lt_card.mpr
            ⟨y, Finset.mem_filter.mpr ⟨hyU, hxy⟩, z, Finset.mem_filter.mpr ⟨hzU, hxz⟩, hzy.symm⟩
          have := hdeg x hxU; omega
        · intro hyz
          have h2 : 2 ≤ (U.filter (C.Adj y)).card := Finset.one_lt_card.mpr
            ⟨x, Finset.mem_filter.mpr ⟨hxU, hxy.symm⟩, z, Finset.mem_filter.mpr ⟨hzU, hyz⟩, hzx.symm⟩
          have := hdeg y hyU; omega
      · push Not at hedge
        obtain ⟨x, hxU, y, hyU, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
        exact ⟨x, hxU, y, hyU, hxy, fun z hzU _ _ => ⟨hedge x hxU z hzU, hedge y hyU z hzU⟩⟩
    obtain ⟨x, hxU, y, hyU, hxy, hno⟩ := hpair
    let U' := (U.erase x).erase y
    have hU'card : U'.card = 2 * k := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyU⟩),
          Finset.card_erase_of_mem hxU, hUcard]
      omega
    have hU'deg : ∀ z ∈ U', (U'.filter (C.Adj z)).card ≤ 1 := fun z hz => by
      have hzU : z ∈ U := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
      exact (Finset.card_le_card (Finset.filter_subset_filter _
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))).trans (hdeg z hzU)
    obtain ⟨L', hlen', hnodup', hmem', hno'⟩ := ih U' hU'card hU'deg
    have hnotin (v : Fin 15) (hv : v ∈ L'.flatMap (fun p => [p.1, p.2])) : v ≠ x ∧ v ≠ y := by
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
      obtain ⟨q, hqL, rfl | rfl⟩ := hv
      · have hq := (hmem' q hqL).1
        exact ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hq)).1, (Finset.mem_erase.mp hq).1⟩
      · have hq := (hmem' q hqL).2
        exact ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hq)).1, (Finset.mem_erase.mp hq).1⟩
    refine ⟨(x, y) :: L', by simp [hlen'], ?_, ?_, ?_⟩
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, not_or]
      refine ⟨⟨hxy, fun h => (hnotin x h).1 rfl⟩, fun h => (hnotin y h).2 rfl, hnodup'⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpL
      · exact ⟨hxU, hyU⟩
      · exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hmem' p hpL).1),
               Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hmem' p hpL).2)⟩
    · intro p hp q hq hpq
      rcases List.mem_cons.mp hp with rfl | hpL <;> rcases List.mem_cons.mp hq with rfl | hqL
      · exact absurd rfl hpq
      · have hq1 := (hmem' q hqL).1
        have hq2 := (hmem' q hqL).2
        have h1 := hno q.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq1))
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase hq1)).1 (Finset.mem_erase.mp hq1).1
        have h2 := hno q.2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq2))
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase hq2)).1 (Finset.mem_erase.mp hq2).1
        exact ⟨h1.1, h2.1, h1.2, h2.2⟩
      · have hp1 := (hmem' p hpL).1
        have hp2 := (hmem' p hpL).2
        have h1 := hno p.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp1))
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp1)).1 (Finset.mem_erase.mp hp1).1
        have h2 := hno p.2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp2))
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp2)).1 (Finset.mem_erase.mp hp2).1
        exact ⟨fun h => h1.1 h.symm, fun h => h1.2 h.symm, fun h => h2.1 h.symm, fun h => h2.2 h.symm⟩
      · exact hno' p hpL q hqL hpq

/-- Any 8-vertex subset `U` of max degree `≤ 1` embeds into `4 K_2 ⊆ M1` (`(0,7),(1,2),(3,5),(4,6)`). -/
private lemma fits_M1_of_maxDeg1 (C : SimpleGraph (Fin 15))
    {U : Finset (Fin 15)} (hU8 : U.card = 8)
    (hdeg : ∀ x ∈ U, (U.filter (C.Adj x)).card ≤ 1) :
    Fits M1 C := by
  obtain ⟨L, hlen, hnodup, _, hno⟩ := decompose_maxDeg1 C 4 U (by omega) hdeg
  rcases L with _ | ⟨⟨p0, q0⟩, _ | ⟨⟨p1, q1⟩, _ | ⟨⟨p2, q2⟩, _ | ⟨⟨p3, q3⟩, _ | _⟩⟩⟩⟩
  all_goals try simp at hlen
  simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append] at hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnodup
  rcases hnodup with ⟨⟨hp0q0, hp0p1, hp0q1, hp0p2, hp0q2, hp0p3, hp0q3⟩,
    ⟨hq0p1, hq0q1, hq0p2, hq0q2, hq0p3, hq0q3⟩,
    ⟨hp1q1, hp1p2, hp1q2, hp1p3, hp1q3⟩,
    ⟨hq1p2, hq1q2, hq1p3, hq1q3⟩,
    ⟨hp2q2, hp2p3, hp2q3⟩, ⟨hq2p3, hq2q3⟩, hp3q3⟩
  have h01 := hno (p0, q0) (by simp) (p1, q1) (by simp) (fun h => hp0p1 (congrArg Prod.fst h))
  have h02 := hno (p0, q0) (by simp) (p2, q2) (by simp) (fun h => hp0p2 (congrArg Prod.fst h))
  have h03 := hno (p0, q0) (by simp) (p3, q3) (by simp) (fun h => hp0p3 (congrArg Prod.fst h))
  have h12 := hno (p1, q1) (by simp) (p2, q2) (by simp) (fun h => hp1p2 (congrArg Prod.fst h))
  have h13 := hno (p1, q1) (by simp) (p3, q3) (by simp) (fun h => hp1p3 (congrArg Prod.fst h))
  have h23 := hno (p2, q2) (by simp) (p3, q3) (by simp) (fun h => hp2p3 (congrArg Prod.fst h))
  let f := vec8 p0 p1 q1 p2 p3 q2 q3 q0
  refine fits_M1_of_fun f (vec8_injective ?_) fun i j hlt hbit => ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hp0p1, hp0q1, hp0p2, hp0p3, hp0q2, hp0q3, hp0q0⟩,
      ⟨hp1q1, hp1p2, hp1p3, hp1q2, hp1q3, Ne.symm hq0p1⟩,
      ⟨hq1p2, hq1p3, hq1q2, hq1q3, Ne.symm hq0q1⟩,
      ⟨hp2p3, hp2q2, hp2q3, Ne.symm hq0p2⟩,
      ⟨Ne.symm hq2p3, hp3q3, Ne.symm hq0p3⟩,
      ⟨hq2q3, Ne.symm hq0q2⟩, Ne.symm hq0q3⟩
  · fin_cases i <;> fin_cases j <;>
      (try exact absurd hlt (by decide)) <;>
      (try exact absurd hbit (by decide)) <;>
      dsimp only [f, vec8]
    · exact h01.1
    · exact h01.2.1
    · exact h02.1
    · exact h03.1
    · exact h02.2.1
    · exact h03.2.1
    · exact h12.1
    · exact h13.1
    · exact h12.2.1
    · exact h13.2.1
    · exact fun h => h01.2.2.1 h.symm
    · exact h12.2.2.1
    · exact h13.2.2.1
    · exact h12.2.2.2
    · exact h13.2.2.2
    · exact fun h => h01.2.2.2 h.symm
    · exact h23.1
    · exact fun h => h02.2.2.1 h.symm
    · exact fun h => h03.2.2.1 h.symm
    · exact h23.2.2.2

/-- Core spider+K_2 embedding into `M1`: `vec8 w u1 v1 v2 v3 u2 u3 l` where all edges inside
`{w, u1, v1, u2, v2, u3, v3}` lie inside `(u1,v1), (u2,v2), (u3,v3)`, and `l` is non-adjacent
to `{u1, v1, v2, v3}`. -/
private lemma fits_M1_of_matching7_struct (C : SimpleGraph (Fin 15))
    {w u1 v1 u2 v2 u3 v3 l : Fin 15}
    (hnodup : [w, u1, v1, v2, v3, u2, u3, l].Nodup)
    (hw_no : ¬ C.Adj w u1 ∧ ¬ C.Adj w v1 ∧ ¬ C.Adj w u2 ∧ ¬ C.Adj w v2 ∧ ¬ C.Adj w u3 ∧ ¬ C.Adj w v3)
    (h12 : ¬ C.Adj u1 u2 ∧ ¬ C.Adj u1 v2 ∧ ¬ C.Adj v1 u2 ∧ ¬ C.Adj v1 v2)
    (h13 : ¬ C.Adj u1 u3 ∧ ¬ C.Adj u1 v3 ∧ ¬ C.Adj v1 u3 ∧ ¬ C.Adj v1 v3)
    (h23 : ¬ C.Adj u2 u3 ∧ ¬ C.Adj u2 v3 ∧ ¬ C.Adj v2 u3 ∧ ¬ C.Adj v2 v3)
    (hl_no : ¬ C.Adj l u1 ∧ ¬ C.Adj l v1 ∧ ¬ C.Adj l v2 ∧ ¬ C.Adj l v3) :
    Fits M1 C := by
  let f := vec8 w u1 v1 v2 v3 u2 u3 l
  refine fits_M1_of_fun f (vec8_injective hnodup) fun i j hlt hbit => ?_
  fin_cases i <;> fin_cases j <;>
    (try exact absurd hlt (by decide)) <;>
    (try exact absurd hbit (by decide)) <;>
    dsimp only [f, vec8]
  · exact hw_no.1
  · exact hw_no.2.1
  · exact hw_no.2.2.2.1
  · exact hw_no.2.2.2.2.2
  · exact hw_no.2.2.1
  · exact hw_no.2.2.2.2.1
  · exact h12.2.1
  · exact h13.2.1
  · exact h12.1
  · exact h13.1
  · exact fun h => hl_no.1 h.symm
  · exact h12.2.2.2
  · exact h13.2.2.2
  · exact h12.2.2.1
  · exact h13.2.2.1
  · exact fun h => hl_no.2.1 h.symm
  · exact h23.2.2.2
  · exact fun h => hl_no.2.2.1 h.symm
  · exact fun h => hl_no.2.2.2 h.symm
  · exact h23.1

/-- Universal embedding of `H ∪ {l}` into `M1` when `|H| = 7`, `maxDeg_H ≤ 1`, `l ∉ H`,
and choosing `w ∈ Z` (isolated in `H`) leaves `S' = (N_H(l)).erase w` with `|S'| ≤ 2`
and `2 * |(Z.erase w) ∩ S'| ≤ (Z.erase w).card`. -/
private lemma fits_M1_of_matching7_plus (C : SimpleGraph (Fin 15)) (hTri : C.CliqueFree 3)
    {H : Finset (Fin 15)} (hH7 : H.card = 7)
    (hdeg : ∀ x ∈ H, (H.filter (C.Adj x)).card ≤ 1)
    {l : Fin 15} (hlH : l ∉ H)
    {w : Fin 15} (hwH : w ∈ H) (hw_iso : (H.filter (C.Adj w)).card = 0)
    (hS'le2 : ((H.filter (C.Adj l)).erase w).card ≤ 2)
    (hZbal : 2 * (((H.erase w).filter (fun x => (H.filter (C.Adj x)).card = 0 ∧ C.Adj l x)).card) ≤
      ((H.erase w).filter (fun x => (H.filter (C.Adj x)).card = 0)).card) :
    Fits M1 C := by
  let H' := H.erase w
  have hH'6 : H'.card = 6 := by rw [Finset.card_erase_of_mem hwH, hH7]
  let S' := (H.filter (C.Adj l)).erase w
  have hS'sub : S' ⊆ H' := fun x hx =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).1⟩
  have hw_no_all : ∀ x ∈ H', ¬ C.Adj w x := fun x hx hadj => by
    have : 0 < (H.filter (C.Adj w)).card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hx, hadj⟩⟩
    omega
  -- Helper: extract 1 pair (u, v) from a subset U ⊆ H' (even card, closed under mates in H') covering an element of S' ∩ U!
  have hpeel : ∀ (U : Finset (Fin 15)), U ⊆ H' →
      (∀ x ∈ U, ∀ y ∈ H', C.Adj x y → y ∈ U) →
      (2 * (U.filter (fun x => (H.filter (C.Adj x)).card = 0 ∧ C.Adj l x)).card ≤
        (U.filter (fun x => (H.filter (C.Adj x)).card = 0)).card) →
      ∀ u ∈ U, C.Adj l u →
        ∃ v ∈ U, v ≠ u ∧ ¬ C.Adj l v ∧
          (∀ z ∈ U, z ≠ u → z ≠ v → ¬ C.Adj u z ∧ ¬ C.Adj v z) ∧
          (∀ x ∈ (U.erase u).erase v, ∀ y ∈ H', C.Adj x y → y ∈ (U.erase u).erase v) ∧
          (2 * (((U.erase u).erase v).filter (fun x => (H.filter (C.Adj x)).card = 0 ∧ C.Adj l x)).card ≤
            (((U.erase u).erase v).filter (fun x => (H.filter (C.Adj x)).card = 0)).card) := by
    intro U hUH' hclosed hbal u huU hlu
    by_cases hu_iso : (H.filter (C.Adj u)).card = 0
    · -- u is isolated in H; pick another isolated v ∈ U non-adjacent to l!
      have hexv : ∃ v ∈ U, (H.filter (C.Adj v)).card = 0 ∧ ¬ C.Adj l v := by
        let ZU := U.filter (fun x => (H.filter (C.Adj x)).card = 0)
        have hpart := card_filter_add_not (s := ZU) (p := C.Adj l)
        have heq1 : ZU.filter (C.Adj l) = U.filter (fun x => (H.filter (C.Adj x)).card = 0 ∧ C.Adj l x) := by
          ext z; simp only [ZU, Finset.mem_filter]; tauto
        have hpos1 : 1 ≤ (ZU.filter (C.Adj l)).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨huU, hu_iso⟩, hlu⟩⟩
        rw [heq1] at hpart hpos1
        have hZU_def : ZU.card = (U.filter (fun x => (H.filter (C.Adj x)).card = 0)).card := rfl
        have hpos2 : 0 < (ZU.filter (fun x => ¬ C.Adj l x)).card := by omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos2
        exact ⟨v, (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2, (Finset.mem_filter.mp hv).2⟩
      obtain ⟨v, hvU, hv_iso, hlv⟩ := hexv
      have hvu : v ≠ u := fun h => hlv (h ▸ hlu)
      have huno : ∀ y ∈ H, ¬ C.Adj u y := fun y hy hadj => by
        have : 0 < (H.filter (C.Adj u)).card := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hadj⟩⟩
        omega
      have hvno : ∀ y ∈ H, ¬ C.Adj v y := fun y hy hadj => by
        have : 0 < (H.filter (C.Adj v)).card := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hadj⟩⟩
        omega
      refine ⟨v, hvU, hvu, hlv,
        fun z hzU _ _ => ⟨huno z (Finset.mem_of_mem_erase (hUH' hzU)), hvno z (Finset.mem_of_mem_erase (hUH' hzU))⟩,
        fun x hx y hy hxy => Finset.mem_erase.mpr ⟨fun h => hvno x (Finset.mem_of_mem_erase (hUH' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))) (h ▸ hxy.symm),
          Finset.mem_erase.mpr ⟨fun h => huno x (Finset.mem_of_mem_erase (hUH' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))) (h ▸ hxy.symm),
            hclosed x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)) y hy hxy⟩⟩, ?_⟩
      have hZ1 : ((U.erase u).erase v).filter (fun x => (H.filter (C.Adj x)).card = 0 ∧ C.Adj l x) =
          (U.filter (fun x => (H.filter (C.Adj x)).card = 0 ∧ C.Adj l x)).erase u := by
        ext z; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hzu, hzU⟩, hz0, hzl⟩; exact ⟨hzu, hzU, hz0, hzl⟩
        · rintro ⟨hzu, hzU, hz0, hzl⟩; exact ⟨⟨fun h => hlv (h ▸ hzl), hzu, hzU⟩, hz0, hzl⟩
      have hZ2 : ((U.erase u).erase v).filter (fun x => (H.filter (C.Adj x)).card = 0) =
          ((U.filter (fun x => (H.filter (C.Adj x)).card = 0)).erase u).erase v := by
        ext z; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [hZ1, hZ2, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨huU, hu_iso, hlu⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvu, Finset.mem_filter.mpr ⟨hvU, hv_iso⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨huU, hu_iso⟩)]
      have hpos1 : 1 ≤ (U.filter (fun x => (H.filter (C.Adj x)).card = 0 ∧ C.Adj l x)).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huU, hu_iso, hlu⟩⟩
      omega
    · -- u has a unique mate v in H (hence in H', hence in U)!
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hu_iso)
      obtain ⟨hvH, huv⟩ := Finset.mem_filter.mp hv
      have hvw : v ≠ w := fun h => hw_no_all u (hUH' huU) (h ▸ huv.symm)
      have hvH' : v ∈ H' := Finset.mem_erase.mpr ⟨hvw, hvH⟩
      have hvU : v ∈ U := hclosed u huU v hvH' huv
      have hvu : v ≠ u := huv.ne.symm
      have hlv : ¬ C.Adj l v := fun h => no_tri C hTri hlu huv h.symm
      have hu_uniq : ∀ z ∈ H, C.Adj u z → z = v := fun z hz huz => by
        by_contra hzv
        have h2 : 2 ≤ (H.filter (C.Adj u)).card := Finset.one_lt_card.mpr
          ⟨z, Finset.mem_filter.mpr ⟨hz, huz⟩, v, hv, hzv⟩
        have := hdeg u (Finset.mem_of_mem_erase (hUH' huU)); omega
      have hv_uniq : ∀ z ∈ H, C.Adj v z → z = u := fun z hz hvz => by
        by_contra hzu
        have h2 : 2 ≤ (H.filter (C.Adj v)).card := Finset.one_lt_card.mpr
          ⟨z, Finset.mem_filter.mpr ⟨hz, hvz⟩, u, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hUH' huU), huv.symm⟩, hzu⟩
        have := hdeg v hvH; omega
      have hv_notiso : (H.filter (C.Adj v)).card ≠ 0 := by
        have : 0 < (H.filter (C.Adj v)).card := Finset.card_pos.mpr
          ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hUH' huU), huv.symm⟩⟩
        omega
      refine ⟨v, hvU, hvu, hlv,
        fun z hzU hzu hzv => ⟨fun h => hzv (hu_uniq z (Finset.mem_of_mem_erase (hUH' hzU)) h),
          fun h => hzu (hv_uniq z (Finset.mem_of_mem_erase (hUH' hzU)) h)⟩,
        fun x hx y hy hxy => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
            (hv_uniq x (Finset.mem_of_mem_erase (hUH' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))) (h ▸ hxy.symm)),
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hx).1
            (hu_uniq x (Finset.mem_of_mem_erase (hUH' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))) (h ▸ hxy.symm)),
            hclosed x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)) y hy hxy⟩⟩, ?_⟩
      have hZ1 : ((U.erase u).erase v).filter (fun x => (H.filter (C.Adj x)).card = 0 ∧ C.Adj l x) =
          U.filter (fun x => (H.filter (C.Adj x)).card = 0 ∧ C.Adj l x) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun h => ⟨h.1.2.2, h.2⟩, fun h => ⟨⟨fun h' => hv_notiso (h' ▸ h.2.1), fun h' => hu_iso (h' ▸ h.2.1), h.1⟩, h.2⟩⟩
      have hZ2 : ((U.erase u).erase v).filter (fun x => (H.filter (C.Adj x)).card = 0) =
          U.filter (fun x => (H.filter (C.Adj x)).card = 0) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun h => ⟨h.1.2.2, h.2⟩, fun h => ⟨⟨fun h' => hv_notiso (h' ▸ h.2), fun h' => hu_iso (h' ▸ h.2), h.1⟩, h.2⟩⟩
      rw [hZ1, hZ2]; exact hbal
  -- Helper: finish once we have 3 disjoint pairs covering H' with no cross-edges and l non-adj to u1,v1,v2,v3!
  have hfinish : ∀ u1 v1 u2 v2 u3 v3 : Fin 15,
      [u1, v1, u2, v2, u3, v3].Nodup →
      u1 ∈ H' → v1 ∈ H' → u2 ∈ H' → v2 ∈ H' → u3 ∈ H' → v3 ∈ H' →
      (¬ C.Adj u1 u2 ∧ ¬ C.Adj u1 v2 ∧ ¬ C.Adj v1 u2 ∧ ¬ C.Adj v1 v2) →
      (¬ C.Adj u1 u3 ∧ ¬ C.Adj u1 v3 ∧ ¬ C.Adj v1 u3 ∧ ¬ C.Adj v1 v3) →
      (¬ C.Adj u2 u3 ∧ ¬ C.Adj u2 v3 ∧ ¬ C.Adj v2 u3 ∧ ¬ C.Adj v2 v3) →
      (¬ C.Adj l u1 ∧ ¬ C.Adj l v1 ∧ ¬ C.Adj l v2 ∧ ¬ C.Adj l v3) → Fits M1 C := by
    intro u1 v1 u2 v2 u3 v3 hnd hu1 hv1 hu2 hv2 hu3 hv3 h12 h13 h23 hlno
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    rcases hnd with ⟨⟨hu1v1, hu1u2, hu1v2, hu1u3, hu1v3⟩, ⟨hv1u2, hv1v2, hv1u3, hv1v3⟩,
      ⟨hu2v2, hu2u3, hu2v3⟩, ⟨hv2u3, hv2v3⟩, hu3v3⟩
    have hwNe (x : Fin 15) (hx : x ∈ H') : w ≠ x := (Finset.mem_erase.mp hx).1.symm
    have hlNe (x : Fin 15) (hx : x ∈ H') : x ≠ l := fun h => hlH (h ▸ Finset.mem_of_mem_erase hx)
    have hwl : w ≠ l := fun h => hlH (h ▸ hwH)
    refine fits_M1_of_matching7_struct C (w := w) (u1 := u1) (v1 := v1) (u2 := u2) (v2 := v2)
      (u3 := u3) (v3 := v3) (l := l) ?_
      ⟨hw_no_all _ hu1, hw_no_all _ hv1, hw_no_all _ hu2, hw_no_all _ hv2, hw_no_all _ hu3, hw_no_all _ hv3⟩
      h12 h13 h23 hlno
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hwNe _ hu1, hwNe _ hv1, hwNe _ hv2, hwNe _ hv3, hwNe _ hu2, hwNe _ hu3, hwl⟩,
      ⟨hu1v1, hu1v2, hu1v3, hu1u2, hu1u3, hlNe _ hu1⟩,
      ⟨hv1v2, hv1v3, hv1u2, hv1u3, hlNe _ hv1⟩,
      ⟨hv2v3, Ne.symm hu2v2, hv2u3, hlNe _ hv2⟩,
      ⟨Ne.symm hu2v3, Ne.symm hu3v3, hlNe _ hv3⟩,
      ⟨hu2u3, hlNe _ hu2⟩, hlNe _ hu3⟩
  -- Peel up to 2 vertices of S' from H' using hpeel, then decompose the remainder!
  by_cases hS'0 : S' = ∅
  · have hnoS' : ∀ x ∈ H', ¬ C.Adj l x := fun x hx hadj => by
      have hm : x ∈ S' := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hx, hadj⟩⟩
      simp [hS'0] at hm
    obtain ⟨L, hlen, hnd, hmem, hno⟩ := decompose_maxDeg1 C 3 H' (by omega) fun x hx =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans (hdeg x (Finset.mem_of_mem_erase hx))
    rcases L with _ | ⟨⟨u1, v1⟩, _ | ⟨⟨u2, v2⟩, _ | ⟨⟨u3, v3⟩, _ | _⟩⟩⟩
    all_goals try simp at hlen
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append] at hnd
    have hu1v1_ne : (u1, v1) ≠ (u2, v2) := fun h => by
      have := congrArg Prod.fst h; simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.1 this
    have hu1u3_ne : (u1, v1) ≠ (u3, v3) := fun h => by
      have := congrArg Prod.fst h; simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.2.2.1 this
    have hu2u3_ne : (u2, v2) ≠ (u3, v3) := fun h => by
      have := congrArg Prod.fst h; simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.1.2.1 this
    exact hfinish u1 v1 u2 v2 u3 v3 hnd (hmem (u1, v1) (by simp)).1 (hmem (u1, v1) (by simp)).2
      (hmem (u2, v2) (by simp)).1 (hmem (u2, v2) (by simp)).2 (hmem (u3, v3) (by simp)).1 (hmem (u3, v3) (by simp)).2
      (hno (u1, v1) (by simp) (u2, v2) (by simp) hu1v1_ne) (hno (u1, v1) (by simp) (u3, v3) (by simp) hu1u3_ne) (hno (u2, v2) (by simp) (u3, v3) (by simp) hu2u3_ne)
      ⟨hnoS' _ (hmem (u1, v1) (by simp)).1, hnoS' _ (hmem (u1, v1) (by simp)).2,
       hnoS' _ (hmem (u2, v2) (by simp)).2, hnoS' _ (hmem (u3, v3) (by simp)).2⟩
  · obtain ⟨u2, hu2S'⟩ := Finset.nonempty_iff_ne_empty.mpr hS'0
    have hu2H' : u2 ∈ H' := hS'sub hu2S'
    have hlu2 : C.Adj l u2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hu2S').2).2
    obtain ⟨v2, hv2H', hv2u2, hlv2, h2no, hclosed1, hbal1⟩ :=
      hpeel H' (Finset.Subset.refl _) (fun _ _ y hy _ => hy) hZbal u2 hu2H' hlu2
    let U1 := (H'.erase u2).erase v2
    have hU1card : U1.card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv2u2, hv2H'⟩), Finset.card_erase_of_mem hu2H', hH'6]
    have hU1sub : U1 ⊆ H' := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    by_cases hS'1 : ∃ u3 ∈ U1, C.Adj l u3
    · obtain ⟨u3, hu3U1, hlu3⟩ := hS'1
      obtain ⟨v3, hv3U1, hv3u3, hlv3, h3no, _, _⟩ := hpeel U1 hU1sub hclosed1 hbal1 u3 hu3U1 hlu3
      let U2 := (U1.erase u3).erase v3
      have hU2card : U2.card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv3u3, hv3U1⟩), Finset.card_erase_of_mem hu3U1, hU1card]
      obtain ⟨u1, hu1U2, v1, hv1U2, hu1v1⟩ := Finset.one_lt_card.mp (by omega : 1 < U2.card)
      have hu3u2 : u3 ≠ u2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu3U1)).1
      have hS'eq : ({u2, u3} : Finset (Fin 15)) = S' := Finset.eq_of_subset_of_card_le
        (fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hu2S'
          · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hU1sub hu3U1)).1,
              Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hU1sub hu3U1), hlu3⟩⟩)
        (by rw [Finset.card_pair hu3u2.symm]; omega)
      have hU2noL : ∀ z ∈ U2, ¬ C.Adj l z := fun z hz hadj => by
        have hzH' : z ∈ H' := hU1sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
        have hzS' : z ∈ S' := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzH').1,
          Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hzH', hadj⟩⟩
        rw [← hS'eq] at hzS'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzS'
        rcases hzS' with rfl | rfl
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))).1 rfl
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1 rfl
      have hm (z : Fin 15) (hz : z ∈ U2) : z ∈ U1 ∧ z ≠ u3 ∧ z ≠ v3 ∧ z ≠ u2 ∧ z ≠ v2 := by
        have hz1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
        exact ⟨hz1, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1, (Finset.mem_erase.mp hz).1,
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz1)).1, (Finset.mem_erase.mp hz1).1⟩
      have hu1m := hm u1 hu1U2; have hv1m := hm v1 hv1U2
      have hv3u2 : v3 ≠ u2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv3U1)).1
      have hv3v2 : v3 ≠ v2 := (Finset.mem_erase.mp hv3U1).1
      have hu3v2 : u3 ≠ v2 := (Finset.mem_erase.mp hu3U1).1
      refine hfinish u1 v1 u2 v2 u3 v3 ?_
        (hU1sub hu1m.1) (hU1sub hv1m.1) hu2H' hv2H' (hU1sub hu3U1) (hU1sub hv3U1)
        ⟨fun h => (h2no u1 (hU1sub hu1m.1) hu1m.2.2.2.1 hu1m.2.2.2.2).1 h.symm,
         fun h => (h2no u1 (hU1sub hu1m.1) hu1m.2.2.2.1 hu1m.2.2.2.2).2 h.symm,
         fun h => (h2no v1 (hU1sub hv1m.1) hv1m.2.2.2.1 hv1m.2.2.2.2).1 h.symm,
         fun h => (h2no v1 (hU1sub hv1m.1) hv1m.2.2.2.1 hv1m.2.2.2.2).2 h.symm⟩
        ⟨fun h => (h3no u1 hu1m.1 hu1m.2.1 hu1m.2.2.1).1 h.symm,
         fun h => (h3no u1 hu1m.1 hu1m.2.1 hu1m.2.2.1).2 h.symm,
         fun h => (h3no v1 hv1m.1 hv1m.2.1 hv1m.2.2.1).1 h.symm,
         fun h => (h3no v1 hv1m.1 hv1m.2.1 hv1m.2.2.1).2 h.symm⟩
        ⟨(h2no u3 (hU1sub hu3U1) hu3u2 hu3v2).1, (h2no v3 (hU1sub hv3U1) hv3u2 hv3v2).1,
         (h2no u3 (hU1sub hu3U1) hu3u2 hu3v2).2, (h2no v3 (hU1sub hv3U1) hv3u2 hv3v2).2⟩
        ⟨hU2noL u1 hu1U2, hU2noL v1 hv1U2, hlv2, hlv3⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hu1v1, hu1m.2.2.2.1, hu1m.2.2.2.2, hu1m.2.1, hu1m.2.2.1⟩,
        ⟨hv1m.2.2.2.1, hv1m.2.2.2.2, hv1m.2.1, hv1m.2.2.1⟩,
        ⟨hv2u2.symm, hu3u2.symm, hv3u2.symm⟩, ⟨hu3v2.symm, hv3v2.symm⟩, hv3u3.symm⟩
    · -- No vertex of U1 adjacent to l: decompose U1 (card 4) into 2 pairs!
      push Not at hS'1
      obtain ⟨L, hlen, hnd, hmem, hno⟩ := decompose_maxDeg1 C 2 U1 (by omega) fun x hx =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (hU1sub.trans (Finset.erase_subset _ _)))).trans
          (hdeg x (Finset.mem_of_mem_erase (hU1sub hx)))
      rcases L with _ | ⟨⟨u1, v1⟩, _ | ⟨⟨u3, v3⟩, _ | _⟩⟩
      all_goals try simp at hlen
      simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append] at hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hnd
      rcases hnd with ⟨⟨hu1v1, hu1u3, hu1v3⟩, ⟨hv1u3, hv1v3⟩, hu3v3⟩
      have hu1U1 := (hmem (u1, v1) (by simp)).1
      have hv1U1 := (hmem (u1, v1) (by simp)).2
      have hu3U1 := (hmem (u3, v3) (by simp)).1
      have hv3U1 := (hmem (u3, v3) (by simp)).2
      have hne2 (z : Fin 15) (hz : z ∈ U1) : z ≠ u2 ∧ z ≠ v2 :=
        ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1, (Finset.mem_erase.mp hz).1⟩
      have h13 := hno (u1, v1) (by simp) (u3, v3) (by simp) (fun h => hu1u3 (congrArg Prod.fst h))
      refine hfinish u1 v1 u2 v2 u3 v3 ?_
        (hU1sub hu1U1) (hU1sub hv1U1) hu2H' hv2H' (hU1sub hu3U1) (hU1sub hv3U1)
        ⟨fun h => (h2no u1 (hU1sub hu1U1) (hne2 _ hu1U1).1 (hne2 _ hu1U1).2).1 h.symm,
         fun h => (h2no u1 (hU1sub hu1U1) (hne2 _ hu1U1).1 (hne2 _ hu1U1).2).2 h.symm,
         fun h => (h2no v1 (hU1sub hv1U1) (hne2 _ hv1U1).1 (hne2 _ hv1U1).2).1 h.symm,
         fun h => (h2no v1 (hU1sub hv1U1) (hne2 _ hv1U1).1 (hne2 _ hv1U1).2).2 h.symm⟩
        h13
        ⟨(h2no u3 (hU1sub hu3U1) (hne2 _ hu3U1).1 (hne2 _ hu3U1).2).1,
         (h2no v3 (hU1sub hv3U1) (hne2 _ hv3U1).1 (hne2 _ hv3U1).2).1,
         (h2no u3 (hU1sub hu3U1) (hne2 _ hu3U1).1 (hne2 _ hu3U1).2).2,
         (h2no v3 (hU1sub hv3U1) (hne2 _ hv3U1).1 (hne2 _ hv3U1).2).2⟩
        ⟨hS'1 u1 hu1U1, hS'1 v1 hv1U1, hlv2, hS'1 v3 hv3U1⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hu1v1, (hne2 _ hu1U1).1, (hne2 _ hu1U1).2, hu1u3, hu1v3⟩,
        ⟨(hne2 _ hv1U1).1, (hne2 _ hv1U1).2, hv1u3, hv1v3⟩,
        ⟨hv2u2.symm, (hne2 _ hu3U1).1.symm, (hne2 _ hv3U1).1.symm⟩,
        ⟨(hne2 _ hu3U1).2.symm, (hne2 _ hv3U1).2.symm⟩, hu3v3⟩

/-- Template `T_nonadj` for `M1`: 6-independent set `I`, `x ≁ y ∉ I` with `|N_I(x) ∪ N_I(y)| ≤ 3`. -/
private lemma fits_M1_of_indep6_Tnonadj (C : SimpleGraph (Fin 15))
    {I : Finset (Fin 15)} (hI6 : I.card = 6) (hInd : C.IsIndepSet (I : Set (Fin 15)))
    {x y : Fin 15} (hxI : x ∉ I) (hyI : y ∉ I) (hxy : x ≠ y) (hnoxy : ¬ C.Adj x y)
    (hle3 : (I.filter (fun z => C.Adj x z ∨ C.Adj y z)).card ≤ 3) : Fits M1 C := by
  let U := I.filter (fun z => C.Adj x z ∨ C.Adj y z)
  have hU3 : U.card ≤ 3 := hle3
  have hUI : U ⊆ I := Finset.filter_subset _ _
  obtain ⟨Pad, hPadI, hPadc⟩ := Finset.exists_subset_card_eq (show 3 - U.card ≤ (I \ U).card by
    rw [card_sdiff_sub hUI, hI6]; omega)
  let P := U ∪ Pad
  have hdisjUP : Disjoint U Pad := Finset.disjoint_sdiff.mono_right hPadI
  have hPI : P ⊆ I := Finset.union_subset hUI (hPadI.trans Finset.sdiff_subset)
  have hP3 : P.card = 3 := by rw [Finset.card_union_of_disjoint hdisjUP, hPadc]; omega
  let Q := I \ P
  have hQ3 : Q.card = 3 := by rw [card_sdiff_sub hPI, hI6, hP3]
  let eP := (P.equivFinOfCardEq hP3).symm
  let eQ := (Q.equivFinOfCardEq hQ3).symm
  have hmemP (i : Fin 3) : (eP i).val ∈ I := hPI (eP i).2
  have hmemQ (i : Fin 3) : (eQ i).val ∈ I := Finset.sdiff_subset (eQ i).2
  have hdisjPQ (i j : Fin 3) : (eP i).val ≠ (eQ j).val := fun h =>
    (Finset.mem_sdiff.mp (eQ j).2).2 (h ▸ (eP i).2)
  have hPne (i j : Fin 3) (hij : i ≠ j) : (eP i).val ≠ (eP j).val := fun h => hij (eP.injective (Subtype.ext h))
  have hQne (i j : Fin 3) (hij : i ≠ j) : (eQ i).val ≠ (eQ j).val := fun h => hij (eQ.injective (Subtype.ext h))
  have hnoQ (i : Fin 3) : ¬ C.Adj x (eQ i).val ∧ ¬ C.Adj y (eQ i).val := by
    have hnotU : (eQ i).val ∉ U := fun h => (Finset.mem_sdiff.mp (eQ i).2).2 (Finset.mem_union_left _ h)
    exact ⟨fun h => hnotU (Finset.mem_filter.mpr ⟨hmemQ i, Or.inl h⟩),
           fun h => hnotU (Finset.mem_filter.mpr ⟨hmemQ i, Or.inr h⟩)⟩
  have hxNeI (z : Fin 15) (hz : z ∈ I) : x ≠ z := fun h => hxI (h ▸ hz)
  have hyNeI (z : Fin 15) (hz : z ∈ I) : y ≠ z := fun h => hyI (h ▸ hz)
  let f := vec8 (eQ 0).val (eQ 1).val (eQ 2).val (eP 0).val (eP 1).val x y (eP 2).val
  refine fits_M1_of_fun f (vec8_injective ?_) fun i j hlt hbit => ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hQne 0 1 (by decide), hQne 0 2 (by decide), (hdisjPQ 0 0).symm, (hdisjPQ 1 0).symm,
        (hxNeI _ (hmemQ 0)).symm, (hyNeI _ (hmemQ 0)).symm, (hdisjPQ 2 0).symm⟩,
      ⟨hQne 1 2 (by decide), (hdisjPQ 0 1).symm, (hdisjPQ 1 1).symm,
        (hxNeI _ (hmemQ 1)).symm, (hyNeI _ (hmemQ 1)).symm, (hdisjPQ 2 1).symm⟩,
      ⟨(hdisjPQ 0 2).symm, (hdisjPQ 1 2).symm, (hxNeI _ (hmemQ 2)).symm, (hyNeI _ (hmemQ 2)).symm, (hdisjPQ 2 2).symm⟩,
      ⟨hPne 0 1 (by decide), (hxNeI _ (hmemP 0)).symm, (hyNeI _ (hmemP 0)).symm, hPne 0 2 (by decide)⟩,
      ⟨(hxNeI _ (hmemP 1)).symm, (hyNeI _ (hmemP 1)).symm, hPne 1 2 (by decide)⟩,
      ⟨hxy, hxNeI _ (hmemP 2)⟩, hyNeI _ (hmemP 2)⟩
  · fin_cases i <;> fin_cases j <;>
      (try exact absurd hlt (by decide)) <;>
      (try exact absurd hbit (by decide)) <;>
      dsimp only [f, vec8]
    · exact hInd (hmemQ 0) (hmemQ 1) (hQne 0 1 (by decide))
    · exact hInd (hmemQ 0) (hmemQ 2) (hQne 0 2 (by decide))
    · exact hInd (hmemQ 0) (hmemP 0) (hdisjPQ 0 0).symm
    · exact hInd (hmemQ 0) (hmemP 1) (hdisjPQ 1 0).symm
    · exact fun h => (hnoQ 0).1 h.symm
    · exact fun h => (hnoQ 0).2 h.symm
    · exact hInd (hmemQ 1) (hmemP 0) (hdisjPQ 0 1).symm
    · exact hInd (hmemQ 1) (hmemP 1) (hdisjPQ 1 1).symm
    · exact fun h => (hnoQ 1).1 h.symm
    · exact fun h => (hnoQ 1).2 h.symm
    · exact hInd (hmemQ 1) (hmemP 2) (hdisjPQ 2 1).symm
    · exact hInd (hmemQ 2) (hmemP 0) (hdisjPQ 0 2).symm
    · exact hInd (hmemQ 2) (hmemP 1) (hdisjPQ 1 2).symm
    · exact fun h => (hnoQ 2).1 h.symm
    · exact fun h => (hnoQ 2).2 h.symm
    · exact hInd (hmemQ 2) (hmemP 2) (hdisjPQ 2 2).symm
    · exact hInd (hmemP 0) (hmemP 1) (hPne 0 1 (by decide))
    · exact hInd (hmemP 0) (hmemP 2) (hPne 0 2 (by decide))
    · exact hInd (hmemP 1) (hmemP 2) (hPne 1 2 (by decide))
    · exact hnoxy

/-- Template `T_adj` for `M1`: 6-independent set `I`, `x ~ y ∉ I` with `|N_I(x)| ≤ 2, |N_I(y)| ≤ 2`. -/
private lemma fits_M1_of_indep6_Tadj (C : SimpleGraph (Fin 15)) (hTri : C.CliqueFree 3)
    {I : Finset (Fin 15)} (hI6 : I.card = 6) (hInd : C.IsIndepSet (I : Set (Fin 15)))
    {x y : Fin 15} (hxI : x ∉ I) (hyI : y ∉ I) (hxy : C.Adj x y)
    (hx2 : (I.filter (C.Adj x)).card ≤ 2) (hy2 : (I.filter (C.Adj y)).card ≤ 2) : Fits M1 C := by
  let Nx := I.filter (C.Adj x)
  let Ny := I.filter (C.Adj y)
  have hNx2 : Nx.card ≤ 2 := hx2
  have hNy2 : Ny.card ≤ 2 := hy2
  have hNxI : Nx ⊆ I := Finset.filter_subset _ _
  have hNyI : Ny ⊆ I := Finset.filter_subset _ _
  have hdisjN : Disjoint Nx Ny := Finset.disjoint_left.mpr fun z hzx hzy =>
    no_tri C hTri hxy (Finset.mem_filter.mp hzy).2 (Finset.mem_filter.mp hzx).2.symm
  obtain ⟨Ax, hAxsub, hAxcard⟩ := Finset.exists_subset_card_eq (show 2 - Nx.card ≤ (I \ (Nx ∪ Ny)).card by
    rw [card_sdiff_sub (Finset.union_subset hNxI hNyI), Finset.card_union_of_disjoint hdisjN, hI6]; omega)
  let Px := Nx ∪ Ax
  have hPxI : Px ⊆ I := Finset.union_subset hNxI (hAxsub.trans Finset.sdiff_subset)
  have hPx2 : Px.card = 2 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_left Finset.subset_union_left |>.mono_right hAxsub), hAxcard]
    omega
  have hdisjPxNy : Disjoint Px Ny := Finset.disjoint_union_left.mpr
    ⟨hdisjN, (Finset.disjoint_sdiff.mono_left Finset.subset_union_right |>.mono_right hAxsub).symm⟩
  obtain ⟨Ay, hAysub, hAycard⟩ := Finset.exists_subset_card_eq (show 2 - Ny.card ≤ (I \ (Px ∪ Ny)).card by
    rw [card_sdiff_sub (Finset.union_subset hPxI hNyI), Finset.card_union_of_disjoint hdisjPxNy, hI6, hPx2]; omega)
  let Py := Ny ∪ Ay
  have hPyI : Py ⊆ I := Finset.union_subset hNyI (hAysub.trans Finset.sdiff_subset)
  have hPy2 : Py.card = 2 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_left Finset.subset_union_right |>.mono_right hAysub), hAycard]
    omega
  have hdisjPxPy : Disjoint Px Py := Finset.disjoint_union_right.mpr
    ⟨hdisjPxNy, Finset.disjoint_sdiff.mono_left Finset.subset_union_left |>.mono_right hAysub⟩
  let Q := I \ (Px ∪ Py)
  have hQ2 : Q.card = 2 := by
    rw [card_sdiff_sub (Finset.union_subset hPxI hPyI), Finset.card_union_of_disjoint hdisjPxPy, hI6, hPx2, hPy2]
  let ePx := (Px.equivFinOfCardEq hPx2).symm
  let ePy := (Py.equivFinOfCardEq hPy2).symm
  let eQ := (Q.equivFinOfCardEq hQ2).symm
  have hmPx (i : Fin 2) : (ePx i).val ∈ I := hPxI (ePx i).2
  have hmPy (i : Fin 2) : (ePy i).val ∈ I := hPyI (ePy i).2
  have hmQ (i : Fin 2) : (eQ i).val ∈ I := Finset.sdiff_subset (eQ i).2
  have hno_x_Py (i : Fin 2) : ¬ C.Adj x (ePy i).val := fun h =>
    Finset.disjoint_left.mp hdisjPxPy (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmPy i, h⟩)) (ePy i).2
  have hno_x_Q (i : Fin 2) : ¬ C.Adj x (eQ i).val := fun h =>
    (Finset.mem_sdiff.mp (eQ i).2).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmQ i, h⟩)))
  have hno_y_Px (i : Fin 2) : ¬ C.Adj y (ePx i).val := fun h =>
    Finset.disjoint_left.mp hdisjPxPy (ePx i).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmPx i, h⟩))
  have hno_y_Q (i : Fin 2) : ¬ C.Adj y (eQ i).val := fun h =>
    (Finset.mem_sdiff.mp (eQ i).2).2 (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmQ i, h⟩)))
  have hPxPy (i j : Fin 2) : (ePx i).val ≠ (ePy j).val := fun h => Finset.disjoint_left.mp hdisjPxPy (ePx i).2 (h ▸ (ePy j).2)
  have hPxQ (i j : Fin 2) : (ePx i).val ≠ (eQ j).val := fun h => (Finset.mem_sdiff.mp (eQ j).2).2 (Finset.mem_union_left _ (h ▸ (ePx i).2))
  have hPyQ (i j : Fin 2) : (ePy i).val ≠ (eQ j).val := fun h => (Finset.mem_sdiff.mp (eQ j).2).2 (Finset.mem_union_right _ (h ▸ (ePy i).2))
  have hPxne : (ePx 0).val ≠ (ePx 1).val := fun h => absurd (ePx.injective (Subtype.ext h)) (by decide)
  have hPyne : (ePy 0).val ≠ (ePy 1).val := fun h => absurd (ePy.injective (Subtype.ext h)) (by decide)
  have hQne : (eQ 0).val ≠ (eQ 1).val := fun h => absurd (eQ.injective (Subtype.ext h)) (by decide)
  have hxNeI (z : Fin 15) (hz : z ∈ I) : x ≠ z := fun h => hxI (h ▸ hz)
  have hyNeI (z : Fin 15) (hz : z ∈ I) : y ≠ z := fun h => hyI (h ▸ hz)
  let f := vec8 (ePy 0).val (eQ 0).val (eQ 1).val (ePx 0).val (ePx 1).val x (ePy 1).val y
  refine fits_M1_of_fun f (vec8_injective ?_) fun i j hlt hbit => ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hPyQ 0 0, hPyQ 0 1, (hPxPy 0 0).symm, (hPxPy 1 0).symm, (hxNeI _ (hmPy 0)).symm, hPyne, (hyNeI _ (hmPy 0)).symm⟩,
      ⟨hQne, (hPxQ 0 0).symm, (hPxQ 1 0).symm, (hxNeI _ (hmQ 0)).symm, (hPyQ 1 0).symm, (hyNeI _ (hmQ 0)).symm⟩,
      ⟨(hPxQ 0 1).symm, (hPxQ 1 1).symm, (hxNeI _ (hmQ 1)).symm, (hPyQ 1 1).symm, (hyNeI _ (hmQ 1)).symm⟩,
      ⟨hPxne, (hxNeI _ (hmPx 0)).symm, hPxPy 0 1, (hyNeI _ (hmPx 0)).symm⟩,
      ⟨(hxNeI _ (hmPx 1)).symm, hPxPy 1 1, (hyNeI _ (hmPx 1)).symm⟩,
      ⟨hxNeI _ (hmPy 1), hxy.ne⟩, (hyNeI _ (hmPy 1)).symm⟩
  · fin_cases i <;> fin_cases j <;>
      (try exact absurd hlt (by decide)) <;>
      (try exact absurd hbit (by decide)) <;>
      dsimp only [f, vec8]
    · exact hInd (hmPy 0) (hmQ 0) (hPyQ 0 0)
    · exact hInd (hmPy 0) (hmQ 1) (hPyQ 0 1)
    · exact hInd (hmPy 0) (hmPx 0) (hPxPy 0 0).symm
    · exact hInd (hmPy 0) (hmPx 1) (hPxPy 1 0).symm
    · exact fun h => hno_x_Py 0 h.symm
    · exact hInd (hmPy 0) (hmPy 1) hPyne
    · exact hInd (hmQ 0) (hmPx 0) (hPxQ 0 0).symm
    · exact hInd (hmQ 0) (hmPx 1) (hPxQ 1 0).symm
    · exact fun h => hno_x_Q 0 h.symm
    · exact hInd (hmQ 0) (hmPy 1) (hPyQ 1 0).symm
    · exact fun h => hno_y_Q 0 h.symm
    · exact hInd (hmQ 1) (hmPx 0) (hPxQ 0 1).symm
    · exact hInd (hmQ 1) (hmPx 1) (hPxQ 1 1).symm
    · exact fun h => hno_x_Q 1 h.symm
    · exact hInd (hmQ 1) (hmPy 1) (hPyQ 1 1).symm
    · exact fun h => hno_y_Q 1 h.symm
    · exact hInd (hmPx 0) (hmPx 1) hPxne
    · exact fun h => hno_y_Px 0 h.symm
    · exact fun h => hno_y_Px 1 h.symm
    · exact hno_x_Py 1

/-- Helper for `fits_M1_of_indep6` when `|L| = 2` and `|H| = 7`. -/
private lemma fits_M1_of_indep6_L2 (C : SimpleGraph (Fin 15)) (hTri : C.CliqueFree 3)
    {I R L H : Finset (Fin 15)} (hI6 : I.card = 6) (hH7 : H.card = 7) (hL2 : L.card = 2)
    (hHL_disj : Disjoint H L) (hHR : H ⊆ R)
    (h1 : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬ C.Adj x y → 4 ≤ (I.filter (fun z => C.Adj x z ∨ C.Adj y z)).card)
    (hLpair : ∀ x ∈ L, ∀ y ∈ L, x ≠ y →
      (I.filter (C.Adj x)).card = 2 ∧ (I.filter (C.Adj y)).card = 2 ∧
      Disjoint (I.filter (C.Adj x)) (I.filter (C.Adj y)))
    (hHge3 : ∀ x ∈ H, 3 ≤ (I.filter (C.Adj x)).card)
    (hHdeg1 : ∀ x ∈ H, (H.filter (C.Adj x)).card ≤ 1) :
    Fits M1 C := by
  obtain ⟨l1, hl1L, l2, hl2L, hl12⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
  have hp12 := hLpair l1 hl1L l2 hl2L hl12
  let Z := H.filter (fun x => (H.filter (C.Adj x)).card = 0)
  let MH := H \ Z
  have hMHeven : Even MH.card := by
    have hsum_eq : ∑ x ∈ H, (H.filter (C.Adj x)).card = MH.card := by
      have hpart : H = Z ∪ MH := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
      have h1s : ∑ x ∈ H, (H.filter (C.Adj x)).card = ∑ x ∈ Z ∪ MH, (H.filter (C.Adj x)).card :=
        Finset.sum_congr hpart fun _ _ => rfl
      rw [h1s, Finset.sum_union Finset.disjoint_sdiff]
      have hZ0 : ∑ x ∈ Z, (H.filter (C.Adj x)).card = 0 :=
        Finset.sum_eq_zero fun x hx => (Finset.mem_filter.mp hx).2
      have hM1 : ∀ x ∈ MH, (H.filter (C.Adj x)).card = 1 := fun x hx => by
        have h1d := hHdeg1 x (Finset.mem_sdiff.mp hx).1
        have h0 : (H.filter (C.Adj x)).card ≠ 0 := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, h⟩)
        omega
      have hMsum : ∑ x ∈ MH, (H.filter (C.Adj x)).card = ∑ _ ∈ MH, 1 := Finset.sum_congr rfl hM1
      rw [hZ0, zero_add, hMsum, Finset.sum_const, smul_eq_mul, mul_one]
    rw [← hsum_eq]
    exact sum_deg_even C H
  have hZcard : Z.card + MH.card = 7 := by
    have hsub : Z ⊆ H := Finset.filter_subset _ _
    have h1c : MH.card = H.card - Z.card := card_sdiff_sub hsub
    have hle := Finset.card_le_card hsub
    omega
  have hZodd : Z.card = 1 ∨ Z.card = 3 ∨ Z.card = 5 ∨ Z.card = 7 := by
    rcases hMHeven with ⟨k, hk⟩; omega
  -- Helper: attempt to embed H ∪ {l} via fits_M1_of_matching7_plus!
  have htry : ∀ l ∈ L,
      ((H.filter (C.Adj l)).card ≤ 2) ∨
      ((H.filter (C.Adj l)).card = 3 ∧ 1 ≤ (Z.filter (C.Adj l)).card ∧
        2 * ((Z.filter (C.Adj l)).card - 1) ≤ Z.card - 1) → Fits M1 C := by
    intro l hlL hok
    have hlH : l ∉ H := Finset.disjoint_right.mp hHL_disj hlL
    have hwex : ∃ w ∈ Z, ((H.filter (C.Adj l)).erase w).card ≤ 2 ∧
        2 * (((H.erase w).filter (fun x => (H.filter (C.Adj x)).card = 0 ∧ C.Adj l x)).card) ≤
          ((H.erase w).filter (fun x => (H.filter (C.Adj x)).card = 0)).card := by
      by_cases hzl : (Z.filter (C.Adj l)).Nonempty
      · obtain ⟨w, hwzl⟩ := hzl
        have hwZ : w ∈ Z := (Finset.mem_filter.mp hwzl).1
        have hlw : C.Adj l w := (Finset.mem_filter.mp hwzl).2
        have hwHl : w ∈ H.filter (C.Adj l) := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hwZ).1, hlw⟩
        refine ⟨w, hwZ, ?_, ?_⟩
        · rw [Finset.card_erase_of_mem hwHl]; rcases hok with h2 | ⟨h3, _, _⟩ <;> omega
        · have heq1 : (H.erase w).filter (fun x => (H.filter (C.Adj x)).card = 0 ∧ C.Adj l x) = (Z.filter (C.Adj l)).erase w := by
            ext z; simp only [Z, Finset.mem_filter, Finset.mem_erase]; tauto
          have heq2 : (H.erase w).filter (fun x => (H.filter (C.Adj x)).card = 0) = Z.erase w := by
            ext z; simp only [Z, Finset.mem_filter, Finset.mem_erase]; tauto
          rw [heq1, heq2, Finset.card_erase_of_mem hwzl, Finset.card_erase_of_mem hwZ]
          rcases hok with h2 | ⟨_, _, hbal⟩
          · have hle : (Z.filter (C.Adj l)).card ≤ 2 :=
              (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans h2
            have hpos : 1 ≤ (Z.filter (C.Adj l)).card := Finset.card_pos.mpr ⟨w, hwzl⟩
            have hleZ : (Z.filter (C.Adj l)).card ≤ Z.card := Finset.card_le_card (Finset.filter_subset _ _)
            rcases hZodd with h1o | h3o | h5o | h7o <;> omega
          · exact hbal
      · obtain ⟨w, hwZ⟩ := Finset.card_pos.mp (by rcases hZodd with h | h | h | h <;> omega : 0 < Z.card)
        have hzl0 : (Z.filter (C.Adj l)).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hzl)
        have h2 : (H.filter (C.Adj l)).card ≤ 2 := by
          rcases hok with h | ⟨_, h1z, _⟩
          · exact h
          · omega
        refine ⟨w, hwZ, (Finset.card_le_card (Finset.erase_subset _ _)).trans h2, ?_⟩
        have heq1 : (H.erase w).filter (fun x => (H.filter (C.Adj x)).card = 0 ∧ C.Adj l x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro z hz ⟨hz0, hzl'⟩
          exact hzl ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hz, hz0⟩, hzl'⟩⟩
        rw [heq1]; simp
    obtain ⟨w, hwZ, hS'2, hZb⟩ := hwex
    exact fits_M1_of_matching7_plus C hTri hH7 hHdeg1 hlH (Finset.mem_filter.mp hwZ).1 (Finset.mem_filter.mp hwZ).2 hS'2 hZb
  -- Prove the 2 key constraints between N_H(l1) and N_H(l2):
  -- (1) Disjoint (H.filter (C.Adj l1)) (H.filter (C.Adj l2))
  have hdisj12 : Disjoint (H.filter (C.Adj l1)) (H.filter (C.Adj l2)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxH := (Finset.mem_filter.mp hx1).1
    have h3 := hHge3 x hxH
    have hdisj_x1 : Disjoint (I.filter (C.Adj x)) (I.filter (C.Adj l1)) :=
      Finset.disjoint_left.mpr fun z hzx hzl => no_tri C hTri (Finset.mem_filter.mp hx1).2.symm (Finset.mem_filter.mp hzl).2 (Finset.mem_filter.mp hzx).2.symm
    have hdisj_x2 : Disjoint (I.filter (C.Adj x)) (I.filter (C.Adj l2)) :=
      Finset.disjoint_left.mpr fun z hzx hzl => no_tri C hTri (Finset.mem_filter.mp hx2).2.symm (Finset.mem_filter.mp hzl).2 (Finset.mem_filter.mp hzx).2.symm
    have hsub : I.filter (C.Adj x) ∪ (I.filter (C.Adj l1) ∪ I.filter (C.Adj l2)) ⊆ I :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_x1, hdisj_x2⟩),
        Finset.card_union_of_disjoint hp12.2.2, hp12.1, hp12.2.1, hI6] at hle
    omega
  -- (2) At most 2 vertices y ∈ H.filter (C.Adj l2) have a neighbor x ∈ H.filter (C.Adj l1)!
  let Mboth := (H.filter (C.Adj l2)).filter (fun y => ∃ x ∈ H.filter (C.Adj l1), C.Adj x y)
  have hMboth_le2 : Mboth.card ≤ 2 := by
    by_contra hgt
    let Rem := I \ (I.filter (C.Adj l1) ∪ I.filter (C.Adj l2))
    have hRem2 : Rem.card = 2 := by
      rw [card_sdiff_sub (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          Finset.card_union_of_disjoint hp12.2.2, hp12.1, hp12.2.1, hI6]
    have hmap : ∀ y ∈ Mboth, ∃ r ∈ Rem, ∃ x ∈ H.filter (C.Adj l1), C.Adj x y ∧
        I.filter (C.Adj x) = insert r (I.filter (C.Adj l2)) := by
      intro y hy
      obtain ⟨hy2, x, hx1, hxy⟩ := Finset.mem_filter.mp hy
      have hxH := (Finset.mem_filter.mp hx1).1
      have hyH := (Finset.mem_filter.mp hy2).1
      have hdx : Disjoint (I.filter (C.Adj x)) (I.filter (C.Adj y)) :=
        Finset.disjoint_left.mpr fun z hzx hzy => no_tri C hTri hxy (Finset.mem_filter.mp hzy).2 (Finset.mem_filter.mp hzx).2.symm
      have hx3 : (I.filter (C.Adj x)).card = 3 := by
        have hle := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (C.Adj x) I) (Finset.filter_subset (C.Adj y) I))
        rw [Finset.card_union_of_disjoint hdx, hI6] at hle
        have := hHge3 x hxH; have := hHge3 y hyH; omega
      have hxy_comp : I.filter (C.Adj x) ∪ I.filter (C.Adj y) = I :=
        Finset.eq_of_subset_of_card_le (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (by rw [Finset.card_union_of_disjoint hdx, hI6]; have := hHge3 y hyH; omega)
      have hl2sub : I.filter (C.Adj l2) ⊆ I.filter (C.Adj x) := fun z hz => by
        have hzI := (Finset.mem_filter.mp hz).1
        rcases Finset.mem_union.mp (hxy_comp.symm ▸ hzI) with h | h
        · exact h
        · exact absurd (no_tri C hTri (Finset.mem_filter.mp hy2).2.symm (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp h).2.symm) id
      have hdiff1 : (I.filter (C.Adj x) \ I.filter (C.Adj l2)).card = 1 := by
        rw [card_sdiff_sub hl2sub, hx3, hp12.2.1]
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hdiff1
      have hrm : r ∈ I.filter (C.Adj x) \ I.filter (C.Adj l2) := hr ▸ Finset.mem_singleton_self r
      have hrI : r ∈ I := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hrm).1).1
      have hrnot1 : r ∉ I.filter (C.Adj l1) := fun h =>
        no_tri C hTri (Finset.mem_filter.mp hx1).2.symm (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hrm).1).2.symm
      refine ⟨r, Finset.mem_sdiff.mpr ⟨hrI, fun h => by rcases Finset.mem_union.mp h with h1' | h2'; exact hrnot1 h1'; exact (Finset.mem_sdiff.mp hrm).2 h2'⟩,
        x, hx1, hxy, ?_⟩
      ext z; simp only [Finset.mem_insert]
      constructor
      · intro hz
        by_cases hz2 : z ∈ I.filter (C.Adj l2)
        · exact Or.inr hz2
        · exact Or.inl (Finset.mem_singleton.mp (hr ▸ Finset.mem_sdiff.mpr ⟨hz, hz2⟩))
      · rintro (rfl | hz2)
        · exact (Finset.mem_sdiff.mp hrm).1
        · exact hl2sub hz2
    choose fr hrRem fx hx1 hxy heq using hmap
    have hnotinj : ¬ Set.InjOn (fun y => if h : y ∈ Mboth then fr y h else 0) (Mboth : Set (Fin 15)) := by
      intro hinj
      have hsub : Mboth.image (fun y => if h : y ∈ Mboth then fr y h else 0) ⊆ Rem := by
        intro r hr; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr; simp only [dif_pos hy]; exact hrRem y hy
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, hRem2] at hle
      omega
    simp only [Set.InjOn, not_forall] at hnotinj
    obtain ⟨y1, hy1, y2, hy2, hreq, hy12⟩ := hnotinj
    simp only [Finset.mem_coe] at hy1 hy2
    simp only [dif_pos hy1, dif_pos hy2] at hreq
    have hx12 : fx y1 hy1 ≠ fx y2 hy2 := fun h => by
      have h2 : 2 ≤ (H.filter (C.Adj (fx y1 hy1))).card := Finset.one_lt_card.mpr
        ⟨y1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hy1).1).1, hxy y1 hy1⟩,
         y2, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hy2).1).1, h ▸ hxy y2 hy2⟩, hy12⟩
      have := hHdeg1 (fx y1 hy1) (Finset.mem_filter.mp (hx1 y1 hy1)).1; omega
    have hno_x12 : ¬ C.Adj (fx y1 hy1) (fx y2 hy2) := fun h =>
      no_tri C hTri (Finset.mem_filter.mp (hx1 y1 hy1)).2 h (Finset.mem_filter.mp (hx1 y2 hy2)).2.symm
    have hu_eq : I.filter (fun z => C.Adj (fx y1 hy1) z ∨ C.Adj (fx y2 hy2) z) = I.filter (C.Adj (fx y1 hy1)) := by
      ext z; simp only [Finset.mem_filter]
      have heq12 : I.filter (C.Adj (fx y1 hy1)) = I.filter (C.Adj (fx y2 hy2)) := by
        rw [heq y1 hy1, heq y2 hy2, hreq]
      constructor
      · rintro ⟨hzI, h | h⟩
        · exact ⟨hzI, h⟩
        · exact Finset.mem_filter.mp (heq12 ▸ Finset.mem_filter.mpr ⟨hzI, h⟩)
      · rintro ⟨hzI, h⟩; exact ⟨hzI, Or.inl h⟩
    have hcard3 : (I.filter (fun z => C.Adj (fx y1 hy1) z ∨ C.Adj (fx y2 hy2) z)).card ≤ 3 := by
      rw [hu_eq, heq y1 hy1]
      exact (Finset.card_insert_le _ _).trans (by rw [hp12.2.1])
    have := h1 (fx y1 hy1) (hHR (Finset.mem_filter.mp (hx1 y1 hy1)).1)
      (fx y2 hy2) (hHR (Finset.mem_filter.mp (hx1 y2 hy2)).1) hx12 hno_x12
    omega
  -- Helper: any l ∈ L hits at most MH.card / 2 vertices of MH!
  have hMH_hit : ∀ l ∈ L, 2 * (MH.filter (C.Adj l)).card ≤ MH.card := by
    intro l _
    have hdisj_mates : Disjoint (MH.filter (C.Adj l)) (MH.filter (fun y => ∃ x ∈ MH.filter (C.Adj l), C.Adj x y)) :=
      Finset.disjoint_left.mpr fun y hy1 hy2 => by
        obtain ⟨_, x, hx, hxy⟩ := Finset.mem_filter.mp hy2
        exact no_tri C hTri (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy1).2.symm
    have hmate_card : (MH.filter (C.Adj l)).card ≤ (MH.filter (fun y => ∃ x ∈ MH.filter (C.Adj l), C.Adj x y)).card := by
      have hexm : ∀ x ∈ MH.filter (C.Adj l), ∃ y ∈ MH.filter (fun y => ∃ x ∈ MH.filter (C.Adj l), C.Adj x y), C.Adj x y := by
        intro x hx
        have hxMH := (Finset.mem_filter.mp hx).1
        have hxH := (Finset.mem_sdiff.mp hxMH).1
        have hpos : 0 < (H.filter (C.Adj x)).card := Nat.pos_of_ne_zero fun h0 =>
          (Finset.mem_sdiff.mp hxMH).2 (Finset.mem_filter.mpr ⟨hxH, h0⟩)
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
        obtain ⟨hyH, hxy⟩ := Finset.mem_filter.mp hy
        have hyMH : y ∈ MH := Finset.mem_sdiff.mpr ⟨hyH, fun h0 => by
          have : 0 < (H.filter (C.Adj y)).card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxH, hxy.symm⟩⟩
          have := (Finset.mem_filter.mp h0).2; omega⟩
        exact ⟨y, Finset.mem_filter.mpr ⟨hyMH, x, hx, hxy⟩, hxy⟩
      choose fm hm hadjm using hexm
      have hinj : Set.InjOn (fun x => if h : x ∈ MH.filter (C.Adj l) then fm x h else 0) (MH.filter (C.Adj l) : Set (Fin 15)) := by
        intro x1 hx1 x2 hx2 hfeq
        simp only [Finset.mem_coe] at hx1 hx2
        simp only [dif_pos hx1, dif_pos hx2] at hfeq
        by_contra hx12
        have hyH : fm x1 hx1 ∈ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hm x1 hx1)).1).1
        have h2 : 2 ≤ (H.filter (C.Adj (fm x1 hx1))).card := Finset.one_lt_card.mpr
          ⟨x1, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).1, (hadjm x1 hx1).symm⟩,
           x2, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).1, (hfeq ▸ hadjm x2 hx2).symm⟩, hx12⟩
        have := hHdeg1 _ hyH; omega
      have hsub : (MH.filter (C.Adj l)).image (fun x => if h : x ∈ MH.filter (C.Adj l) then fm x h else 0) ⊆
          MH.filter (fun y => ∃ x ∈ MH.filter (C.Adj l), C.Adj x y) := by
        intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; simp only [dif_pos hx]; exact hm x hx
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    have hle := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (C.Adj l) MH)
      (Finset.filter_subset (fun y => ∃ x ∈ MH.filter (C.Adj l), C.Adj x y) MH))
    rw [Finset.card_union_of_disjoint hdisj_mates] at hle
    omega
  -- Now finish |L| = 2 by checking l1 then l2!
  have hsplit_hit : ∀ l : Fin 15, (H.filter (C.Adj l)).card = (Z.filter (C.Adj l)).card + (MH.filter (C.Adj l)).card := by
    intro l
    have hpart : H.filter (C.Adj l) = Z.filter (C.Adj l) ∪ MH.filter (C.Adj l) := by
      ext x; simp only [Z, MH, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]; tauto
    rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hZdisj : (Z.filter (C.Adj l1)).card + (Z.filter (C.Adj l2)).card ≤ Z.card := by
    have hdj : Disjoint (Z.filter (C.Adj l1)) (Z.filter (C.Adj l2)) :=
      hdisj12.mono (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    rw [← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hHdisj : (H.filter (C.Adj l1)).card + (H.filter (C.Adj l2)).card ≤ 7 := by
    rw [← Finset.card_union_of_disjoint hdisj12, ← hH7]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hM_bound : 2 * (MH.filter (C.Adj l1)).card + 2 * (MH.filter (C.Adj l2)).card ≤ MH.card + 2 * Mboth.card := by
    let N1 := MH.filter (C.Adj l1)
    let N2 := MH.filter (C.Adj l2)
    let N2' := N2.filter (fun y => ¬ ∃ x ∈ H.filter (C.Adj l1), C.Adj x y)
    have hN2split : N2.card ≤ N2'.card + Mboth.card := by
      have hsub : N2 ⊆ N2' ∪ Mboth := fun y hy => by
        by_cases hex : ∃ x ∈ H.filter (C.Adj l1), C.Adj x y
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1, (Finset.mem_filter.mp hy).2⟩, hex⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, hex⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hN12disj : Disjoint N1 N2' := hdisj12.mono
      (Finset.filter_subset_filter _ Finset.sdiff_subset)
      ((Finset.filter_subset _ _).trans (Finset.filter_subset_filter _ Finset.sdiff_subset))
    let S12 := N1 ∪ N2'
    have hS12ind : C.IsIndepSet (S12 : Set (Fin 15)) := by
      intro x hx y hy _ hxy
      rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
      · exact no_tri C hTri (Finset.mem_filter.mp hx1).2 hxy (Finset.mem_filter.mp hy1).2.symm
      · exact (Finset.mem_filter.mp hy2).2 ⟨x, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).1, (Finset.mem_filter.mp hx1).2⟩, hxy⟩
      · exact (Finset.mem_filter.mp hx2).2 ⟨y, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hy1).1).1, (Finset.mem_filter.mp hy1).2⟩, hxy.symm⟩
      · exact no_tri C hTri (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2 hxy (Finset.mem_filter.mp (Finset.mem_filter.mp hy2).1).2.symm
    let Mates := MH.filter (fun y => ∃ x ∈ S12, C.Adj x y)
    have hdisjSM : Disjoint S12 Mates := Finset.disjoint_left.mpr fun y hyS hyM => by
      obtain ⟨_, x, hxS, hxy⟩ := Finset.mem_filter.mp hyM
      exact hS12ind hxS hyS hxy.ne hxy
    have hS12sub : S12 ⊆ MH := Finset.union_subset (Finset.filter_subset _ _) ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    have hcard_mates : S12.card ≤ Mates.card := by
      have hexm : ∀ x ∈ S12, ∃ y ∈ Mates, C.Adj x y := by
        intro x hx
        have hxMH := hS12sub hx
        have hxH := (Finset.mem_sdiff.mp hxMH).1
        have hpos : 0 < (H.filter (C.Adj x)).card := Nat.pos_of_ne_zero fun h0 =>
          (Finset.mem_sdiff.mp hxMH).2 (Finset.mem_filter.mpr ⟨hxH, h0⟩)
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
        obtain ⟨hyH, hxy⟩ := Finset.mem_filter.mp hy
        have hyMH : y ∈ MH := Finset.mem_sdiff.mpr ⟨hyH, fun h0 => by
          have : 0 < (H.filter (C.Adj y)).card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxH, hxy.symm⟩⟩
          have := (Finset.mem_filter.mp h0).2; omega⟩
        exact ⟨y, Finset.mem_filter.mpr ⟨hyMH, x, hx, hxy⟩, hxy⟩
      choose fm hm hadjm using hexm
      have hinj : Set.InjOn (fun x => if h : x ∈ S12 then fm x h else 0) (S12 : Set (Fin 15)) := by
        intro x1 hx1 x2 hx2 hfeq
        simp only [Finset.mem_coe] at hx1 hx2
        simp only [dif_pos hx1, dif_pos hx2] at hfeq
        by_contra hx12
        have hyH : fm x1 hx1 ∈ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hm x1 hx1)).1).1
        have h2 : 2 ≤ (H.filter (C.Adj (fm x1 hx1))).card := Finset.one_lt_card.mpr
          ⟨x1, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hS12sub hx1)).1, (hadjm x1 hx1).symm⟩,
           x2, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hS12sub hx2)).1, (hfeq ▸ hadjm x2 hx2).symm⟩, hx12⟩
        have := hHdeg1 _ hyH; omega
      have hsub : S12.image (fun x => if h : x ∈ S12 then fm x h else 0) ⊆ Mates := by
        intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; simp only [dif_pos hx]; exact hm x hx
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    have hle := Finset.card_le_card (Finset.union_subset hS12sub (Finset.filter_subset (fun y => ∃ x ∈ S12, C.Adj x y) MH))
    rw [Finset.card_union_of_disjoint hdisjSM, Finset.card_union_of_disjoint hN12disj] at hle
    have hS12c : S12.card = N1.card + N2'.card := Finset.card_union_of_disjoint hN12disj
    have hN1d : N1.card = (MH.filter (C.Adj l1)).card := rfl
    have hN2d : N2.card = (MH.filter (C.Adj l2)).card := rfl
    omega
  have hok12 : (((H.filter (C.Adj l1)).card ≤ 2) ∨
        ((H.filter (C.Adj l1)).card = 3 ∧ 1 ≤ (Z.filter (C.Adj l1)).card ∧
          2 * ((Z.filter (C.Adj l1)).card - 1) ≤ Z.card - 1)) ∨
      (((H.filter (C.Adj l2)).card ≤ 2) ∨
        ((H.filter (C.Adj l2)).card = 3 ∧ 1 ≤ (Z.filter (C.Adj l2)).card ∧
          2 * ((Z.filter (C.Adj l2)).card - 1) ≤ Z.card - 1)) := by
    have hs1 := hsplit_hit l1; have hs2 := hsplit_hit l2
    have hm1 := hMH_hit l1 hl1L; have hm2 := hMH_hit l2 hl2L
    rcases hZodd with hZ | hZ | hZ | hZ <;> omega
  rcases hok12 with hok1 | hok2
  · exact htry l1 hl1L hok1
  · exact htry l2 hl2L hok2

/-- Case `α(C) = 6` for `M1`: if `C` has a 6-independent set `I` (and no 7-independent set), `M1` fits! -/
private lemma fits_M1_of_indep6 (C : SimpleGraph (Fin 15)) (hTri : C.CliqueFree 3)
    (_hNo7 : ¬ ∃ I : Finset (Fin 15), I.card = 7 ∧ C.IsIndepSet (I : Set (Fin 15)))
    (I : Finset (Fin 15)) (hI6 : I.card = 6) (hInd : C.IsIndepSet (I : Set (Fin 15))) :
    Fits M1 C := by
  let R : Finset (Fin 15) := Iᶜ
  have hR9 : R.card = 9 := by rw [Finset.card_compl, Fintype.card_fin, hI6]
  have hRnotI (x : Fin 15) (hx : x ∈ R) : x ∉ I := Finset.mem_compl.mp hx
  -- Check if T_nonadj or T_adj fires
  by_cases h1 : ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ ¬ C.Adj x y ∧ (I.filter (fun z => C.Adj x z ∨ C.Adj y z)).card ≤ 3
  · obtain ⟨x, hx, y, hy, hxy, hno, h3⟩ := h1
    exact fits_M1_of_indep6_Tnonadj C hI6 hInd (hRnotI x hx) (hRnotI y hy) hxy hno h3
  by_cases h2 : ∃ x ∈ R, ∃ y ∈ R, C.Adj x y ∧ (I.filter (C.Adj x)).card ≤ 2 ∧ (I.filter (C.Adj y)).card ≤ 2
  · obtain ⟨x, hx, y, hy, hadj, hx2, hy2⟩ := h2
    exact fits_M1_of_indep6_Tadj C hTri hI6 hInd (hRnotI x hx) (hRnotI y hy) hadj hx2 hy2
  push Not at h1 h2
  let L := R.filter (fun x => (I.filter (C.Adj x)).card ≤ 2)
  let H := R \ L
  have hLI : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ¬ C.Adj x y := fun x hx y hy _ hadj => by
    have := h2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hadj (Finset.mem_filter.mp hx).2
    have := (Finset.mem_filter.mp hy).2; omega
  have hLpair : ∀ x ∈ L, ∀ y ∈ L, x ≠ y →
      (I.filter (C.Adj x)).card = 2 ∧ (I.filter (C.Adj y)).card = 2 ∧
      Disjoint (I.filter (C.Adj x)) (I.filter (C.Adj y)) := by
    intro x hx y hy hxy
    have hno := hLI x hx y hy hxy
    have hge4 := h1 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy hno
    have hx2 := (Finset.mem_filter.mp hx).2
    have hy2 := (Finset.mem_filter.mp hy).2
    have heq : I.filter (fun z => C.Adj x z ∨ C.Adj y z) = I.filter (C.Adj x) ∪ I.filter (C.Adj y) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    rw [heq] at hge4
    have hcap := Finset.card_union_add_card_inter (I.filter (C.Adj x)) (I.filter (C.Adj y))
    have hinter0 : (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card = 0 := by omega
    exact ⟨by omega, by omega, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)⟩
  have hLle3 : L.card ≤ 3 := by
    by_contra hgt
    have hsum : ∑ x ∈ L, (I.filter (C.Adj x)).card = (L.biUnion (fun x => I.filter (C.Adj x))).card := by
      symm; refine Finset.card_biUnion fun x hx y hy hxy => (hLpair x hx y hy hxy).2.2
    have hle6 : (L.biUnion (fun x => I.filter (C.Adj x))).card ≤ 6 :=
      (Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)).trans (by omega)
    have hge8 : 8 ≤ ∑ x ∈ L, (I.filter (C.Adj x)).card := by
      have h2all : ∀ x ∈ L, 2 ≤ (I.filter (C.Adj x)).card := fun x hx => by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
        by_cases hxa : a = x
        · exact (hLpair x hx b hb (fun h => hab (hxa.trans h))).1.ge
        · exact (hLpair x hx a ha (fun h => hxa h.symm)).1.ge
      calc 8 ≤ 2 * L.card := by omega
        _ = ∑ _ ∈ L, 2 := by rw [Finset.sum_const, smul_eq_mul]; omega
        _ ≤ ∑ x ∈ L, (I.filter (C.Adj x)).card := Finset.sum_le_sum h2all
    omega
  have hHge3 : ∀ x ∈ H, 3 ≤ (I.filter (C.Adj x)).card := fun x hx => by
    have hxR := (Finset.mem_sdiff.mp hx).1
    have hxnotL := (Finset.mem_sdiff.mp hx).2
    by_contra hlt
    exact hxnotL (Finset.mem_filter.mpr ⟨hxR, by omega⟩)
  have hHdeg1 : ∀ x ∈ H, (H.filter (C.Adj x)).card ≤ 1 := by
    intro x hx
    by_contra hgt
    obtain ⟨y1, hy1f, y2, hy2f, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.filter (C.Adj x)).card)
    obtain ⟨hy1H, hxy1⟩ := Finset.mem_filter.mp hy1f
    obtain ⟨hy2H, hxy2⟩ := Finset.mem_filter.mp hy2f
    have hno12 : ¬ C.Adj y1 y2 := fun h => no_tri C hTri hxy1 h hxy2.symm
    have hsub : I.filter (fun z => C.Adj y1 z ∨ C.Adj y2 z) ⊆ I \ I.filter (C.Adj x) := by
      intro z hz
      obtain ⟨hzI, h12⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_sdiff.mpr ⟨hzI, fun hzx => ?_⟩
      rcases h12 with h | h
      · exact no_tri C hTri hxy1 h (Finset.mem_filter.mp hzx).2.symm
      · exact no_tri C hTri hxy2 h (Finset.mem_filter.mp hzx).2.symm
    have hle3 : (I.filter (fun z => C.Adj y1 z ∨ C.Adj y2 z)).card ≤ 3 := by
      have := Finset.card_le_card hsub
      rw [card_sdiff_sub (Finset.filter_subset _ _), hI6] at this
      have := hHge3 x hx; omega
    have := h1 y1 (Finset.mem_sdiff.mp hy1H).1 y2 (Finset.mem_sdiff.mp hy2H).1 hy12 hno12
    omega
  -- Cases on L.card ∈ {0, 1, 2, 3}!
  have hHcard : H.card = 9 - L.card := by
    rw [card_sdiff_sub (Finset.filter_subset _ _), hR9]
  by_cases hL1 : L.card ≤ 1
  · obtain ⟨U, hUH, hU8⟩ := Finset.exists_subset_card_eq (show 8 ≤ H.card by omega)
    exact fits_M1_of_maxDeg1 C hU8 fun x hx =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hUH)).trans (hHdeg1 x (hUH hx))
  · by_cases hL3 : L.card = 3
    · -- L = {l1, l2, l3}, disjoint 2-subsets N_I(li) partitioning I!
      let eL := (L.equivFinOfCardEq hL3).symm
      let l1 := (eL 0).val; let l2 := (eL 1).val; let l3 := (eL 2).val
      have hl1L : l1 ∈ L := (eL 0).2; have hl2L : l2 ∈ L := (eL 1).2; have hl3L : l3 ∈ L := (eL 2).2
      have hl12 : l1 ≠ l2 := fun h => absurd (eL.injective (Subtype.ext h)) (by decide)
      have hl13 : l1 ≠ l3 := fun h => absurd (eL.injective (Subtype.ext h)) (by decide)
      have hl23 : l2 ≠ l3 := fun h => absurd (eL.injective (Subtype.ext h)) (by decide)
      have hp12 := hLpair l1 hl1L l2 hl2L hl12
      have hp13 := hLpair l1 hl1L l3 hl3L hl13
      have hp23 := hLpair l2 hl2L l3 hl3L hl23
      obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (by omega : 0 < (I.filter (C.Adj l1)).card)
      obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < (I.filter (C.Adj l2)).card)
      obtain ⟨c1, hc1, c2, hc2, hc12⟩ := Finset.one_lt_card.mp (by omega : 1 < (I.filter (C.Adj l3)).card)
      have ha1I : a1 ∈ I := (Finset.mem_filter.mp ha1).1
      have hb1I : b1 ∈ I := (Finset.mem_filter.mp hb1).1
      have hb2I : b2 ∈ I := (Finset.mem_filter.mp hb2).1
      have hc1I : c1 ∈ I := (Finset.mem_filter.mp hc1).1
      have hc2I : c2 ∈ I := (Finset.mem_filter.mp hc2).1
      have hdisj (u v : Fin 15) {S T : Finset (Fin 15)} (hd : Disjoint S T) (hu : u ∈ S) (hv : v ∈ T) : u ≠ v :=
        fun h => Finset.disjoint_left.mp hd hu (h ▸ hv)
      have hnoL (li : Fin 15) (z : Fin 15) {T : Finset (Fin 15)} (hd : Disjoint (I.filter (C.Adj li)) T)
          (hzI : z ∈ I) (hzT : z ∈ T) : ¬ C.Adj li z := fun h =>
        Finset.disjoint_left.mp hd (Finset.mem_filter.mpr ⟨hzI, h⟩) hzT
      have hlNotI (x : Fin 15) (hxL : x ∈ L) (z : Fin 15) (hzI : z ∈ I) : x ≠ z :=
        fun h => hRnotI x (Finset.mem_filter.mp hxL).1 (h ▸ hzI)
      -- vec8 c1 a1 l1 b1 b2 l2 c2 l3
      let f := vec8 c1 a1 l1 b1 b2 l2 c2 l3
      refine fits_M1_of_fun f (vec8_injective ?_) fun i j hlt hbit => ?_
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨(hdisj _ _ hp13.2.2 ha1 hc1).symm, (hlNotI _ hl1L _ hc1I).symm,
            (hdisj _ _ hp23.2.2 hb1 hc1).symm, (hdisj _ _ hp23.2.2 hb2 hc1).symm,
            (hlNotI _ hl2L _ hc1I).symm, hc12, (hlNotI _ hl3L _ hc1I).symm⟩,
          ⟨(hlNotI _ hl1L _ ha1I).symm, hdisj _ _ hp12.2.2 ha1 hb1, hdisj _ _ hp12.2.2 ha1 hb2,
            (hlNotI _ hl2L _ ha1I).symm, hdisj _ _ hp13.2.2 ha1 hc2, (hlNotI _ hl3L _ ha1I).symm⟩,
          ⟨hlNotI _ hl1L _ hb1I, hlNotI _ hl1L _ hb2I, hl12, hlNotI _ hl1L _ hc2I, hl13⟩,
          ⟨hb12, (hlNotI _ hl2L _ hb1I).symm, hdisj _ _ hp23.2.2 hb1 hc2, (hlNotI _ hl3L _ hb1I).symm⟩,
          ⟨(hlNotI _ hl2L _ hb2I).symm, hdisj _ _ hp23.2.2 hb2 hc2, (hlNotI _ hl3L _ hb2I).symm⟩,
          ⟨hlNotI _ hl2L _ hc2I, hl23⟩, (hlNotI _ hl3L _ hc2I).symm⟩
      · fin_cases i <;> fin_cases j <;>
          (try exact absurd hlt (by decide)) <;>
          (try exact absurd hbit (by decide)) <;>
          dsimp only [f, vec8]
        · exact hInd hc1I ha1I (hdisj _ _ hp13.2.2 ha1 hc1).symm
        · exact fun h => hnoL l1 c1 hp13.2.2 hc1I hc1 h.symm
        · exact hInd hc1I hb1I (hdisj _ _ hp23.2.2 hb1 hc1).symm
        · exact hInd hc1I hb2I (hdisj _ _ hp23.2.2 hb2 hc1).symm
        · exact fun h => hnoL l2 c1 hp23.2.2 hc1I hc1 h.symm
        · exact hInd hc1I hc2I hc12
        · exact hInd ha1I hb1I (hdisj _ _ hp12.2.2 ha1 hb1)
        · exact hInd ha1I hb2I (hdisj _ _ hp12.2.2 ha1 hb2)
        · exact fun h => hnoL l2 a1 hp12.2.2.symm ha1I ha1 h.symm
        · exact hInd ha1I hc2I (hdisj _ _ hp13.2.2 ha1 hc2)
        · exact fun h => hnoL l3 a1 hp13.2.2.symm ha1I ha1 h.symm
        · exact hnoL l1 b1 hp12.2.2 hb1I hb1
        · exact hnoL l1 b2 hp12.2.2 hb2I hb2
        · exact hLI l1 hl1L l2 hl2L hl12
        · exact hnoL l1 c2 hp13.2.2 hc2I hc2
        · exact hLI l1 hl1L l3 hl3L hl13
        · exact hInd hb1I hb2I hb12
        · exact fun h => hnoL l3 b1 hp23.2.2.symm hb1I hb1 h.symm
        · exact fun h => hnoL l3 b2 hp23.2.2.symm hb2I hb2 h.symm
        · exact hnoL l2 c2 hp23.2.2 hc2I hc2
    · exact fits_M1_of_indep6_L2 C hTri hI6 (by rw [hHcard]; omega) (by omega) Finset.sdiff_disjoint Finset.sdiff_subset h1 hLpair hHge3 hHdeg1

/-- Case `α(C) ≤ 5` for `M1`: if `C` has NO 6-independent set, `M1` still fits! -/
private lemma fits_M1_of_alpha5 (C : SimpleGraph (Fin 15)) (hTri : C.CliqueFree 3)
    (hNo6 : ¬ ∃ I : Finset (Fin 15), I.card = 6 ∧ C.IsIndepSet (I : Set (Fin 15))) :
    Fits M1 C := by
  have hDelta5 : ∀ v : Fin 15, (Finset.univ.filter (C.Adj v)).card ≤ 5 := fun v => by
    by_contra hgt
    obtain ⟨I, hIsub, hI6⟩ := Finset.exists_subset_card_eq (show 6 ≤ (Finset.univ.filter (C.Adj v)).card by omega)
    exact hNo6 ⟨I, hI6, indep_of_nbrs C hTri v I fun x hx => (Finset.mem_filter.mp (hIsub hx)).2⟩
  -- Pick v of minimum degree d; since 15*5 is odd, d ≤ 4!
  obtain ⟨v, _, hvmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 15))
    (fun x => (Finset.univ.filter (C.Adj x)).card) Finset.univ_nonempty
  let d := (Finset.univ.filter (C.Adj v)).card
  have hd4 : d ≤ 4 := by
    by_contra hgt
    have hall5 : ∀ x : Fin 15, (Finset.univ.filter (C.Adj x)).card = 5 := fun x => by
      have := hDelta5 x; have := hvmin x (Finset.mem_univ x); omega
    have hsum : ∑ x : Fin 15, (Finset.univ.filter (C.Adj x)).card = 75 := by
      rw [Finset.sum_congr rfl fun x _ => hall5 x, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
    have heven := sum_deg_even C Finset.univ
    rw [hsum] at heven; exact absurd heven (by decide)
  let N := Finset.univ.filter (C.Adj v)
  let M := (Finset.univ.erase v) \ N
  have hNsub : N ⊆ Finset.univ.erase v := fun x hx =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.ne.symm, Finset.mem_univ _⟩
  have hMcard : M.card = 14 - d := by
    rw [card_sdiff_sub hNsub, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hNind : C.IsIndepSet (N : Set (Fin 15)) :=
    indep_of_nbrs C hTri v N fun x hx => (Finset.mem_filter.mp hx).2
  have hv_noM : ∀ x ∈ M, ¬ C.Adj v x := fun x hx hadj =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
  have hvnotM : v ∉ M := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  -- Every x ∈ M has deg_M(x) ≤ 4 (since N_M(x) ∪ {v} is independent!)
  have hdegM4 : ∀ x ∈ M, (M.filter (C.Adj x)).card ≤ 4 := fun x _ => by
    by_contra hgt
    obtain ⟨J, hJsub, hJ5⟩ := Finset.exists_subset_card_eq (show 5 ≤ (M.filter (C.Adj x)).card by omega)
    have hvnotJ : v ∉ J := fun h => hvnotM (Finset.mem_filter.mp (hJsub h)).1
    refine hNo6 ⟨insert v J, by rw [Finset.card_insert_of_notMem hvnotJ, hJ5], ?_⟩
    intro a ha b hb hab hadj
    rcases Finset.mem_insert.mp ha with rfl | haJ <;> rcases Finset.mem_insert.mp hb with rfl | hbJ
    · exact hab rfl
    · exact hv_noM b (Finset.mem_filter.mp (hJsub hbJ)).1 hadj
    · exact hv_noM a (Finset.mem_filter.mp (hJsub haJ)).1 hadj.symm
    · exact no_tri C hTri (Finset.mem_filter.mp (hJsub haJ)).2 hadj (Finset.mem_filter.mp (hJsub hbJ)).2.symm
  -- Helper: any non-adjacent pair a ≠ b with ≥ 7 common non-neighbors wins immediately (α ≤ 3)!
  have hwin_nonadj7 : ∀ a b : Fin 15, a ≠ b → ¬ C.Adj a b →
      ∀ W : Finset (Fin 15), 7 ≤ W.card → a ∉ W → b ∉ W →
      (∀ x ∈ W, ¬ C.Adj a x) → (∀ x ∈ W, ¬ C.Adj b x) → Fits M1 C := by
    intro a b hab hnoab W hW7 haW hbW hnoa hnob
    obtain ⟨W7, hW7sub, hW7c⟩ := Finset.exists_subset_card_eq hW7
    refine fits_M1_of_iso_pair_7 C hTri hab hW7c
      (fun h => haW (hW7sub h)) (fun h => hbW (hW7sub h))
      (fun x hx => hnoa x (hW7sub hx)) (fun x hx => hnob x (hW7sub hx)) (Or.inl ?_)
    rintro ⟨J, hJW7, hJ4, hJind⟩
    have haJ : a ∉ J := fun h => haW (hW7sub (hJW7 h))
    have hbJ : b ∉ J := fun h => hbW (hW7sub (hJW7 h))
    refine hNo6 ⟨insert a (insert b J), by rw [Finset.card_insert_of_notMem (by simp [hab, haJ]), Finset.card_insert_of_notMem hbJ, hJ4], ?_⟩
    intro x hx y hy hxy hadj
    simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | rfl | hxJ <;> rcases hy with rfl | rfl | hyJ
    · exact hxy rfl
    · exact hnoab hadj
    · exact hnoa y (hW7sub (hJW7 hyJ)) hadj
    · exact hnoab hadj.symm
    · exact hxy rfl
    · exact hnob y (hW7sub (hJW7 hyJ)) hadj
    · exact hnoa x (hW7sub (hJW7 hxJ)) hadj.symm
    · exact hnob x (hW7sub (hJW7 hxJ)) hadj.symm
    · exact hJind hxJ hyJ hxy hadj
  -- Helper: any x ∈ M with deg_M(x) ≤ 6 - d wins via hwin_nonadj7 v x!
  have hwin_Mlow : ∀ x ∈ M, (M.filter (C.Adj x)).card ≤ 6 - d → Fits M1 C := by
    intro x hxM hlow
    let W := (M.erase x) \ M.filter (C.Adj x)
    have hsub : M.filter (C.Adj x) ⊆ M.erase x := fun y hy =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.ne.symm, (Finset.mem_filter.mp hy).1⟩
    have hW7 : 7 ≤ W.card := by
      rw [card_sdiff_sub hsub, Finset.card_erase_of_mem hxM, hMcard]; omega
    exact hwin_nonadj7 v x (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxM).1).1.symm (hv_noM x hxM) W hW7
      (fun h => hvnotM (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h).1))
      (fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl)
      (fun y hy => hv_noM y (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hy).1))
      (fun y hy hadj => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hy).1, hadj⟩))
  -- Helper: any u ∈ N and 7-set W7 ⊆ M \ N_M(u) with deg-sum ≤ 16 wins via fits_M1_of_iso_pair_7 (α(W7) ≤ 4)!
  have hwin_u7 : ∀ u ∈ N, ∀ W7 : Finset (Fin 15), W7 ⊆ M \ M.filter (C.Adj u) → W7.card = 7 →
      ∑ x ∈ W7, (W7.filter (C.Adj x)).card ≤ 16 → Fits M1 C := by
    intro u huN W7 hW7sub hW7c he16
    have huv : v ≠ u := (Finset.mem_filter.mp huN).2.ne
    have huM : u ∉ M := fun h => (Finset.mem_sdiff.mp h).2 huN
    refine fits_M1_of_iso_pair_7 C hTri huv hW7c
      (fun h => hvnotM (Finset.mem_sdiff.mp (hW7sub h)).1)
      (fun h => huM (Finset.mem_sdiff.mp (hW7sub h)).1)
      (fun x hx => hv_noM x (Finset.mem_sdiff.mp (hW7sub hx)).1)
      (fun x hx hadj => (Finset.mem_sdiff.mp (hW7sub hx)).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hW7sub hx)).1, hadj⟩))
      (Or.inr ⟨?_, he16⟩)
    rintro ⟨J, hJW7, hJ5, hJind⟩
    have hvJ : v ∉ J := fun h => hvnotM (Finset.mem_sdiff.mp (hW7sub (hJW7 h))).1
    refine hNo6 ⟨insert v J, by rw [Finset.card_insert_of_notMem hvJ, hJ5], ?_⟩
    intro x hx y hy hxy hadj
    rcases Finset.mem_insert.mp hx with rfl | hxJ <;> rcases Finset.mem_insert.mp hy with rfl | hyJ
    · exact hxy rfl
    · exact hv_noM y (Finset.mem_sdiff.mp (hW7sub (hJW7 hyJ))).1 hadj
    · exact hv_noM x (Finset.mem_sdiff.mp (hW7sub (hJW7 hxJ))).1 hadj.symm
    · exact hJind hxJ hyJ hxy hadj
  -- Helper: degree-sum reduction when deleting an independent set S ⊆ M from M!
  have hdegsum_sdiff : ∀ (T S : Finset (Fin 15)), S ⊆ T → C.IsIndepSet (S : Set (Fin 15)) →
      ∑ x ∈ T \ S, ((T \ S).filter (C.Adj x)).card + 2 * ∑ y ∈ S, (T.filter (C.Adj y)).card =
        ∑ x ∈ T, (T.filter (C.Adj x)).card := by
    intro T S hST hSind
    have hsplit : ∀ x ∈ T \ S, (T.filter (C.Adj x)).card =
        ((T \ S).filter (C.Adj x)).card + (S.filter (C.Adj x)).card := by
      intro x _
      have heq : T.filter (C.Adj x) = (T \ S).filter (C.Adj x) ∪ S.filter (C.Adj x) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hzT, hxz⟩
          by_cases hzS : z ∈ S
          · exact Or.inr ⟨hzS, hxz⟩
          · exact Or.inl ⟨⟨hzT, hzS⟩, hxz⟩
        · rintro (⟨⟨hzT, _⟩, hxz⟩ | ⟨hzS, hxz⟩)
          · exact ⟨hzT, hxz⟩
          · exact ⟨hST hzS, hxz⟩
      rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_sdiff.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hcross : ∑ x ∈ T \ S, (S.filter (C.Adj x)).card = ∑ y ∈ S, (T.filter (C.Adj y)).card := by
      rw [sum_filter_adj_comm C (T \ S) S]
      refine Finset.sum_congr rfl fun y hy => congrArg Finset.card ?_
      ext z; simp only [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hzS => hSind hy hzS h.2.ne h.2⟩, h.2⟩⟩
    have hunion : T = (T \ S) ∪ S := (Finset.sdiff_union_of_subset hST).symm
    have h1 : ∑ x ∈ T, (T.filter (C.Adj x)).card = ∑ x ∈ (T \ S) ∪ S, (T.filter (C.Adj x)).card :=
      Finset.sum_congr hunion fun _ _ => rfl
    have htsplit : ∑ x ∈ T \ S, (T.filter (C.Adj x)).card =
        ∑ x ∈ T \ S, (((T \ S).filter (C.Adj x)).card + (S.filter (C.Adj x)).card) :=
      Finset.sum_congr rfl hsplit
    rw [h1, Finset.sum_union Finset.disjoint_sdiff.symm, htsplit, Finset.sum_add_distrib, hcross]
    omega
  -- Helper: delete 1 vertex of max degree from T (size n ≥ 1) reduces degree-sum by 2 * max_deg!
  have hdel1 : ∀ T : Finset (Fin 15), T.Nonempty →
      ∃ z ∈ T, ∑ x ∈ T.erase z, ((T.erase z).filter (C.Adj x)).card +
        2 * (T.filter (C.Adj z)).card = ∑ x ∈ T, (T.filter (C.Adj x)).card ∧
        T.card * (T.filter (C.Adj z)).card ≥ ∑ x ∈ T, (T.filter (C.Adj x)).card := by
    intro T hTne
    obtain ⟨z, hzT, hzmax⟩ := Finset.exists_max_image T (fun x => (T.filter (C.Adj x)).card) hTne
    have hts : T \ {z} = T.erase z := by ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton]; tauto
    have hds := hdegsum_sdiff T {z} (Finset.singleton_subset_iff.mpr hzT) (by simp)
    rw [hts, Finset.sum_singleton] at hds
    refine ⟨z, hzT, hds, ?_⟩
    calc ∑ x ∈ T, (T.filter (C.Adj x)).card
        ≤ ∑ _ ∈ T, (T.filter (C.Adj z)).card := Finset.sum_le_sum hzmax
      _ = T.card * (T.filter (C.Adj z)).card := by rw [Finset.sum_const, smul_eq_mul]
  -- Helper: for any u ∈ N, deg_M(u) = deg(u) - 1 (since N is independent and u ~ v)!
  have hdegM_u : ∀ u ∈ N, (M.filter (C.Adj u)).card + 1 = (Finset.univ.filter (C.Adj u)).card := by
    intro u huN
    have hu_part : Finset.univ.filter (C.Adj u) = insert v (M.filter (C.Adj u)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hux
        by_cases hxv : x = v
        · exact Or.inl hxv
        · right
          refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩, fun hxN => ?_⟩, hux⟩
          exact hNind huN hxN hux.ne hux
      · rintro (rfl | ⟨_, hux⟩)
        · exact (Finset.mem_filter.mp huN).2.symm
        · exact hux
    rw [hu_part, Finset.card_insert_of_notMem (fun h => hvnotM (Finset.mem_filter.mp h).1)]
  -- Also for any x ∈ M: deg_M(x) + deg_N(x) = deg(x) ≤ 5!
  have hdegM_plus_N : ∀ x ∈ M, (M.filter (C.Adj x)).card + (N.filter (C.Adj x)).card = (Finset.univ.filter (C.Adj x)).card := by
    intro x hxM
    have heq : Finset.univ.filter (C.Adj x) = M.filter (C.Adj x) ∪ N.filter (C.Adj x) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hxy
        by_cases hyN : y ∈ N
        · exact Or.inr ⟨hyN, hxy⟩
        · have hyv : y ≠ v := fun h => hv_noM x hxM (h ▸ hxy.symm)
          exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hyv, Finset.mem_univ _⟩, hyN⟩, hxy⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_sdiff.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  -- Split by d ≤ 2, d = 3, d = 4!
  by_cases hd2 : d ≤ 2
  · obtain ⟨x, hxM⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
    exact hwin_Mlow x hxM (by have := hdegM4 x hxM; omega)
  · by_cases hd3 : d = 3
    · -- d = 3, |M| = 11, ∀ x ∈ M, deg_M(x) ≤ 4!
      by_cases hlow3 : ∃ x ∈ M, (M.filter (C.Adj x)).card ≤ 3
      · obtain ⟨x, hxM, h3⟩ := hlow3; exact hwin_Mlow x hxM (by omega)
      · push Not at hlow3
        have hall4 : ∀ x ∈ M, (M.filter (C.Adj x)).card = 4 := fun x hx => by
          have := hdegM4 x hx; have := hlow3 x hx; omega
        have hsumM : ∑ x ∈ M, (M.filter (C.Adj x)).card = 44 := by
          rw [Finset.sum_congr rfl hall4, Finset.sum_const, hMcard, hd3]; rfl
        have hN3 : N.card = 3 := hd3
        obtain ⟨u, huN⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
        let r := (M.filter (C.Adj u)).card
        have hr_bounds : 2 ≤ r ∧ r ≤ 4 := by
          have h1 := hdegM_u u huN; have h2 := hvmin u (Finset.mem_univ u); have h3 := hDelta5 u; omega
        let Wu := M \ M.filter (C.Adj u)
        have hWucard : Wu.card = 11 - r := by
          rw [card_sdiff_sub (Finset.filter_subset _ _), hMcard, hd3]
        have hWusum : ∑ x ∈ Wu, (Wu.filter (C.Adj x)).card = 44 - 8 * r := by
          have hds := hdegsum_sdiff M (M.filter (C.Adj u)) (Finset.filter_subset _ _)
            (indep_of_nbrs C hTri u _ fun x hx => (Finset.mem_filter.mp hx).2)
          have hsum_Nu : ∑ y ∈ M.filter (C.Adj u), (M.filter (C.Adj y)).card = 4 * r := by
            rw [Finset.sum_congr rfl fun y hy => hall4 y (Finset.mem_filter.mp hy).1, Finset.sum_const, smul_eq_mul]; omega
          change ∑ x ∈ Wu, (Wu.filter (C.Adj x)).card + 2 * (∑ y ∈ M.filter (C.Adj u), (M.filter (C.Adj y)).card) = _ at hds
          rw [hsum_Nu, hsumM] at hds
          omega
        by_cases hr4 : r = 4
        · exact hwin_u7 u huN Wu (Finset.Subset.refl _) (by omega) (by omega)
        · by_cases hr3 : r = 3
          · -- |Wu| = 8, sum = 20 => delete 1 max-deg vertex (deg ≥ 3) => |W7| = 7, sum ≤ 14!
            have hWu8 : Wu.card = 8 := by omega
            obtain ⟨z, hz, hds1, hmax1⟩ := hdel1 Wu (Finset.card_pos.mp (by omega))
            rw [hWu8] at hmax1
            have hdeg3 : 3 ≤ (Wu.filter (C.Adj z)).card := by omega
            exact hwin_u7 u huN (Wu.erase z) (Finset.erase_subset _ _)
              (by rw [Finset.card_erase_of_mem hz]; omega) (by omega)
          · -- r = 2: |Wu| = 9, sum = 28 => delete 1 (deg ≥ 4 => 8, ≤ 20) => delete 1 (if > 16, deg ≥ 3 => 7, ≤ 16)!
            have hr2 : r = 2 := by omega
            have hWu9 : Wu.card = 9 := by omega
            obtain ⟨z1, hz1, hds1, hmax1⟩ := hdel1 Wu (Finset.card_pos.mp (by omega))
            rw [hWu9] at hmax1
            have hdeg4 : 4 ≤ (Wu.filter (C.Adj z1)).card := by omega
            let W8 := Wu.erase z1
            have hW8c : W8.card = 8 := by rw [Finset.card_erase_of_mem hz1]; omega
            have hW8s : ∑ x ∈ W8, (W8.filter (C.Adj x)).card ≤ 20 := by
              change ∑ x ∈ Wu.erase z1, ((Wu.erase z1).filter (C.Adj x)).card ≤ 20; omega
            obtain ⟨z2, hz2, hds2, hmax2⟩ := hdel1 W8 (Finset.card_pos.mp (by omega))
            rw [hW8c] at hmax2
            have hW7s : ∑ x ∈ W8.erase z2, ((W8.erase z2).filter (C.Adj x)).card ≤ 16 := by
              by_cases hs16 : ∑ x ∈ W8, (W8.filter (C.Adj x)).card ≤ 16
              · omega
              · have hdeg3 : 3 ≤ (W8.filter (C.Adj z2)).card := by omega
                omega
            exact hwin_u7 u huN (W8.erase z2) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
              (by rw [Finset.card_erase_of_mem hz2, hW8c]) hW7s
    · -- d = 4, |M| = 10, |N| = 4!
      have hd_eq4 : d = 4 := by omega
      have hM10 : M.card = 10 := by omega
      have hN4 : N.card = 4 := hd_eq4
      by_cases hlow2 : ∃ x ∈ M, (M.filter (C.Adj x)).card ≤ 2
      · obtain ⟨x, hxM, h2⟩ := hlow2; exact hwin_Mlow x hxM (by omega)
      · push Not at hlow2
        -- ∀ x ∈ M, deg_M(x) ∈ {3, 4}, k(x) ≤ 5 - deg_M(x) ≤ 2!
        have hdeg34 : ∀ x ∈ M, (M.filter (C.Adj x)).card = 3 ∨ (M.filter (C.Adj x)).card = 4 := fun x hx => by
          have := hdegM4 x hx; have := hlow2 x hx; omega
        have hk_bound : ∀ x ∈ M, (N.filter (C.Adj x)).card + (M.filter (C.Adj x)).card ≤ 5 := fun x hx => by
          have := hdegM_plus_N x hx; have := hDelta5 x; omega
        have hru_bounds : ∀ u ∈ N, (M.filter (C.Adj u)).card = 3 ∨ (M.filter (C.Adj u)).card = 4 := fun u hu => by
          have h1 := hdegM_u u hu; have h2 := hvmin u (Finset.mem_univ u); have h3 := hDelta5 u; omega
        -- Double count edges between M and N: ∑_{x ∈ M} k(x) = ∑_{u ∈ N} r(u)
        have hMN_count : ∑ x ∈ M, (N.filter (C.Adj x)).card = ∑ u ∈ N, (M.filter (C.Adj u)).card :=
          sum_filter_adj_comm C M N
        -- Degree sum of Wu = M \ N_M(u) for every u ∈ N!
        have hWu_degsum : ∀ u ∈ N,
            ∑ x ∈ M \ M.filter (C.Adj u), ((M \ M.filter (C.Adj u)).filter (C.Adj x)).card +
              2 * ∑ y ∈ M.filter (C.Adj u), (M.filter (C.Adj y)).card =
              ∑ x ∈ M, (M.filter (C.Adj x)).card := fun u hu =>
          hdegsum_sdiff M (M.filter (C.Adj u)) (Finset.filter_subset _ _)
            (indep_of_nbrs C hTri u _ fun x hx => (Finset.mem_filter.mp hx).2)
        -- Also ∑_{u ∈ N} ∑_{y ∈ N_M(u)} deg_M(y) = ∑_{x ∈ M} k(x) * deg_M(x)!
        have hweighted_MN : ∑ u ∈ N, ∑ y ∈ M.filter (C.Adj u), (M.filter (C.Adj y)).card =
            ∑ x ∈ M, (N.filter (C.Adj x)).card * (M.filter (C.Adj x)).card := by
          have h1 : ∀ u ∈ N, ∑ y ∈ M.filter (C.Adj u), (M.filter (C.Adj y)).card =
              ∑ x ∈ M, if C.Adj x u then (M.filter (C.Adj x)).card else 0 := fun u _ => by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun x _ => if_congr (C.adj_comm u x) rfl rfl
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        -- Let P3 = {x ∈ M : deg_M(x) = 3}, Q4 = {x ∈ M : deg_M(x) = 4}
        let P3 := M.filter (fun x => (M.filter (C.Adj x)).card = 3)
        let Q4 := M.filter (fun x => (M.filter (C.Adj x)).card = 4)
        have hP3Q4_sum : P3.card + Q4.card = 10 := by
          have hpart := card_filter_add_not (s := M) (p := fun x => (M.filter (C.Adj x)).card = 3)
          have heq : M.filter (fun x => ¬ (M.filter (C.Adj x)).card = 3) = Q4 := by
            ext x; simp only [Q4, Finset.mem_filter]
            exact ⟨fun ⟨hx, hne⟩ => ⟨hx, by rcases hdeg34 x hx with h | h; exact absurd h hne; exact h⟩,
                   fun ⟨hx, h4⟩ => ⟨hx, by omega⟩⟩
          rw [heq, hM10] at hpart; exact hpart
        have hsumM_eq : ∑ x ∈ M, (M.filter (C.Adj x)).card = 40 - P3.card := by
          have hpart : M = P3 ∪ Q4 := by
            ext x; simp only [P3, Q4, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun hx => by rcases hdeg34 x hx with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩,
                   fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
          have hdj : Disjoint P3 Q4 := Finset.disjoint_left.mpr fun x h1 h2 => by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          have h1 : ∑ x ∈ M, (M.filter (C.Adj x)).card = ∑ x ∈ P3 ∪ Q4, (M.filter (C.Adj x)).card :=
            Finset.sum_congr hpart fun _ _ => rfl
          have hP3s : ∑ x ∈ P3, (M.filter (C.Adj x)).card = ∑ _ ∈ P3, 3 :=
            Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
          have hQ4s : ∑ x ∈ Q4, (M.filter (C.Adj x)).card = ∑ _ ∈ Q4, 4 :=
            Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
          rw [h1, Finset.sum_union hdj, hP3s, hQ4s, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
          omega
        have hP3even : Even P3.card := by
          have he := sum_deg_even C M
          rw [hsumM_eq] at he
          rcases he with ⟨k, hk⟩
          exact ⟨20 - k, by omega⟩
        have hsumk_le : ∑ x ∈ M, (N.filter (C.Adj x)).card ≤ 10 + P3.card := by
          have hstep : ∀ x ∈ M, (N.filter (C.Adj x)).card ≤ 5 - (M.filter (C.Adj x)).card := fun x hx => by
            have := hk_bound x hx; omega
          have hle := Finset.sum_le_sum hstep
          have h5 : ∑ x ∈ M, (5 - (M.filter (C.Adj x)).card) + ∑ x ∈ M, (M.filter (C.Adj x)).card = 50 := by
            have hsum5 : ∑ x ∈ M, ((5 - (M.filter (C.Adj x)).card) + (M.filter (C.Adj x)).card) = ∑ _ ∈ M, 5 :=
              Finset.sum_congr rfl fun x hx => by have := hdegM4 x hx; omega
            rw [← Finset.sum_add_distrib, hsum5, Finset.sum_const, hM10]; rfl
          omega
        have hsumr_ge12 : 12 ≤ ∑ u ∈ N, (M.filter (C.Adj u)).card := by
          calc 12 = ∑ _ ∈ N, 3 := by rw [Finset.sum_const, hN4]; rfl
            _ ≤ ∑ u ∈ N, (M.filter (C.Adj u)).card := Finset.sum_le_sum fun u hu => by
              rcases hru_bounds u hu with h | h <;> omega
        have hP3ge2 : 2 ≤ P3.card := by omega
        -- Split: Subcase 3a (∃ u ∈ N, r(u) = 3) vs Subcase 3b (∀ u ∈ N, r(u) = 4)!
        by_cases hr3_ex : ∃ u ∈ N, (M.filter (C.Adj u)).card = 3
        · -- Subcase 3a: ∃ u ∈ N with r(u) = 3 (so |W_u| = 7)!
          by_cases hP3_ge6 : 6 ≤ P3.card
          · -- e(M) ≤ 17 (sum ≤ 34): any u with r(u) = 3 has sum(Wu) ≤ 34 - 18 = 16!
            obtain ⟨u, huN, hru3⟩ := hr3_ex
            have hge9 : 9 ≤ ∑ y ∈ M.filter (C.Adj u), (M.filter (C.Adj y)).card := by
              calc 9 = ∑ _ ∈ M.filter (C.Adj u), 3 := by rw [Finset.sum_const, hru3]; rfl
                _ ≤ ∑ y ∈ M.filter (C.Adj u), (M.filter (C.Adj y)).card := Finset.sum_le_sum fun y hy => by
                  have := hlow2 y (Finset.mem_filter.mp hy).1; omega
            have hds := hWu_degsum u huN
            exact hwin_u7 u huN (M \ M.filter (C.Adj u)) (Finset.Subset.refl _)
              (by rw [card_sdiff_sub (Finset.filter_subset _ _), hM10, hru3]) (by omega)
          · have hP3_24 : P3.card = 2 ∨ P3.card = 4 := by rcases hP3even with ⟨k, hk⟩; omega
            rcases hP3_24 with hP3_2 | hP3_4
            · -- P3.card = 2 (sumM = 38): ∑ r(u) = 12 => ∀ u ∈ N, r(u) = 3 AND ∀ x ∈ M, k(x) = 5 - deg_M(x)!
              have hsumr12 : ∑ u ∈ N, (M.filter (C.Adj u)).card = 12 := by omega
              have hallr3 : ∀ u ∈ N, (M.filter (C.Adj u)).card = 3 := fun u hu => by
                by_contra hne
                have h4 : (M.filter (C.Adj u)).card = 4 := by rcases hru_bounds u hu with h | h; exact absurd h hne; exact h
                have hgt12 : 13 ≤ ∑ w ∈ N, (M.filter (C.Adj w)).card := by
                  rw [← Finset.add_sum_erase _ _ hu]
                  have hrest : 9 ≤ ∑ w ∈ N.erase u, (M.filter (C.Adj w)).card := by
                    calc 9 = ∑ _ ∈ N.erase u, 3 := by rw [Finset.sum_const, Finset.card_erase_of_mem hu, hN4]; rfl
                      _ ≤ ∑ w ∈ N.erase u, (M.filter (C.Adj w)).card := Finset.sum_le_sum fun w hw => by
                        rcases hru_bounds w (Finset.mem_of_mem_erase hw) with h | h <;> omega
                  omega
                omega
              have hk_eq : ∀ x ∈ M, (N.filter (C.Adj x)).card = 5 - (M.filter (C.Adj x)).card := fun x hx => by
                by_contra hne
                have hlt : (N.filter (C.Adj x)).card + 1 ≤ 5 - (M.filter (C.Adj x)).card := by
                  have := hk_bound x hx; omega
                have hle : ∑ z ∈ M, (N.filter (C.Adj z)).card + 1 ≤ ∑ z ∈ M, (5 - (M.filter (C.Adj z)).card) := by
                  rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase M (fun z => 5 - (M.filter (C.Adj z)).card) hx]
                  have hrest : ∑ z ∈ M.erase x, (N.filter (C.Adj z)).card ≤
                      ∑ z ∈ M.erase x, (5 - (M.filter (C.Adj z)).card) :=
                    Finset.sum_le_sum fun z hz => by
                      have := hk_bound z (Finset.mem_of_mem_erase hz); omega
                  omega
                have h5 : ∑ z ∈ M, (5 - (M.filter (C.Adj z)).card) + ∑ z ∈ M, (M.filter (C.Adj z)).card = 50 := by
                  have hsum5 : ∑ z ∈ M, ((5 - (M.filter (C.Adj z)).card) + (M.filter (C.Adj z)).card) = ∑ _ ∈ M, 5 :=
                    Finset.sum_congr rfl fun z hz => by have := hdegM4 z hz; omega
                  rw [← Finset.sum_add_distrib, hsum5, Finset.sum_const, hM10]; rfl
                omega
              -- ∑_{u ∈ N} degsum(Wu) = 4*38 - 2*(6*2 + 4*8) = 152 - 88 = 64 => some u has degsum(Wu) ≤ 16!
              have hkd_sum : ∑ x ∈ M, (N.filter (C.Adj x)).card * (M.filter (C.Adj x)).card = 44 := by
                have hpart : M = P3 ∪ Q4 := by
                  ext x; simp only [P3, Q4, Finset.mem_union, Finset.mem_filter]
                  exact ⟨fun hx => by rcases hdeg34 x hx with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩,
                         fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
                have hdj : Disjoint P3 Q4 := Finset.disjoint_left.mpr fun x h1 h2 => by
                  have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
                have h1 : ∑ x ∈ M, (N.filter (C.Adj x)).card * (M.filter (C.Adj x)).card =
                    ∑ x ∈ P3 ∪ Q4, (N.filter (C.Adj x)).card * (M.filter (C.Adj x)).card :=
                  Finset.sum_congr hpart fun _ _ => rfl
                have hP3kd : ∑ x ∈ P3, (N.filter (C.Adj x)).card * (M.filter (C.Adj x)).card = ∑ _ ∈ P3, 6 :=
                  Finset.sum_congr rfl fun x hx => by
                    have h3 := (Finset.mem_filter.mp hx).2
                    rw [hk_eq x (Finset.mem_filter.mp hx).1, h3]
                have hQ4kd : ∑ x ∈ Q4, (N.filter (C.Adj x)).card * (M.filter (C.Adj x)).card = ∑ _ ∈ Q4, 4 :=
                  Finset.sum_congr rfl fun x hx => by
                    have h4 := (Finset.mem_filter.mp hx).2
                    rw [hk_eq x (Finset.mem_filter.mp hx).1, h4]
                rw [h1, Finset.sum_union hdj, hP3kd, hQ4kd, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
                omega
              have htot64 : ∑ u ∈ N, ∑ x ∈ M \ M.filter (C.Adj u), ((M \ M.filter (C.Adj u)).filter (C.Adj x)).card = 64 := by
                have hsum_ds : ∑ u ∈ N, (∑ x ∈ M \ M.filter (C.Adj u), ((M \ M.filter (C.Adj u)).filter (C.Adj x)).card +
                    2 * ∑ y ∈ M.filter (C.Adj u), (M.filter (C.Adj y)).card) = ∑ _ ∈ N, 38 :=
                  Finset.sum_congr rfl fun u hu => by rw [hWu_degsum u hu, hsumM_eq, hP3_2]
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, hweighted_MN, hkd_sum, Finset.sum_const, hN4, smul_eq_mul] at hsum_ds
                omega
              have hex16 : ∃ u ∈ N, ∑ x ∈ M \ M.filter (C.Adj u), ((M \ M.filter (C.Adj u)).filter (C.Adj x)).card ≤ 16 := by
                by_contra hall; push Not at hall
                have hge68 : 68 ≤ ∑ u ∈ N, ∑ x ∈ M \ M.filter (C.Adj u), ((M \ M.filter (C.Adj u)).filter (C.Adj x)).card := by
                  calc 68 = ∑ _ ∈ N, 17 := by rw [Finset.sum_const, hN4]; rfl
                    _ ≤ _ := Finset.sum_le_sum hall
                omega
              obtain ⟨u, huN, hu16⟩ := hex16
              exact hwin_u7 u huN (M \ M.filter (C.Adj u)) (Finset.Subset.refl _)
                (by rw [card_sdiff_sub (Finset.filter_subset _ _), hM10, hallr3 u huN]) hu16
            · -- P3.card = 4 (sumM = 36): ∑ r(u) ≤ 14 => at least TWO u1 ≠ u2 ∈ N have r(u) = 3!
              let N3 := N.filter (fun u => (M.filter (C.Adj u)).card = 3)
              have hN3_ge2 : 2 ≤ N3.card := by
                by_contra hlt
                have hpart := card_filter_add_not (s := N) (p := fun u => (M.filter (C.Adj u)).card = 3)
                have hge15 : 15 ≤ ∑ u ∈ N, (M.filter (C.Adj u)).card := by
                  have hsplit : N = N3 ∪ N.filter (fun u => ¬ (M.filter (C.Adj u)).card = 3) := by
                    ext u; simp only [N3, Finset.mem_union, Finset.mem_filter]; tauto
                  have hdj : Disjoint N3 (N.filter (fun u => ¬ (M.filter (C.Adj u)).card = 3)) :=
                    Finset.disjoint_left.mpr fun u h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
                  have h1 : ∑ u ∈ N, (M.filter (C.Adj u)).card =
                      ∑ u ∈ N3 ∪ N.filter (fun u => ¬ (M.filter (C.Adj u)).card = 3), (M.filter (C.Adj u)).card :=
                    Finset.sum_congr hsplit fun _ _ => rfl
                  have hN3s : ∑ u ∈ N3, (M.filter (C.Adj u)).card = ∑ _ ∈ N3, 3 :=
                    Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
                  have hN4s : ∑ u ∈ N.filter (fun u => ¬ (M.filter (C.Adj u)).card = 3), (M.filter (C.Adj u)).card =
                      ∑ _ ∈ N.filter (fun u => ¬ (M.filter (C.Adj u)).card = 3), 4 :=
                    Finset.sum_congr rfl fun u hu => by
                      rcases hru_bounds u (Finset.mem_filter.mp hu).1 with h | h
                      · exact absurd h (Finset.mem_filter.mp hu).2
                      · exact h
                  rw [h1, Finset.sum_union hdj, hN3s, hN4s, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
                  have hN3_def : N3.card = (N.filter (fun u => (M.filter (C.Adj u)).card = 3)).card := rfl
                  omega
                omega
              by_cases hhitQ : ∃ u ∈ N3, ∃ y ∈ M.filter (C.Adj u), (M.filter (C.Adj y)).card = 4
              · obtain ⟨u, huN3, y0, hy0, hy04⟩ := hhitQ
                have huN := (Finset.mem_filter.mp huN3).1
                have hru3 := (Finset.mem_filter.mp huN3).2
                have hge10 : 10 ≤ ∑ y ∈ M.filter (C.Adj u), (M.filter (C.Adj y)).card := by
                  rw [← Finset.add_sum_erase _ _ hy0, hy04]
                  have hrest : 6 ≤ ∑ y ∈ (M.filter (C.Adj u)).erase y0, (M.filter (C.Adj y)).card := by
                    calc 6 = ∑ _ ∈ (M.filter (C.Adj u)).erase y0, 3 := by
                          rw [Finset.sum_const, Finset.card_erase_of_mem hy0, hru3]; rfl
                      _ ≤ _ := Finset.sum_le_sum fun y hy => by
                        have := hlow2 y (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).1; omega
                  omega
                have hds := hWu_degsum u huN
                exact hwin_u7 u huN (M \ M.filter (C.Adj u)) (Finset.Subset.refl _)
                  (by rw [card_sdiff_sub (Finset.filter_subset _ _), hM10, hru3]) (by omega)
              · -- Every u ∈ N3 has N_M(u) ⊆ P3 (size 4)! Pick u1 ≠ u2 ∈ N3: Q4 ∪ (N \ {u1, u2}) has size 6 + 2 = 8 ≥ 7!
                push Not at hhitQ
                obtain ⟨u1, hu1N3, u2, hu2N3, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < N3.card)
                have hu1N := (Finset.mem_filter.mp hu1N3).1
                have hu2N := (Finset.mem_filter.mp hu2N3).1
                let W := Q4 ∪ ((N.erase u1).erase u2)
                have hdisjQN : Disjoint Q4 ((N.erase u1).erase u2) :=
                  Finset.disjoint_left.mpr fun z hzQ hzN =>
                    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzQ).1).2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzN))
                have hW8 : 7 ≤ W.card := by
                  rw [Finset.card_union_of_disjoint hdisjQN,
                      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu12.symm, hu2N⟩),
                      Finset.card_erase_of_mem hu1N, hN4]
                  omega
                refine hwin_nonadj7 u1 u2 hu12 (hNind hu1N hu2N hu12) W hW8 ?_ ?_ ?_ ?_
                · intro h; rcases Finset.mem_union.mp h with hQ | hN
                  · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hQ).1).2 hu1N
                  · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hN)).1 rfl
                · intro h; rcases Finset.mem_union.mp h with hQ | hN
                  · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hQ).1).2 hu2N
                  · exact (Finset.mem_erase.mp hN).1 rfl
                · intro z hz hadj; rcases Finset.mem_union.mp hz with hQ | hN
                  · exact hhitQ u1 hu1N3 z (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hQ).1, hadj⟩) (Finset.mem_filter.mp hQ).2
                  · exact hNind hu1N (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hN)) hadj.ne hadj
                · intro z hz hadj; rcases Finset.mem_union.mp hz with hQ | hN
                  · exact hhitQ u2 hu2N3 z (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hQ).1, hadj⟩) (Finset.mem_filter.mp hQ).2
                  · exact hNind hu2N (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hN)) hadj.ne hadj
        · -- Subcase 3b: ∀ u ∈ N, r(u) = 4 (so |W_u| = 6 for ALL 4 u ∈ N, and ∑ k(x) = 16)!
          push Not at hr3_ex
          have hallr4 : ∀ u ∈ N, (M.filter (C.Adj u)).card = 4 := fun u hu => by
            rcases hru_bounds u hu with h | h
            · exact absurd h (hr3_ex u hu)
            · exact h
          have hsumk16 : ∑ x ∈ M, (N.filter (C.Adj x)).card = 16 := by
            rw [hMN_count, Finset.sum_congr rfl hallr4, Finset.sum_const, hN4]; rfl
          have hk_le2 : ∀ x ∈ M, (N.filter (C.Adj x)).card ≤ 2 := fun x hx => by
            have := hk_bound x hx; have := hlow2 x hx; omega
          -- ∑_{u ∈ N} degsum(Wu) = ∑_{x ∈ M} 2 * (2 - k(x)) * deg_M(x) ≤ ∑_{x ∈ M} 8 * (2 - k(x)) = 32!
          have hsum_Wu_id : ∑ u ∈ N, ∑ x ∈ M \ M.filter (C.Adj u), ((M \ M.filter (C.Adj u)).filter (C.Adj x)).card =
              ∑ x ∈ M, 2 * (2 - (N.filter (C.Adj x)).card) * (M.filter (C.Adj x)).card := by
            have hsum_ds : ∑ u ∈ N, (∑ x ∈ M \ M.filter (C.Adj u), ((M \ M.filter (C.Adj u)).filter (C.Adj x)).card +
                2 * ∑ y ∈ M.filter (C.Adj u), (M.filter (C.Adj y)).card) =
                4 * ∑ x ∈ M, (M.filter (C.Adj x)).card := by
              rw [Finset.sum_congr rfl hWu_degsum, Finset.sum_const, hN4, smul_eq_mul]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hweighted_MN] at hsum_ds
            have hrhs : ∑ x ∈ M, 2 * (2 - (N.filter (C.Adj x)).card) * (M.filter (C.Adj x)).card +
                2 * ∑ x ∈ M, (N.filter (C.Adj x)).card * (M.filter (C.Adj x)).card =
                4 * ∑ x ∈ M, (M.filter (C.Adj x)).card := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x hx => ?_
              have hk2 := hk_le2 x hx
              zify [hk2]; ring
            omega
          have hsum_Wu_le32 : ∑ u ∈ N, ∑ x ∈ M \ M.filter (C.Adj u), ((M \ M.filter (C.Adj u)).filter (C.Adj x)).card ≤ 32 := by
            rw [hsum_Wu_id]
            calc ∑ x ∈ M, 2 * (2 - (N.filter (C.Adj x)).card) * (M.filter (C.Adj x)).card
                ≤ ∑ x ∈ M, 8 * (2 - (N.filter (C.Adj x)).card) := Finset.sum_le_sum fun x hx => by
                  have h4 := hdegM4 x hx
                  calc 2 * (2 - (N.filter (C.Adj x)).card) * (M.filter (C.Adj x)).card
                      = (2 - (N.filter (C.Adj x)).card) * (2 * (M.filter (C.Adj x)).card) := by ring
                    _ ≤ (2 - (N.filter (C.Adj x)).card) * 8 := Nat.mul_le_mul_left _ (by omega)
                    _ = 8 * (2 - (N.filter (C.Adj x)).card) := by ring
              _ = 8 * ∑ x ∈ M, (2 - (N.filter (C.Adj x)).card) := by rw [← Finset.mul_sum]
              _ = 32 := by
                have h20 : ∑ x ∈ M, (2 - (N.filter (C.Adj x)).card) + ∑ x ∈ M, (N.filter (C.Adj x)).card = 20 := by
                  have hsum2 : ∑ x ∈ M, ((2 - (N.filter (C.Adj x)).card) + (N.filter (C.Adj x)).card) = ∑ _ ∈ M, 2 :=
                    Finset.sum_congr rfl fun x hx => by have := hk_le2 x hx; omega
                  rw [← Finset.sum_add_distrib, hsum2, Finset.sum_const, hM10]; rfl
                omega
          -- If ANY u ∈ N has degsum(Wu) < 8, or has degsum(Wu) = 8 and embeds via fits_M1_of_iso_pair_le4, we win!
          by_cases hlt8 : ∃ u ∈ N, ∑ x ∈ M \ M.filter (C.Adj u), ((M \ M.filter (C.Adj u)).filter (C.Adj x)).card < 8
          · obtain ⟨u, huN, h8⟩ := hlt8
            have huM : u ∉ M := fun h => (Finset.mem_sdiff.mp h).2 huN
            rcases fits_M1_of_iso_pair_le4 C hTri hNo6 (Finset.mem_filter.mp huN).2.ne
              (W := M \ M.filter (C.Adj u)) (by rw [card_sdiff_sub (Finset.filter_subset _ _), hM10, hallr4 u huN])
              (fun h => hvnotM (Finset.mem_sdiff.mp h).1) (fun h => huM (Finset.mem_sdiff.mp h).1)
              (fun x hx => hv_noM x (Finset.mem_sdiff.mp hx).1)
              (fun x hx hadj => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hadj⟩))
              (by omega) with hfit | ⟨heq8, _⟩
            · exact hfit
            · omega
          · push Not at hlt8
            -- All 4 u ∈ N have degsum(Wu) = 8, so equality holds in hsum_Wu_le32 => ∀ x ∈ M, deg_M(x) = 3 → k(x) = 2!
            have hall8 : ∀ u ∈ N, ∑ x ∈ M \ M.filter (C.Adj u), ((M \ M.filter (C.Adj u)).filter (C.Adj x)).card = 8 := fun u hu => by
              by_contra hne
              have hge9 : 9 ≤ ∑ x ∈ M \ M.filter (C.Adj u), ((M \ M.filter (C.Adj u)).filter (C.Adj x)).card := by
                have := hlt8 u hu; omega
              have hgt32 : 33 ≤ ∑ w ∈ N, ∑ x ∈ M \ M.filter (C.Adj w), ((M \ M.filter (C.Adj w)).filter (C.Adj x)).card := by
                rw [← Finset.add_sum_erase _ _ hu]
                have hrest : 24 ≤ ∑ w ∈ N.erase u, ∑ x ∈ M \ M.filter (C.Adj w), ((M \ M.filter (C.Adj w)).filter (C.Adj x)).card := by
                  calc 24 = ∑ _ ∈ N.erase u, 8 := by rw [Finset.sum_const, Finset.card_erase_of_mem hu, hN4]; rfl
                    _ ≤ _ := Finset.sum_le_sum fun w hw => hlt8 w (Finset.mem_of_mem_erase hw)
                omega
              omega
            have hsum32 : ∑ x ∈ M, 2 * (2 - (N.filter (C.Adj x)).card) * (M.filter (C.Adj x)).card = 32 := by
              rw [← hsum_Wu_id, Finset.sum_congr rfl hall8, Finset.sum_const, hN4]; rfl
            have hP3_k2 : ∀ x ∈ M, (M.filter (C.Adj x)).card = 3 → (N.filter (C.Adj x)).card = 2 := by
              intro x hxM h3
              by_contra hne
              have hk1 : (N.filter (C.Adj x)).card ≤ 1 := by have := hk_le2 x hxM; omega
              have hstrict : 2 * (2 - (N.filter (C.Adj x)).card) * (M.filter (C.Adj x)).card + 2 ≤
                  8 * (2 - (N.filter (C.Adj x)).card) := by rw [h3]; omega
              have hlt32 : ∑ z ∈ M, 2 * (2 - (N.filter (C.Adj z)).card) * (M.filter (C.Adj z)).card + 2 ≤
                  ∑ z ∈ M, 8 * (2 - (N.filter (C.Adj z)).card) := by
                rw [← Finset.add_sum_erase _ _ hxM,
                    ← Finset.add_sum_erase M (fun z => 8 * (2 - (N.filter (C.Adj z)).card)) hxM]
                have hrest : ∑ z ∈ M.erase x, 2 * (2 - (N.filter (C.Adj z)).card) * (M.filter (C.Adj z)).card ≤
                    ∑ z ∈ M.erase x, 8 * (2 - (N.filter (C.Adj z)).card) :=
                  Finset.sum_le_sum fun z hz => by
                    have h4 := hdegM4 z (Finset.mem_of_mem_erase hz)
                    calc 2 * (2 - (N.filter (C.Adj z)).card) * (M.filter (C.Adj z)).card
                        = (2 - (N.filter (C.Adj z)).card) * (2 * (M.filter (C.Adj z)).card) := by ring
                      _ ≤ (2 - (N.filter (C.Adj z)).card) * 8 := Nat.mul_le_mul_left _ (by omega)
                      _ = 8 * (2 - (N.filter (C.Adj z)).card) := by ring
                omega
              have h8eq : ∑ z ∈ M, 8 * (2 - (N.filter (C.Adj z)).card) = 32 := by
                rw [← Finset.mul_sum]
                have h20 : ∑ z ∈ M, (2 - (N.filter (C.Adj z)).card) + ∑ z ∈ M, (N.filter (C.Adj z)).card = 20 := by
                  have hsum2 : ∑ z ∈ M, ((2 - (N.filter (C.Adj z)).card) + (N.filter (C.Adj z)).card) = ∑ _ ∈ M, 2 :=
                    Finset.sum_congr rfl fun z hz => by have := hk_le2 z hz; omega
                  rw [← Finset.sum_add_distrib, hsum2, Finset.sum_const, hM10]; rfl
                omega
              omega
            -- Pick ANY u ∈ N: fits_M1_of_iso_pair_le4 on Wu either fits OR gives K_2 edge (z1, z2) with deg_Wu = 1!
            obtain ⟨u, huN⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
            let Wu := M \ M.filter (C.Adj u)
            have huM : u ∉ M := fun h => (Finset.mem_sdiff.mp h).2 huN
            rcases fits_M1_of_iso_pair_le4 C hTri hNo6 (Finset.mem_filter.mp huN).2.ne
              (W := Wu) (by rw [card_sdiff_sub (Finset.filter_subset _ _), hM10, hallr4 u huN])
              (fun h => hvnotM (Finset.mem_sdiff.mp h).1) (fun h => huM (Finset.mem_sdiff.mp h).1)
              (fun x hx => hv_noM x (Finset.mem_sdiff.mp hx).1)
              (fun x hx hadj => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hadj⟩))
              (hall8 u huN).le with hfit | ⟨_, z1, hz1W, z2, hz2W, hz12, hz1deg, hz2deg⟩
            · exact hfit
            · exfalso
              -- Both z1, z2 have deg_M = 3 (their neighbors in N_M(u) are disjoint subsets of size 4),
              -- so k(z1) = k(z2) = 2, giving 4 disjoint neighbors in N.erase u (size 3) — CONTRADICTION!
              have hz1M : z1 ∈ M := (Finset.mem_sdiff.mp hz1W).1
              have hz2M : z2 ∈ M := (Finset.mem_sdiff.mp hz2W).1
              have hsplit_Nu (z : Fin 15) : (M.filter (C.Adj z)).card =
                  (Wu.filter (C.Adj z)).card + ((M.filter (C.Adj u)).filter (C.Adj z)).card := by
                have heq : M.filter (C.Adj z) = Wu.filter (C.Adj z) ∪ (M.filter (C.Adj u)).filter (C.Adj z) := by
                  ext w; simp only [Wu, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]; tauto
                rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_sdiff.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
              have hdisj_Nu : Disjoint ((M.filter (C.Adj u)).filter (C.Adj z1)) ((M.filter (C.Adj u)).filter (C.Adj z2)) :=
                Finset.disjoint_left.mpr fun w h1 h2 => no_tri C hTri hz12 (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.symm
              have hle4 : ((M.filter (C.Adj u)).filter (C.Adj z1)).card + ((M.filter (C.Adj u)).filter (C.Adj z2)).card ≤ 4 := by
                rw [← Finset.card_union_of_disjoint hdisj_Nu, ← hallr4 u huN]
                exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
              have hz1_3 : (M.filter (C.Adj z1)).card = 3 := by
                have := hsplit_Nu z1; have := hsplit_Nu z2; have := hlow2 z1 hz1M; have := hlow2 z2 hz2M; omega
              have hz2_3 : (M.filter (C.Adj z2)).card = 3 := by
                have := hsplit_Nu z1; have := hsplit_Nu z2; have := hlow2 z1 hz1M; have := hlow2 z2 hz2M; omega
              have hk1 : (N.filter (C.Adj z1)).card = 2 := hP3_k2 z1 hz1M hz1_3
              have hk2 : (N.filter (C.Adj z2)).card = 2 := hP3_k2 z2 hz2M hz2_3
              have hdisj_Nz : Disjoint (N.filter (C.Adj z1)) (N.filter (C.Adj z2)) :=
                Finset.disjoint_left.mpr fun w h1 h2 => no_tri C hTri hz12 (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.symm
              have hsub_Nu : N.filter (C.Adj z1) ∪ N.filter (C.Adj z2) ⊆ N.erase u := by
                intro w hw
                rcases Finset.mem_union.mp hw with h1 | h2
                · refine Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hz1W).2 (Finset.mem_filter.mpr ⟨hz1M, h ▸ (Finset.mem_filter.mp h1).2.symm⟩), (Finset.mem_filter.mp h1).1⟩
                · refine Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hz2W).2 (Finset.mem_filter.mpr ⟨hz2M, h ▸ (Finset.mem_filter.mp h2).2.symm⟩), (Finset.mem_filter.mp h2).1⟩
              have hle3 := Finset.card_le_card hsub_Nu
              rw [Finset.card_union_of_disjoint hdisj_Nz, Finset.card_erase_of_mem huN, hN4, hk1, hk2] at hle3
              omega

/-- Complete proof that `M1 = 36169948434793600` fits in every triangle-free graph on `Fin 15`. -/
private lemma fits_M1 (C : SimpleGraph (Fin 15)) (hTri : C.CliqueFree 3) : Fits M1 C := by
  by_cases h7 : ∃ I : Finset (Fin 15), I.card = 7 ∧ C.IsIndepSet (I : Set (Fin 15))
  · obtain ⟨I, hI7, hInd⟩ := h7
    exact (fits_of_indep7 C hTri I hI7 hInd).1
  · by_cases h6 : ∃ I : Finset (Fin 15), I.card = 6 ∧ C.IsIndepSet (I : Set (Fin 15))
    · obtain ⟨I, hI6, hInd⟩ := h6
      exact fits_M1_of_indep6 C hTri h7 I hI6 hInd
    · exact fits_M1_of_alpha5 C hTri h6

end Erdos1182H3Proof

/- ### Section 4: Main Theorem -/

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1.H3 := by
  intro m hm C hTri
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact Erdos1182H3Proof.fits_M1 C hTri
  · exact Erdos1182H3Proof.fits_M2 C hTri

