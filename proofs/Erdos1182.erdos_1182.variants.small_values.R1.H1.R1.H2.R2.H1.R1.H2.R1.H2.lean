import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

open SimpleGraph Finset
open scoped Classical

private theorem not_adj_common_nbr {C : SimpleGraph (Fin 13)} (ht : C.CliqueFree 3)
    {u v z : Fin 13} (huv : C.Adj u v) (huz : C.Adj u z) (hvz : C.Adj v z) : False :=
  ht {u, v, z} (SimpleGraph.is3Clique_iff.mpr ⟨u, v, z, huv, huz, hvz, rfl⟩)

private theorem mask_bit_3 : (33688088 : ℕ).testBit 3 = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; norm_num
private theorem mask_bit_4 : (33688088 : ℕ).testBit 4 = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; norm_num
private theorem mask_bit_9 : (33688088 : ℕ).testBit 9 = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; norm_num
private theorem mask_bit_11 : (33688088 : ℕ).testBit 11 = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; norm_num
private theorem mask_bit_17 : (33688088 : ℕ).testBit 17 = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; norm_num

private def vec7 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 : α) : Fin 7 → α
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3
  | ⟨4, _⟩ => v4
  | ⟨5, _⟩ => v5
  | ⟨6, _⟩ => v6

private theorem vec7_inj {α : Type*} {v0 v1 v2 v3 v4 v5 v6 : α}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5) (h06 : v0 ≠ v6)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5) (h16 : v1 ≠ v6)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h26 : v2 ≠ v6)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h36 : v3 ≠ v6)
    (h45 : v4 ≠ v5) (h46 : v4 ≠ v6)
    (h56 : v5 ≠ v6) :
    Function.Injective (vec7 v0 v1 v2 v3 v4 v5 v6) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [vec7] at hij ⊢
  all_goals first
    | rfl
    | exact absurd hij ‹_›
    | exact absurd hij.symm ‹_›

private theorem no_indep5 {C : SimpleGraph (Fin 13)}
    (hno5 : ¬ (∃ g : Fin 5 ↪ Fin 13, ∀ i j, i ≠ j → ¬ C.Adj (g i) (g j)))
    {S : Finset (Fin 13)} (hcard : 5 ≤ S.card) (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ C.Adj x y) : False := by
  obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq hcard
  let g : Fin 5 ↪ Fin 13 := (T.orderEmbOfFin hTcard).toEmbedding
  exact hno5 ⟨g, fun i j _ =>
    hind (g i) (hTS (orderEmbOfFin_mem T hTcard i)) (g j) (hTS (orderEmbOfFin_mem T hTcard j))⟩

private theorem sum_deg_even (C : SimpleGraph (Fin 13)) (S : Finset (Fin 13)) :
    Even (∑ u ∈ S, (S.filter (C.Adj u)).card) := by
  have h1 : (∑ u ∈ S, (S.filter (C.Adj u)).card) =
      ((S ×ˢ S).filter (fun p => C.Adj p.1 p.2)).card := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun u _ => ?_
    rw [card_filter]
  rw [h1]
  set A := (S ×ˢ S).filter (fun p => C.Adj p.1 p.2 ∧ p.1 < p.2)
  set B := (S ×ˢ S).filter (fun p => C.Adj p.1 p.2 ∧ p.2 < p.1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    exact lt_asymm (mem_filter.mp hpA).2.2 (mem_filter.mp hpB).2.2
  have hunion : (S ×ˢ S).filter (fun p => C.Adj p.1 p.2) = A ∪ B := by
    ext p
    simp only [A, B, mem_union, mem_filter]
    constructor
    · intro ⟨hp, hadj⟩
      rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
      · exact Or.inl ⟨hp, hadj, hlt⟩
      · exact Or.inr ⟨hp, hadj, hgt⟩
    · rintro (⟨hp, hadj, _⟩ | ⟨hp, hadj, _⟩) <;> exact ⟨hp, hadj⟩
  have hcardAB : A.card = B.card := by
    refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hmem, hadj, hlt⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hmem
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hadj.symm, hlt⟩
    · intro p _ q _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      obtain ⟨hmem, hadj, hgt⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hmem
      exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hadj.symm, hgt⟩, rfl⟩
  rw [hunion, card_union_of_disjoint hdisj, hcardAB]
  exact ⟨B.card, rfl⟩

private theorem embed_c5_iso {C : SimpleGraph (Fin 13)} {v0 v1 v2 v3 v4 x y : Fin 13}
    (h01_ne : v0 ≠ v1) (h02_ne : v0 ≠ v2) (h03_ne : v0 ≠ v3) (h04_ne : v0 ≠ v4)
    (h12_ne : v1 ≠ v2) (h13_ne : v1 ≠ v3) (h14_ne : v1 ≠ v4)
    (h23_ne : v2 ≠ v3) (h24_ne : v2 ≠ v4) (h34_ne : v3 ≠ v4)
    (hx_ne : v0 ≠ x ∧ v1 ≠ x ∧ v2 ≠ x ∧ v3 ≠ x ∧ v4 ≠ x)
    (hy_ne : v0 ≠ y ∧ v1 ≠ y ∧ v2 ≠ y ∧ v3 ≠ y ∧ v4 ≠ y)
    (hxy_ne : x ≠ y)
    (h01_no : ¬ C.Adj v0 v1) (h02_no : ¬ C.Adj v0 v2) (h34_no : ¬ C.Adj v3 v4)
    (h13_no : ¬ C.Adj v1 v3) (h24_no : ¬ C.Adj v2 v4) (hxy_no : ¬ C.Adj x y)
    (hx_no : ¬ C.Adj x v0 ∧ ¬ C.Adj x v1 ∧ ¬ C.Adj x v2 ∧ ¬ C.Adj x v3 ∧ ¬ C.Adj x v4)
    (hy_no : ¬ C.Adj y v0 ∧ ¬ C.Adj y v1 ∧ ¬ C.Adj y v2 ∧ ¬ C.Adj y v3 ∧ ¬ C.Adj y v4) :
    ∃ e : Fin 7 ↪ Fin 13, ∀ i j, i ≠ j →
      (33688088 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j) := by
  let eFun : Fin 7 → Fin 13 := vec7 v0 v1 v2 v3 v4 x y
  have heInj : Function.Injective eFun :=
    vec7_inj h01_ne h02_ne h03_ne h04_ne hx_ne.1 hy_ne.1
      h12_ne h13_ne h14_ne hx_ne.2.1 hy_ne.2.1
      h23_ne h24_ne hx_ne.2.2.1 hy_ne.2.2.1
      h34_ne hx_ne.2.2.2.1 hy_ne.2.2.2.1
      hx_ne.2.2.2.2 hy_ne.2.2.2.2 hxy_ne
  have h5no : ∀ j : Fin 7, j ≠ 5 → ¬ C.Adj x (eFun j) := by
    intro j hj
    fin_cases j
    · exact hx_no.1
    · exact hx_no.2.1
    · exact hx_no.2.2.1
    · exact hx_no.2.2.2.1
    · exact hx_no.2.2.2.2
    · exact absurd rfl hj
    · exact hxy_no
  have h6no : ∀ j : Fin 7, j ≠ 6 → ¬ C.Adj y (eFun j) := by
    intro j hj
    fin_cases j
    · exact hy_no.1
    · exact hy_no.2.1
    · exact hy_no.2.2.1
    · exact hy_no.2.2.2.1
    · exact hy_no.2.2.2.2
    · exact fun h => hxy_no h.symm
    · exact absurd rfl hj
  have hsmall : ∀ i j : Fin 7, i.val < j.val → j.val < 5 →
      (33688088 : ℕ).testBit (i.val * 7 + j.val) = false → ¬ C.Adj (eFun i) (eFun j) := by
    intro i j hij hj5 hbit
    fin_cases i <;> fin_cases j
    all_goals first
      | (exfalso; revert hij hj5; decide)
      | exact h01_no
      | exact h02_no
      | exact h13_no
      | exact h24_no
      | exact h34_no
      | exact absurd (by simpa using hbit) (by rw [mask_bit_3]; decide)
      | exact absurd (by simpa using hbit) (by rw [mask_bit_4]; decide)
      | exact absurd (by simpa using hbit) (by rw [mask_bit_9]; decide)
      | exact absurd (by simpa using hbit) (by rw [mask_bit_11]; decide)
      | exact absurd (by simpa using hbit) (by rw [mask_bit_17]; decide)
  refine ⟨⟨eFun, heInj⟩, ?_⟩
  intro i j hij hbit
  by_cases hi5 : i = 5
  · subst hi5; exact h5no j hij.symm
  · by_cases hj5 : j = 5
    · subst hj5; exact fun h => h5no i hij h.symm
    · by_cases hi6 : i = 6
      · subst hi6; exact h6no j hij.symm
      · by_cases hj6 : j = 6
        · subst hj6; exact fun h => h6no i hij h.symm
        · have hi_lt : i.val < 5 := by omega
          have hj_lt : j.val < 5 := by omega
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hbit
            exact hsmall i j hlt hj_lt hbit
          · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hbit
            exact fun h => hsmall j i hgt hi_lt hbit h.symm

theorem OMA.solution :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro C ht _l _hl hno5
  have hdeg_le : ∀ v : Fin 13, C.degree v ≤ 4 := by
    intro v
    by_contra hgt
    push Not at hgt
    exact no_indep5 hno5 (by rwa [C.card_neighborFinset_eq_degree])
      (OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1.neighbor_indep ht v)
  have hdeg_ge : ∀ v : Fin 13, 4 ≤ C.degree v := by
    intro v
    by_contra hlt
    push Not at hlt
    set S : Finset (Fin 13) := univ \ insert v (C.neighborFinset v)
    have hvN : v ∉ C.neighborFinset v := by simp
    have hScard : 9 ≤ S.card := by
      have hi : (insert v (C.neighborFinset v)).card = C.degree v + 1 := by
        rw [card_insert_of_notMem hvN, C.card_neighborFinset_eq_degree]
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hi]
      omega
    have hvS : ∀ z ∈ S, z ≠ v ∧ ¬ C.Adj v z := by
      intro z hz
      have h := (mem_sdiff.mp hz).2
      simp only [mem_insert, C.mem_neighborFinset, not_or] at h
      exact h
    by_cases h4 : ∃ u ∈ S, 4 ≤ (S.filter (C.Adj u)).card
    · obtain ⟨u, _, hdu⟩ := h4
      set J := S.filter (C.Adj u)
      have hvJ : v ∉ J := fun hv => (hvS v (filter_subset _ _ hv)).1 rfl
      refine no_indep5 hno5 (S := insert v J) (by rw [card_insert_of_notMem hvJ]; omega) ?_
      intro a ha b hb
      simp only [mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact C.loopless.irrefl _
      · exact (hvS b (filter_subset _ _ hb)).2
      · exact fun h => (hvS a (filter_subset _ _ ha)).2 h.symm
      · exact fun hab => not_adj_common_nbr ht hab (mem_filter.mp ha).2.symm (mem_filter.mp hb).2.symm
    · push Not at h4
      have hex_u : ∃ u ∈ S, 6 ≤ (S \ insert u (S.filter (C.Adj u))).card := by
        by_cases h10 : 10 ≤ S.card
        · obtain ⟨u, huS⟩ := card_pos.mp (by omega : 0 < S.card)
          refine ⟨u, huS, ?_⟩
          have huN : u ∉ S.filter (C.Adj u) := by simp
          have hsub : insert u (S.filter (C.Adj u)) ⊆ S :=
            insert_subset_iff.mpr ⟨huS, filter_subset _ _⟩
          rw [card_sdiff_of_subset hsub, card_insert_of_notMem huN]
          have := h4 u huS
          omega
        · have hS9 : S.card = 9 := by omega
          have hex2 : ∃ u ∈ S, (S.filter (C.Adj u)).card ≤ 2 := by
            by_contra hall3
            push Not at hall3
            have heq3 : ∀ u ∈ S, (S.filter (C.Adj u)).card = 3 := fun u hu => by
              have := h4 u hu; have := hall3 u hu; omega
            have hsum : (∑ u ∈ S, (S.filter (C.Adj u)).card) = 27 := by
              rw [sum_congr rfl heq3, sum_const, hS9]; rfl
            have hev := sum_deg_even C S
            rw [hsum] at hev
            obtain ⟨k, hk⟩ := hev
            omega
          obtain ⟨u, huS, hdu2⟩ := hex2
          refine ⟨u, huS, ?_⟩
          have huN : u ∉ S.filter (C.Adj u) := by simp
          have hsub : insert u (S.filter (C.Adj u)) ⊆ S :=
            insert_subset_iff.mpr ⟨huS, filter_subset _ _⟩
          rw [card_sdiff_of_subset hsub, card_insert_of_notMem huN, hS9]
          omega
      obtain ⟨u, huS, hS'card⟩ := hex_u
      set S' := S \ insert u (S.filter (C.Adj u))
      obtain ⟨J, hJS', hJcard, hJind⟩ :=
        OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1.exists_indep_three
          C ht S' hS'card
      have huS' : ∀ z ∈ S', z ∈ S ∧ z ≠ u ∧ ¬ C.Adj u z := by
        intro z hz
        obtain ⟨hzS, hznot⟩ := mem_sdiff.mp hz
        simp only [mem_insert, mem_filter, not_or, not_and] at hznot
        exact ⟨hzS, hznot.1, hznot.2 hzS⟩
      have huJ : u ∉ J := fun h => (huS' u (hJS' h)).2.1 rfl
      have hvJ : v ∉ J := fun h => (hvS v (huS' v (hJS' h)).1).1 rfl
      have hvu : v ≠ u := (hvS u huS).1.symm
      have hv_not_uJ : v ∉ insert u J := by simp [hvu, hvJ]
      refine no_indep5 hno5 (S := insert v (insert u J)) ?_ ?_
      · rw [card_insert_of_notMem hv_not_uJ, card_insert_of_notMem huJ, hJcard]
      · intro a ha b hb
        simp only [mem_insert] at ha hb
        rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
        · exact C.loopless.irrefl _
        · exact (hvS _ huS).2
        · exact (hvS b (huS' b (hJS' hb)).1).2
        · exact fun h => (hvS _ huS).2 h.symm
        · exact C.loopless.irrefl _
        · exact (huS' b (hJS' hb)).2.2
        · exact fun h => (hvS a (huS' a (hJS' ha)).1).2 h.symm
        · exact fun h => (huS' a (hJS' ha)).2.2 h.symm
        · exact hJind a ha b hb
  have hdeg : ∀ v : Fin 13, C.degree v = 4 := fun v => le_antisymm (hdeg_le v) (hdeg_ge v)
  set x : Fin 13 := 0
  set Nx : Finset (Fin 13) := C.neighborFinset x
  have hNxcard : Nx.card = 4 := by rw [C.card_neighborFinset_eq_degree, hdeg x]
  have hxNx : x ∉ Nx := by simp [Nx]
  set U : Finset (Fin 13) := univ \ insert x Nx
  have hUcard : U.card = 8 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxNx, hNxcard]
  have hdouble : ∑ y ∈ U, (Nx.filter (C.Adj y)).card = 12 := by
    have hswap : (∑ y ∈ U, (Nx.filter (C.Adj y)).card) =
        ∑ z ∈ Nx, (U.filter (C.Adj z)).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
      simp [C.adj_comm]
    rw [hswap]
    have hrow : ∀ z ∈ Nx, (U.filter (C.Adj z)).card = 3 := by
      intro z hz
      have hxz : C.Adj x z := (C.mem_neighborFinset x z).mp hz
      have hsub : U.filter (C.Adj z) = (C.neighborFinset z).erase x := by
        ext w
        simp only [U, Nx, mem_filter, mem_sdiff, mem_univ, true_and, mem_insert,
          C.mem_neighborFinset, not_or, mem_erase]
        constructor
        · rintro ⟨⟨hwx, _⟩, hzw⟩
          exact ⟨hwx, hzw⟩
        · rintro ⟨hwx, hzw⟩
          refine ⟨⟨hwx, fun hxw => not_adj_common_nbr ht hxz hxw hzw⟩, hzw⟩
      rw [hsub, card_erase_of_mem ((C.mem_neighborFinset z x).mpr hxz.symm),
        C.card_neighborFinset_eq_degree, hdeg z]
    rw [sum_congr rfl hrow, sum_const, hNxcard]
    rfl
  have hex_y : ∃ y ∈ U, 2 ≤ (Nx.filter (C.Adj y)).card := by
    by_contra hall1
    push Not at hall1
    have hle : (∑ y ∈ U, (Nx.filter (C.Adj y)).card) ≤ ∑ _y ∈ U, 1 :=
      sum_le_sum fun y hy => Nat.le_of_lt_succ (hall1 y hy)
    rw [sum_const, hUcard, smul_eq_mul] at hle
    omega
  obtain ⟨y, hyU, hxy_cap⟩ := hex_y
  have hyx : y ≠ x := by
    have := (mem_sdiff.mp hyU).2
    simp only [mem_insert, not_or] at this
    exact this.1
  have hxy_no : ¬ C.Adj x y := by
    have := (mem_sdiff.mp hyU).2
    simp only [Nx, mem_insert, C.mem_neighborFinset, not_or] at this
    exact this.2
  set Ny : Finset (Fin 13) := C.neighborFinset y
  have hNycard : Ny.card = 4 := by rw [C.card_neighborFinset_eq_degree, hdeg y]
  have hcap_eq : Nx ∩ Ny = Nx.filter (C.Adj y) := by
    ext z
    simp [Ny, C.mem_neighborFinset]
  have hunion_le : (Nx ∪ Ny).card ≤ 6 := by
    have hci := card_union_add_card_inter Nx Ny
    rw [hNxcard, hNycard, hcap_eq] at hci
    omega
  set Forb : Finset (Fin 13) := insert x (insert y (Nx ∪ Ny))
  have hForb_le : Forb.card ≤ 8 := by
    calc Forb.card ≤ (insert y (Nx ∪ Ny)).card + 1 := card_insert_le _ _
      _ ≤ (Nx ∪ Ny).card + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) 1
      _ ≤ 8 := by omega
  set W : Finset (Fin 13) := univ \ Forb
  have hWcard : 5 ≤ W.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨W5, hW5W, hW5card⟩ := exists_subset_card_eq hWcard
  have hW5_prop : ∀ w ∈ W5, w ≠ x ∧ w ≠ y ∧ ¬ C.Adj x w ∧ ¬ C.Adj y w := by
    intro w hw
    have hnot := (mem_sdiff.mp (hW5W hw)).2
    simp only [Forb, Nx, Ny, mem_insert, mem_union, C.mem_neighborFinset, not_or] at hnot
    exact ⟨hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2⟩
  have hno_ind3 : ∀ S ⊆ W5, 3 ≤ S.card → (∀ a ∈ S, ∀ b ∈ S, ¬ C.Adj a b) → False := by
    intro S hSW hScard hSind
    have hxS : x ∉ S := fun h => (hW5_prop x (hSW h)).1 rfl
    have hyS : y ∉ S := fun h => (hW5_prop y (hSW h)).2.1 rfl
    have hx_not_yS : x ∉ insert y S := by simp [hyx.symm, hxS]
    refine no_indep5 hno5 (S := insert x (insert y S))
      (by rw [card_insert_of_notMem hx_not_yS, card_insert_of_notMem hyS]; omega) ?_
    intro a ha b hb
    simp only [mem_insert] at ha hb
    rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
    · exact C.loopless.irrefl _
    · exact hxy_no
    · exact (hW5_prop b (hSW hb)).2.2.1
    · exact fun h => hxy_no h.symm
    · exact C.loopless.irrefl _
    · exact (hW5_prop b (hSW hb)).2.2.2
    · exact fun h => (hW5_prop a (hSW ha)).2.2.1 h.symm
    · exact fun h => (hW5_prop a (hSW ha)).2.2.2 h.symm
    · exact hSind a ha b hb
  have hW5_deg : ∀ a ∈ W5, (W5.filter (C.Adj a)).card = 2 := by
    intro a ha
    have hle2 : (W5.filter (C.Adj a)).card ≤ 2 := by
      by_contra hgt
      push Not at hgt
      exact hno_ind3 (W5.filter (C.Adj a)) (filter_subset _ _) hgt
        (fun b hb c hc hbc => not_adj_common_nbr ht hbc (mem_filter.mp hb).2.symm (mem_filter.mp hc).2.symm)
    have hge2 : 2 ≤ (W5.filter (C.Adj a)).card := by
      by_contra hlt
      push Not at hlt
      set R := W5 \ insert a (W5.filter (C.Adj a))
      have haN : a ∉ W5.filter (C.Adj a) := by simp
      have hsub : insert a (W5.filter (C.Adj a)) ⊆ W5 := insert_subset_iff.mpr ⟨ha, filter_subset _ _⟩
      have hRcard : 3 ≤ R.card := by
        rw [card_sdiff_of_subset hsub, card_insert_of_notMem haN, hW5card]
        omega
      obtain ⟨T, hTR, hTcard⟩ := exists_subset_card_eq hRcard
      let fT : Fin 3 ↪ Fin 13 := (T.orderEmbOfFin hTcard).toEmbedding
      set b := fT 0; set c := fT 1; set d := fT 2
      have hbR : b ∈ R := hTR (orderEmbOfFin_mem T hTcard 0)
      have hcR : c ∈ R := hTR (orderEmbOfFin_mem T hTcard 1)
      have hdR : d ∈ R := hTR (orderEmbOfFin_mem T hTcard 2)
      have hbc_ne : b ≠ c := fT.injective.ne (by decide)
      have hbd_ne : b ≠ d := fT.injective.ne (by decide)
      have hcd_ne : c ≠ d := fT.injective.ne (by decide)
      have hRprop : ∀ z ∈ R, z ∈ W5 ∧ z ≠ a ∧ ¬ C.Adj a z := by
        intro z hz
        obtain ⟨hzW, hznot⟩ := mem_sdiff.mp hz
        simp only [mem_insert, mem_filter, not_or, not_and] at hznot
        exact ⟨hzW, hznot.1, hznot.2 hzW⟩
      have mk_ind3 : ∀ p q, p ∈ R → q ∈ R → p ≠ q → ¬ C.Adj p q → False := by
        intro p q hpR hqR hpq hno
        have hp := hRprop p hpR
        have hq := hRprop q hqR
        refine hno_ind3 {a, p, q} ?_ ?_ ?_
        · intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact ha
          · exact hp.1
          · exact hq.1
        · rw [card_insert_of_notMem (by simp [hp.2.1.symm, hq.2.1.symm]),
            card_insert_of_notMem (by simp [hpq]), card_singleton]
        · intro r hr s hs
          simp only [mem_insert, mem_singleton] at hr hs
          rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl
          · exact C.loopless.irrefl _
          · exact hp.2.2
          · exact hq.2.2
          · exact fun h => hp.2.2 h.symm
          · exact C.loopless.irrefl _
          · exact hno
          · exact fun h => hq.2.2 h.symm
          · exact fun h => hno h.symm
          · exact C.loopless.irrefl _
      by_cases hbc : C.Adj b c
      · by_cases hbd : C.Adj b d
        · by_cases hcd : C.Adj c d
          · exact not_adj_common_nbr ht hbc hbd hcd
          · exact mk_ind3 c d hcR hdR hcd_ne hcd
        · exact mk_ind3 b d hbR hdR hbd_ne hbd
      · exact mk_ind3 b c hbR hcR hbc_ne hbc
    omega
  obtain ⟨v0, hv0W⟩ := card_pos.mp (by omega : 0 < W5.card)
  set N0 : Finset (Fin 13) := W5.filter (C.Adj v0)
  have hN0card : N0.card = 2 := hW5_deg v0 hv0W
  let f0 : Fin 2 ↪ Fin 13 := (N0.orderEmbOfFin hN0card).toEmbedding
  set v3 := f0 0; set v4 := f0 1
  have hv3N : v3 ∈ N0 := orderEmbOfFin_mem N0 hN0card 0
  have hv4N : v4 ∈ N0 := orderEmbOfFin_mem N0 hN0card 1
  have hv3W : v3 ∈ W5 := (mem_filter.mp hv3N).1
  have hv4W : v4 ∈ W5 := (mem_filter.mp hv4N).1
  have h03 : C.Adj v0 v3 := (mem_filter.mp hv3N).2
  have h04 : C.Adj v0 v4 := (mem_filter.mp hv4N).2
  have h34_ne : v3 ≠ v4 := f0.injective.ne (by decide)
  have h03_ne : v0 ≠ v3 := h03.ne
  have h04_ne : v0 ≠ v4 := h04.ne
  have h34_no : ¬ C.Adj v3 v4 := fun h => not_adj_common_nbr ht h03 h04 h
  set M : Finset (Fin 13) := W5 \ {v0, v3, v4}
  have hMsub : ({v0, v3, v4} : Finset (Fin 13)) ⊆ W5 := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hMcard : M.card = 2 := by
    rw [card_sdiff_of_subset hMsub, hW5card,
      card_insert_of_notMem (by simp [h03_ne, h04_ne]),
      card_insert_of_notMem (by simp [h34_ne]), card_singleton]
  have hN4_M : 1 ≤ (M.filter (C.Adj v4)).card := by
    have hsubN4 : W5.filter (C.Adj v4) ⊆ insert v0 (M.filter (C.Adj v4)) := by
      intro z hz
      obtain ⟨hzW, h4z⟩ := mem_filter.mp hz
      by_cases hz0 : z = v0
      · exact mem_insert.mpr (Or.inl hz0)
      · refine mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzW, ?_⟩, h4z⟩)
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hz0, fun h => h34_no (h ▸ h4z.symm), h4z.ne'⟩
    have hle := card_le_card hsubN4
    rw [hW5_deg v4 hv4W] at hle
    have hle2 := hle.trans (card_insert_le _ _)
    omega
  obtain ⟨v1, hv1M4⟩ := card_pos.mp hN4_M
  have hv1M : v1 ∈ M := (mem_filter.mp hv1M4).1
  have h41 : C.Adj v4 v1 := (mem_filter.mp hv1M4).2
  have hM2card : (M.erase v1).card = 1 := by rw [card_erase_of_mem hv1M, hMcard]
  obtain ⟨v2, hv2eq⟩ := card_eq_one.mp hM2card
  have hv2e : v2 ∈ M.erase v1 := hv2eq.symm ▸ mem_singleton_self v2
  have h21_ne : v2 ≠ v1 := (mem_erase.mp hv2e).1
  have hv2M : v2 ∈ M := mem_of_mem_erase hv2e
  have hv1W : v1 ∈ W5 := sdiff_subset hv1M
  have hv2W : v2 ∈ W5 := sdiff_subset hv2M
  have hM_ne : ∀ z ∈ M, z ≠ v0 ∧ z ≠ v3 ∧ z ≠ v4 := by
    intro z hz
    have := (mem_sdiff.mp hz).2
    simp only [mem_insert, mem_singleton, not_or] at this
    exact this
  have h10_ne : v1 ≠ v0 := (hM_ne v1 hv1M).1
  have h13_ne : v1 ≠ v3 := (hM_ne v1 hv1M).2.1
  have h14_ne : v1 ≠ v4 := (hM_ne v1 hv1M).2.2
  have h20_ne : v2 ≠ v0 := (hM_ne v2 hv2M).1
  have h23_ne : v2 ≠ v3 := (hM_ne v2 hv2M).2.1
  have h24_ne : v2 ≠ v4 := (hM_ne v2 hv2M).2.2
  have hN0_eq : N0 = {v3, v4} := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      have hsurj : (univ.image f0) = N0 := by
        refine eq_of_subset_of_card_le ?_ ?_
        · intro w hw
          obtain ⟨k, _, rfl⟩ := mem_image.mp hw
          exact orderEmbOfFin_mem N0 hN0card k
        · rw [card_image_of_injective _ f0.injective, card_univ, Fintype.card_fin, hN0card]
      rw [← hsurj] at hz
      obtain ⟨k, _, rfl⟩ := mem_image.mp hz
      fin_cases k <;> simp [v3, v4]
    · rw [card_insert_of_notMem (by simp [h34_ne]), card_singleton, hN0card]
  have h01_no : ¬ C.Adj v0 v1 := by
    intro h
    have hv1N0 : v1 ∈ ({v3, v4} : Finset (Fin 13)) := hN0_eq ▸ mem_filter.mpr ⟨hv1W, h⟩
    simp only [mem_insert, mem_singleton] at hv1N0
    rcases hv1N0 with rfl | rfl <;> contradiction
  have h02_no : ¬ C.Adj v0 v2 := by
    intro h
    have hv2N0 : v2 ∈ ({v3, v4} : Finset (Fin 13)) := hN0_eq ▸ mem_filter.mpr ⟨hv2W, h⟩
    simp only [mem_insert, mem_singleton] at hv2N0
    rcases hv2N0 with rfl | rfl <;> contradiction
  have h24_no : ¬ C.Adj v2 v4 := by
    intro h
    have hsub : ({v0, v1, v2} : Finset (Fin 13)) ⊆ W5.filter (C.Adj v4) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hv0W, h04.symm⟩
      · exact mem_filter.mpr ⟨hv1W, h41⟩
      · exact mem_filter.mpr ⟨hv2W, h.symm⟩
    have hle := card_le_card hsub
    rw [hW5_deg v4 hv4W,
      card_insert_of_notMem (by simp [h10_ne.symm, h20_ne.symm]),
      card_insert_of_notMem (by simp [h21_ne.symm]), card_singleton] at hle
    omega
  have hW5_eq : W5 = {v0, v1, v2, v3, v4} := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      by_cases h1 : z ∈ ({v0, v3, v4} : Finset (Fin 13))
      · simp only [mem_insert, mem_singleton] at h1 ⊢; tauto
      · have hzM : z ∈ M := mem_sdiff.mpr ⟨hz, h1⟩
        by_cases hz1 : z = v1
        · simp [hz1]
        · have hz2 : z = v2 := mem_singleton.mp (hv2eq ▸ mem_erase.mpr ⟨hz1, hzM⟩)
          simp [hz2]
    · rw [hW5card,
        card_insert_of_notMem (by simp [h10_ne.symm, h20_ne.symm, h03_ne, h04_ne]),
        card_insert_of_notMem (by simp [h21_ne.symm, h13_ne, h14_ne]),
        card_insert_of_notMem (by simp [h23_ne, h24_ne]),
        card_insert_of_notMem (by simp [h34_ne]), card_singleton]
  have hN2_eq : W5.filter (C.Adj v2) = {v1, v3} := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨hzW, h2z⟩ := mem_filter.mp hz
      rw [hW5_eq] at hzW
      simp only [mem_insert, mem_singleton] at hzW ⊢
      rcases hzW with rfl | rfl | rfl | rfl | rfl
      · exact absurd h2z.symm h02_no
      · exact Or.inl rfl
      · exact absurd h2z (C.loopless.irrefl _)
      · exact Or.inr rfl
      · exact absurd h2z h24_no
    · rw [card_insert_of_notMem (by simp [h13_ne]), card_singleton, hW5_deg v2 hv2W]
  have h21 : C.Adj v2 v1 := (mem_filter.mp (hN2_eq.symm ▸ mem_insert_self v1 {v3})).2
  have h23 : C.Adj v2 v3 := (mem_filter.mp (hN2_eq.symm ▸ mem_insert_of_mem (mem_singleton_self v3))).2
  have h13_no : ¬ C.Adj v1 v3 := fun h => not_adj_common_nbr ht h21 h23 h
  exact embed_c5_iso h10_ne.symm h20_ne.symm h03_ne h04_ne h21_ne.symm h13_ne h14_ne h23_ne h24_ne h34_ne
    ⟨(hW5_prop _ hv0W).1, (hW5_prop _ hv1W).1, (hW5_prop _ hv2W).1, (hW5_prop _ hv3W).1, (hW5_prop _ hv4W).1⟩
    ⟨(hW5_prop _ hv0W).2.1, (hW5_prop _ hv1W).2.1, (hW5_prop _ hv2W).2.1, (hW5_prop _ hv3W).2.1, (hW5_prop _ hv4W).2.1⟩
    hyx.symm h01_no h02_no h34_no h13_no h24_no hxy_no
    ⟨(hW5_prop _ hv0W).2.2.1, (hW5_prop _ hv1W).2.2.1, (hW5_prop _ hv2W).2.2.1, (hW5_prop _ hv3W).2.2.1, (hW5_prop _ hv4W).2.2.1⟩
    ⟨(hW5_prop _ hv0W).2.2.2, (hW5_prop _ hv1W).2.2.2, (hW5_prop _ hv2W).2.2.2, (hW5_prop _ hv3W).2.2.2, (hW5_prop _ hv4W).2.2.2⟩
