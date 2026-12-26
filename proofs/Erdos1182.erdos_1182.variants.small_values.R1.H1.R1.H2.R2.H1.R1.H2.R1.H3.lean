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
private theorem mask_bit_25 : (33688088 : ℕ).testBit 25 = true := by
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

private theorem extend_subset {α : Type*} [DecidableEq α] {A S : Finset α} {k : ℕ}
    (hAS : A ⊆ S) (hAk : A.card ≤ k) (hkS : k ≤ S.card) :
    ∃ B, A ⊆ B ∧ B ⊆ S ∧ B.card = k := by
  have hdiff : k - A.card ≤ (S \ A).card := by
    rw [card_sdiff_of_subset hAS]
    omega
  obtain ⟨D, hDsub, hDcard⟩ := exists_subset_card_eq hdiff
  refine ⟨A ∪ D, subset_union_left, union_subset hAS (hDsub.trans sdiff_subset), ?_⟩
  rw [card_union_of_disjoint (disjoint_sdiff.mono_right hDsub), hDcard]
  omega

private theorem embed_B2 {C : SimpleGraph (Fin 13)} {I U2 U3 : Finset (Fin 13)} {u v : Fin 13}
    (hIcard : I.card = 5) (hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
    (huv_ne : u ≠ v) (huI : u ∉ I) (hvI : v ∉ I) (huv_no : ¬ C.Adj u v)
    (hU2sub : U2 ⊆ U3) (hU3sub : U3 ⊆ I) (hU2card : U2.card = 2) (hU3card : U3.card = 3)
    (huN : I.filter (C.Adj u) ⊆ U2) (hvN : I.filter (C.Adj v) ⊆ U3) :
    ∃ e : Fin 7 ↪ Fin 13, ∀ i j, i ≠ j →
      (33688088 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j) := by
  set U1 : Finset (Fin 13) := U3 \ U2
  have hU1card : U1.card = 1 := by rw [card_sdiff_of_subset hU2sub, hU3card, hU2card]
  set UR : Finset (Fin 13) := I \ U3
  have hURcard : UR.card = 2 := by rw [card_sdiff_of_subset hU3sub, hIcard, hU3card]
  let f1 : Fin 1 ↪ Fin 13 := (U1.orderEmbOfFin hU1card).toEmbedding
  let f2 : Fin 2 ↪ Fin 13 := (U2.orderEmbOfFin hU2card).toEmbedding
  let fR : Fin 2 ↪ Fin 13 := (UR.orderEmbOfFin hURcard).toEmbedding
  have hf1_mem : ∀ k, f1 k ∈ U1 := fun k => orderEmbOfFin_mem U1 hU1card k
  have hf2_mem : ∀ k, f2 k ∈ U2 := fun k => orderEmbOfFin_mem U2 hU2card k
  have hfR_mem : ∀ k, fR k ∈ UR := fun k => orderEmbOfFin_mem UR hURcard k
  have hf1_I : ∀ k, f1 k ∈ I := fun k => hU3sub (sdiff_subset (hf1_mem k))
  have hf2_I : ∀ k, f2 k ∈ I := fun k => hU3sub (hU2sub (hf2_mem k))
  have hfR_I : ∀ k, fR k ∈ I := fun k => sdiff_subset (hfR_mem k)
  have h12 : ∀ a b, f1 a ≠ f2 b := fun a b h =>
    (mem_sdiff.mp (hf1_mem a)).2 (h ▸ hf2_mem b)
  have h1R : ∀ a b, f1 a ≠ fR b := fun a b h =>
    (mem_sdiff.mp (hfR_mem b)).2 (h ▸ sdiff_subset (hf1_mem a))
  have h2R : ∀ a b, f2 a ≠ fR b := fun a b h =>
    (mem_sdiff.mp (hfR_mem b)).2 (h ▸ hU2sub (hf2_mem a))
  have hu_not_U1 : ∀ k, ¬ C.Adj u (f1 k) := fun k hadj =>
    (mem_sdiff.mp (hf1_mem k)).2 (huN (mem_filter.mpr ⟨hf1_I k, hadj⟩))
  have hu_not_UR : ∀ k, ¬ C.Adj u (fR k) := fun k hadj =>
    (mem_sdiff.mp (hfR_mem k)).2 (hU2sub (huN (mem_filter.mpr ⟨hfR_I k, hadj⟩)))
  have hv_not_UR : ∀ k, ¬ C.Adj v (fR k) := fun k hadj =>
    (mem_sdiff.mp (hfR_mem k)).2 (hvN (mem_filter.mpr ⟨hfR_I k, hadj⟩))
  let eFun : Fin 7 → Fin 13 := vec7 (f1 0) u (f2 0) v (f2 1) (fR 0) (fR 1)
  have heInj : Function.Injective eFun :=
    vec7_inj
      (fun h => huI (h ▸ hf1_I 0)) (h12 0 0) (fun h => hvI (h ▸ hf1_I 0))
      (h12 0 1) (h1R 0 0) (h1R 0 1)
      (fun h => huI (h.symm ▸ hf2_I 0)) huv_ne (fun h => huI (h.symm ▸ hf2_I 1))
      (fun h => huI (h.symm ▸ hfR_I 0)) (fun h => huI (h.symm ▸ hfR_I 1))
      (fun h => hvI (h ▸ hf2_I 0)) (f2.injective.ne (by decide)) (h2R 0 0) (h2R 0 1)
      (fun h => hvI (h.symm ▸ hf2_I 1)) (fun h => hvI (h.symm ▸ hfR_I 0))
      (fun h => hvI (h.symm ▸ hfR_I 1))
      (h2R 1 0) (h2R 1 1)
      (fR.injective.ne (by decide))
  have hmemI : ∀ i : Fin 7, i ≠ 1 → i ≠ 3 → eFun i ∈ I := by
    intro i h1 h3
    fin_cases i
    · exact hf1_I 0
    · exact absurd rfl h1
    · exact hf2_I 0
    · exact absurd rfl h3
    · exact hf2_I 1
    · exact hfR_I 0
    · exact hfR_I 1
  have h1not : ∀ j : Fin 7, j ≠ 1 →
      (33688088 : ℕ).testBit ((min (1 : Fin 7) j).val * 7 + (max (1 : Fin 7) j).val) = false →
      ¬ C.Adj u (eFun j) := by
    intro j hj hbit
    fin_cases j
    · exact hu_not_U1 0
    · exact absurd rfl hj
    · exact absurd (by simpa [min_eq_left, max_eq_right] using hbit) (by rw [mask_bit_9]; decide)
    · exact huv_no
    · exact absurd (by simpa [min_eq_left, max_eq_right] using hbit) (by rw [mask_bit_11]; decide)
    · exact hu_not_UR 0
    · exact hu_not_UR 1
  have h3not : ∀ j : Fin 7, j ≠ 3 →
      (33688088 : ℕ).testBit ((min (3 : Fin 7) j).val * 7 + (max (3 : Fin 7) j).val) = false →
      ¬ C.Adj v (eFun j) := by
    intro j hj hbit
    fin_cases j
    · exact absurd (by simpa [min_eq_right, max_eq_left] using hbit) (by rw [mask_bit_3]; decide)
    · exact fun h => huv_no h.symm
    · exact absurd (by simpa [min_eq_right, max_eq_left] using hbit) (by rw [mask_bit_17]; decide)
    · exact absurd rfl hj
    · exact absurd (by simpa [min_eq_left, max_eq_right] using hbit) (by rw [mask_bit_25]; decide)
    · exact hv_not_UR 0
    · exact hv_not_UR 1
  refine ⟨⟨eFun, heInj⟩, ?_⟩
  intro i j hij hbit
  by_cases hi1 : i = 1
  · subst hi1; exact h1not j hij.symm hbit
  · by_cases hj1 : j = 1
    · subst hj1; rw [min_comm, max_comm] at hbit; exact fun h => h1not i hij hbit h.symm
    · by_cases hi3 : i = 3
      · subst hi3; exact h3not j hij.symm hbit
      · by_cases hj3 : j = 3
        · subst hj3; rw [min_comm, max_comm] at hbit; exact fun h => h3not i hij hbit h.symm
        · exact hIind _ (hmemI i hi1 hi3) _ (hmemI j hj1 hj3)

private theorem embed_B1 {C : SimpleGraph (Fin 13)} {I A1 A2 : Finset (Fin 13)} {u v : Fin 13}
    (hIcard : I.card = 5) (hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
    (huv_ne : u ≠ v) (huI : u ∉ I) (hvI : v ∉ I)
    (hA1sub : A1 ⊆ I) (hA2sub : A2 ⊆ I) (hdisj : Disjoint A1 A2)
    (hA1card : A1.card = 1) (hA2card : A2.card = 2)
    (huN : I.filter (C.Adj u) ⊆ A1) (hvN : I.filter (C.Adj v) ⊆ A2) :
    ∃ e : Fin 7 ↪ Fin 13, ∀ i j, i ≠ j →
      (33688088 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j) := by
  set AR : Finset (Fin 13) := I \ (A1 ∪ A2)
  have hARcard : AR.card = 2 := by
    rw [card_sdiff_of_subset (union_subset hA1sub hA2sub), card_union_of_disjoint hdisj,
      hIcard, hA1card, hA2card]
  let f1 : Fin 1 ↪ Fin 13 := (A1.orderEmbOfFin hA1card).toEmbedding
  let f2 : Fin 2 ↪ Fin 13 := (A2.orderEmbOfFin hA2card).toEmbedding
  let fR : Fin 2 ↪ Fin 13 := (AR.orderEmbOfFin hARcard).toEmbedding
  have hf1_mem : ∀ k, f1 k ∈ A1 := fun k => orderEmbOfFin_mem A1 hA1card k
  have hf2_mem : ∀ k, f2 k ∈ A2 := fun k => orderEmbOfFin_mem A2 hA2card k
  have hfR_mem : ∀ k, fR k ∈ AR := fun k => orderEmbOfFin_mem AR hARcard k
  have hf1_I : ∀ k, f1 k ∈ I := fun k => hA1sub (hf1_mem k)
  have hf2_I : ∀ k, f2 k ∈ I := fun k => hA2sub (hf2_mem k)
  have hfR_I : ∀ k, fR k ∈ I := fun k => sdiff_subset (hfR_mem k)
  have h12 : ∀ a b, f1 a ≠ f2 b := fun a b h =>
    Finset.disjoint_left.mp hdisj (hf1_mem a) (h ▸ hf2_mem b)
  have h1R : ∀ a b, f1 a ≠ fR b := fun a b h =>
    (mem_sdiff.mp (hfR_mem b)).2 (mem_union_left _ (h ▸ hf1_mem a))
  have h2R : ∀ a b, f2 a ≠ fR b := fun a b h =>
    (mem_sdiff.mp (hfR_mem b)).2 (mem_union_right _ (h ▸ hf2_mem a))
  have hu_not_A2 : ∀ k, ¬ C.Adj u (f2 k) := fun k hadj =>
    Finset.disjoint_left.mp hdisj (huN (mem_filter.mpr ⟨hf2_I k, hadj⟩)) (hf2_mem k)
  have hu_not_AR : ∀ k, ¬ C.Adj u (fR k) := fun k hadj =>
    (mem_sdiff.mp (hfR_mem k)).2 (mem_union_left _ (huN (mem_filter.mpr ⟨hfR_I k, hadj⟩)))
  have hv_not_A1 : ∀ k, ¬ C.Adj v (f1 k) := fun k hadj =>
    Finset.disjoint_left.mp hdisj (hf1_mem k) (hvN (mem_filter.mpr ⟨hf1_I k, hadj⟩))
  have hv_not_AR : ∀ k, ¬ C.Adj v (fR k) := fun k hadj =>
    (mem_sdiff.mp (hfR_mem k)).2 (mem_union_right _ (hvN (mem_filter.mpr ⟨hfR_I k, hadj⟩)))
  let eFun : Fin 7 → Fin 13 := vec7 (f2 0) (f2 1) (f1 0) u v (fR 0) (fR 1)
  have heInj : Function.Injective eFun :=
    vec7_inj
      (f2.injective.ne (by decide)) (h12 0 0).symm (fun h => huI (h ▸ hf2_I 0))
      (fun h => hvI (h ▸ hf2_I 0)) (h2R 0 0) (h2R 0 1)
      (h12 0 1).symm (fun h => huI (h ▸ hf2_I 1)) (fun h => hvI (h ▸ hf2_I 1))
      (h2R 1 0) (h2R 1 1)
      (fun h => huI (h ▸ hf1_I 0)) (fun h => hvI (h ▸ hf1_I 0)) (h1R 0 0) (h1R 0 1)
      huv_ne (fun h => huI (h.symm ▸ hfR_I 0)) (fun h => huI (h.symm ▸ hfR_I 1))
      (fun h => hvI (h.symm ▸ hfR_I 0)) (fun h => hvI (h.symm ▸ hfR_I 1))
      (fR.injective.ne (by decide))
  have hmemI : ∀ i : Fin 7, i ≠ 3 → i ≠ 4 → eFun i ∈ I := by
    intro i h3 h4
    fin_cases i
    · exact hf2_I 0
    · exact hf2_I 1
    · exact hf1_I 0
    · exact absurd rfl h3
    · exact absurd rfl h4
    · exact hfR_I 0
    · exact hfR_I 1
  have h3not : ∀ j : Fin 7, j ≠ 3 →
      (33688088 : ℕ).testBit ((min (3 : Fin 7) j).val * 7 + (max (3 : Fin 7) j).val) = false →
      ¬ C.Adj u (eFun j) := by
    intro j hj hbit
    fin_cases j
    · exact absurd (by simpa [min_eq_right, max_eq_left] using hbit) (by rw [mask_bit_3]; decide)
    · exact hu_not_A2 1
    · exact absurd (by simpa [min_eq_right, max_eq_left] using hbit) (by rw [mask_bit_17]; decide)
    · exact absurd rfl hj
    · exact absurd (by simpa [min_eq_left, max_eq_right] using hbit) (by rw [mask_bit_25]; decide)
    · exact hu_not_AR 0
    · exact hu_not_AR 1
  have h4not : ∀ j : Fin 7, j ≠ 4 →
      (33688088 : ℕ).testBit ((min (4 : Fin 7) j).val * 7 + (max (4 : Fin 7) j).val) = false →
      ¬ C.Adj v (eFun j) := by
    intro j hj hbit
    fin_cases j
    · exact absurd (by simpa [min_eq_right, max_eq_left] using hbit) (by rw [mask_bit_4]; decide)
    · exact absurd (by simpa [min_eq_right, max_eq_left] using hbit) (by rw [mask_bit_11]; decide)
    · exact hv_not_A1 0
    · exact absurd (by simpa [min_eq_right, max_eq_left] using hbit) (by rw [mask_bit_25]; decide)
    · exact absurd rfl hj
    · exact hv_not_AR 0
    · exact hv_not_AR 1
  refine ⟨⟨eFun, heInj⟩, ?_⟩
  intro i j hij hbit
  by_cases hi3 : i = 3
  · subst hi3; exact h3not j hij.symm hbit
  · by_cases hj3 : j = 3
    · subst hj3; rw [min_comm, max_comm] at hbit; exact fun h => h3not i hij hbit h.symm
    · by_cases hi4 : i = 4
      · subst hi4; exact h4not j hij.symm hbit
      · by_cases hj4 : j = 4
        · subst hj4; rw [min_comm, max_comm] at hbit; exact fun h => h4not i hij hbit h.symm
        · exact hIind _ (hmemI i hi3 hi4) _ (hmemI j hj3 hj4)

theorem OMA.solution :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1.H3 := by
  intro C ht l hl hno6
  set I : Finset (Fin 13) := univ.image l
  have hIcard : I.card = 5 := by
    rw [card_image_of_injective _ l.injective, card_univ, Fintype.card_fin]
  have hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y := by
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    by_cases hij : i = j
    · subst hij; exact C.loopless.irrefl _
    · exact hl i j hij
  set R : Finset (Fin 13) := univ \ I
  have hRcard : R.card = 8 := by
    rw [card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin, hIcard]
  set H : Finset (Fin 13) := R.filter (fun u => 3 ≤ (I.filter (C.Adj u)).card)
  have hHind : ∀ u ∈ H, ∀ v ∈ H, ¬ C.Adj u v := by
    intro u hu v hv huv
    have hdu := (mem_filter.mp hu).2
    have hdv := (mem_filter.mp hv).2
    have hdisj : Disjoint (I.filter (C.Adj u)) (I.filter (C.Adj v)) := by
      rw [Finset.disjoint_left]
      intro z hzu hzv
      exact not_adj_common_nbr ht huv (mem_filter.mp hzu).2 (mem_filter.mp hzv).2
    have hle : (I.filter (C.Adj u)).card + (I.filter (C.Adj v)).card ≤ I.card := by
      rw [← card_union_of_disjoint hdisj]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    omega
  have hHle : H.card ≤ 5 := by
    by_contra hbig
    push Not at hbig
    obtain ⟨S, hSH, hScard⟩ := exists_subset_card_eq (show 6 ≤ H.card by omega)
    let g : Fin 6 ↪ Fin 13 := (S.orderEmbOfFin hScard).toEmbedding
    exact hno6 ⟨g, fun i j _ =>
      hHind (g i) (hSH (orderEmbOfFin_mem S hScard i)) (g j) (hSH (orderEmbOfFin_mem S hScard j))⟩
  have hHR : H ⊆ R := filter_subset _ _
  set L : Finset (Fin 13) := R \ H
  have hLcard : 3 ≤ L.card := by
    rw [card_sdiff_of_subset hHR, hRcard]
    omega
  have hLdeg : ∀ u ∈ L, (I.filter (C.Adj u)).card ≤ 2 := by
    intro u hu
    have huR : u ∈ R := sdiff_subset hu
    have huH : u ∉ H := (mem_sdiff.mp hu).2
    by_contra hgt
    push Not at hgt
    exact huH (mem_filter.mpr ⟨huR, hgt⟩)
  by_cases h1 : ∃ u ∈ L, (I.filter (C.Adj u)).card ≤ 1
  · obtain ⟨u, huL, hdu⟩ := h1
    have hLe : 1 ≤ (L.erase u).card := by
      rw [card_erase_of_mem huL]
      omega
    obtain ⟨v, hvLe⟩ := card_pos.mp hLe
    have hvu : v ≠ u := (mem_erase.mp hvLe).1
    have hvL : v ∈ L := mem_of_mem_erase hvLe
    have hdv : (I.filter (C.Adj v)).card ≤ 2 := hLdeg v hvL
    have huI : u ∉ I := (mem_sdiff.mp (sdiff_subset huL)).2
    have hvI : v ∉ I := (mem_sdiff.mp (sdiff_subset hvL)).2
    set Nu := I.filter (C.Adj u)
    set Nv := I.filter (C.Adj v)
    by_cases hdisj : Disjoint Nu Nv
    · have hNu_sub : Nu ⊆ I \ Nv := by
        intro z hz
        exact mem_sdiff.mpr ⟨(mem_filter.mp hz).1, Finset.disjoint_left.mp hdisj hz⟩
      have hNvI : Nv ⊆ I := filter_subset _ _
      have hIv_card : 1 ≤ (I \ Nv).card := by
        rw [card_sdiff_of_subset hNvI, hIcard]
        omega
      obtain ⟨A1, hNuA1, hA1sub, hA1card⟩ := extend_subset hNu_sub hdu hIv_card
      have hdisj_A1Nv : Disjoint A1 Nv := disjoint_sdiff_self_left.mono_left hA1sub
      have hNv_sub : Nv ⊆ I \ A1 := by
        intro z hz
        exact mem_sdiff.mpr ⟨(mem_filter.mp hz).1, Finset.disjoint_right.mp hdisj_A1Nv hz⟩
      have hIA1_card : 2 ≤ (I \ A1).card := by
        rw [card_sdiff_of_subset (hA1sub.trans sdiff_subset), hIcard, hA1card]
        omega
      obtain ⟨A2, hNvA2, hA2sub, hA2card⟩ := extend_subset hNv_sub hdv hIA1_card
      exact embed_B1 hIcard hIind hvu.symm huI hvI (hA1sub.trans sdiff_subset)
        (hA2sub.trans sdiff_subset) (disjoint_sdiff.mono_right hA2sub) hA1card hA2card hNuA1 hNvA2
    · obtain ⟨z, hzu, hzv⟩ := not_disjoint_iff.mp hdisj
      have huv_no : ¬ C.Adj u v := fun huv =>
        not_adj_common_nbr ht huv (mem_filter.mp hzu).2 (mem_filter.mp hzv).2
      have hU_card : (Nu ∪ Nv).card ≤ 2 := by
        have hcap : 1 ≤ (Nu ∩ Nv).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzu, hzv⟩⟩
        have hci := card_union_add_card_inter Nu Nv
        omega
      obtain ⟨U2, hsubU2, hU2I, hU2card⟩ := extend_subset (k := 2)
        (union_subset (filter_subset _ _) (filter_subset _ _)) hU_card (by omega)
      obtain ⟨U3, hU2U3, hU3I, hU3card⟩ := extend_subset (k := 3) hU2I (by omega) (by omega)
      exact embed_B2 hIcard hIind hvu.symm huI hvI huv_no hU2U3 hU3I hU2card hU3card
        (subset_union_left.trans hsubU2) (subset_union_right.trans (hsubU2.trans hU2U3))
  · push Not at h1
    have hL2 : ∀ u ∈ L, (I.filter (C.Adj u)).card = 2 := fun u hu => by
      have := hLdeg u hu
      have := h1 u hu
      omega
    obtain ⟨T, hTL, hTcard⟩ := exists_subset_card_eq hLcard
    let fT : Fin 3 ↪ Fin 13 := (T.orderEmbOfFin hTcard).toEmbedding
    set u0 := fT 0; set u1 := fT 1; set u2 := fT 2
    have hu0L : u0 ∈ L := hTL (orderEmbOfFin_mem T hTcard 0)
    have hu1L : u1 ∈ L := hTL (orderEmbOfFin_mem T hTcard 1)
    have hu2L : u2 ∈ L := hTL (orderEmbOfFin_mem T hTcard 2)
    have h01 : u0 ≠ u1 := fT.injective.ne (by decide)
    have h02 : u0 ≠ u2 := fT.injective.ne (by decide)
    have h12 : u1 ≠ u2 := fT.injective.ne (by decide)
    have hex_pair : ∃ u ∈ L, ∃ v ∈ L, u ≠ v ∧
        ¬ Disjoint (I.filter (C.Adj u)) (I.filter (C.Adj v)) := by
      by_contra hall
      push Not at hall
      have hd01 := hall u0 hu0L u1 hu1L h01
      have hd02 := hall u0 hu0L u2 hu2L h02
      have hd12 := hall u1 hu1L u2 hu2L h12
      set N0 := I.filter (C.Adj u0)
      set N1 := I.filter (C.Adj u1)
      set N2 := I.filter (C.Adj u2)
      have hcard6 : (N0 ∪ N1 ∪ N2).card = 6 := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd02, hd12⟩),
          card_union_of_disjoint hd01, hL2 u0 hu0L, hL2 u1 hu1L, hL2 u2 hu2L]
      have hle5 : (N0 ∪ N1 ∪ N2).card ≤ 5 := by
        rw [← hIcard]
        exact card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
          (filter_subset _ _))
      omega
    obtain ⟨u, huL, v, hvL, huv_ne, hnd⟩ := hex_pair
    obtain ⟨z, hzu, hzv⟩ := not_disjoint_iff.mp hnd
    have huv_no : ¬ C.Adj u v := fun huv =>
      not_adj_common_nbr ht huv (mem_filter.mp hzu).2 (mem_filter.mp hzv).2
    set Nu := I.filter (C.Adj u)
    set Nv := I.filter (C.Adj v)
    have hNu2 : Nu.card = 2 := hL2 u huL
    have hNv2 : Nv.card = 2 := hL2 v hvL
    have hU_card : (Nu ∪ Nv).card ≤ 3 := by
      have hcap : 1 ≤ (Nu ∩ Nv).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzu, hzv⟩⟩
      have hci := card_union_add_card_inter Nu Nv
      omega
    obtain ⟨U3, hsubU3, hU3I, hU3card⟩ := extend_subset (k := 3)
      (union_subset (filter_subset _ _) (filter_subset _ _)) hU_card (by omega)
    have huI : u ∉ I := (mem_sdiff.mp (sdiff_subset huL)).2
    have hvI : v ∉ I := (mem_sdiff.mp (sdiff_subset hvL)).2
    exact embed_B2 hIcard hIind huv_ne huI hvI huv_no (subset_union_left.trans hsubU3)
      hU3I (hL2 u huL) hU3card subset_rfl (subset_union_right.trans hsubU3)
