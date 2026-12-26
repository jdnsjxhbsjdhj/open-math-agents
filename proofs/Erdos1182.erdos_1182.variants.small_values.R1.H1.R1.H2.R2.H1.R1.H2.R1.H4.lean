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

theorem OMA.solution :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1.H4 := by
  intro C ht l hl hno7
  set I : Finset (Fin 13) := univ.image l
  have hIcard : I.card = 6 := by
    rw [card_image_of_injective _ l.injective, card_univ, Fintype.card_fin]
  have hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y := by
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    by_cases hij : i = j
    · subst hij; exact C.loopless.irrefl _
    · exact hl i j hij
  set R : Finset (Fin 13) := univ \ I
  have hRcard : R.card = 7 := by
    rw [card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin, hIcard]
  have hRedge : ∃ u ∈ R, ∃ v ∈ R, C.Adj u v := by
    by_contra hno
    push Not at hno
    let g : Fin 7 ↪ Fin 13 := (R.orderEmbOfFin hRcard).toEmbedding
    apply hno7
    refine ⟨g, fun i j _ => hno (g i) (orderEmbOfFin_mem R hRcard i) (g j)
      (orderEmbOfFin_mem R hRcard j)⟩
  obtain ⟨u, huR, v, hvR, huv⟩ := hRedge
  have hdisjN : Disjoint (I.filter (C.Adj u)) (I.filter (C.Adj v)) := by
    rw [Finset.disjoint_left]
    intro z hzu hzv
    exact not_adj_common_nbr ht huv (mem_filter.mp hzu).2 (mem_filter.mp hzv).2
  have hsumN : (I.filter (C.Adj u)).card + (I.filter (C.Adj v)).card ≤ 6 := by
    rw [← card_union_of_disjoint hdisjN, ← hIcard]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hexw : ∃ w ∈ R, (I.filter (C.Adj w)).card ≤ 3 := by
    by_cases hle : (I.filter (C.Adj u)).card ≤ 3
    · exact ⟨u, huR, hle⟩
    · exact ⟨v, hvR, by omega⟩
  obtain ⟨w, hwR, hdw⟩ := hexw
  have hwI : w ∉ I := (mem_sdiff.mp hwR).2
  set A : Finset (Fin 13) := I.filter (C.Adj w)
  have hAI : A ⊆ I := filter_subset _ _
  have hBcard : 3 - A.card ≤ (I \ A).card := by
    rw [card_sdiff_of_subset hAI, hIcard]
    omega
  obtain ⟨D, hDsub, hDcard⟩ := exists_subset_card_eq hBcard
  set A3 : Finset (Fin 13) := A ∪ D
  have hdisjAD : Disjoint A D := disjoint_sdiff.mono_right hDsub
  have hA3sub : A3 ⊆ I := union_subset hAI (hDsub.trans sdiff_subset)
  have hA3card : A3.card = 3 := by
    rw [card_union_of_disjoint hdisjAD, hDcard]
    omega
  set B3 : Finset (Fin 13) := I \ A3
  have hB3sub : B3 ⊆ I := sdiff_subset
  have hB3card : B3.card = 3 := by
    rw [card_sdiff_of_subset hA3sub, hIcard, hA3card]
  have hdisjAB : Disjoint A3 B3 := disjoint_sdiff
  have hB3no : ∀ z ∈ B3, ¬ C.Adj w z := by
    intro z hz hadj
    have hzI : z ∈ I := hB3sub hz
    have hzA : z ∈ A := mem_filter.mpr ⟨hzI, hadj⟩
    exact (mem_sdiff.mp hz).2 (mem_union_left D hzA)
  let fA : Fin 3 ↪ Fin 13 := (A3.orderEmbOfFin hA3card).toEmbedding
  let fB : Fin 3 ↪ Fin 13 := (B3.orderEmbOfFin hB3card).toEmbedding
  have hfA_mem : ∀ k : Fin 3, fA k ∈ A3 := fun k => orderEmbOfFin_mem A3 hA3card k
  have hfB_mem : ∀ k : Fin 3, fB k ∈ B3 := fun k => orderEmbOfFin_mem B3 hB3card k
  have hfA_I : ∀ k : Fin 3, fA k ∈ I := fun k => hA3sub (hfA_mem k)
  have hfB_I : ∀ k : Fin 3, fB k ∈ I := fun k => hB3sub (hfB_mem k)
  have hABne : ∀ a b : Fin 3, fA a ≠ fB b := fun a b h =>
    Finset.disjoint_left.mp hdisjAB (hfA_mem a) (h ▸ hfB_mem b)
  have hAwne : ∀ a : Fin 3, fA a ≠ w := fun a h => hwI (h ▸ hfA_I a)
  have hBwne : ∀ b : Fin 3, fB b ≠ w := fun b h => hwI (h ▸ hfB_I b)
  let eFun : Fin 7 → Fin 13 := vec7 (fA 0) (fB 0) (fA 1) w (fA 2) (fB 1) (fB 2)
  have heInj : Function.Injective eFun :=
    vec7_inj
      (hABne 0 0) (fA.injective.ne (by decide)) (hAwne 0) (fA.injective.ne (by decide))
      (hABne 0 1) (hABne 0 2)
      (hABne 1 0).symm (hBwne 0) (hABne 2 0).symm (fB.injective.ne (by decide))
      (fB.injective.ne (by decide))
      (hAwne 1) (fA.injective.ne (by decide)) (hABne 1 1) (hABne 1 2)
      (hAwne 2).symm (hBwne 1).symm (hBwne 2).symm
      (hABne 2 1) (hABne 2 2)
      (fB.injective.ne (by decide))
  have hnot3 : ∀ i : Fin 7, i ≠ 3 → eFun i ∈ I := by
    intro i hi
    fin_cases i
    · exact hfA_I 0
    · exact hfB_I 0
    · exact hfA_I 1
    · exact absurd rfl hi
    · exact hfA_I 2
    · exact hfB_I 1
    · exact hfB_I 2
  have h3not : ∀ j : Fin 7, j ≠ 3 →
      (33688088 : ℕ).testBit ((min (3 : Fin 7) j).val * 7 + (max (3 : Fin 7) j).val) = false →
      ¬ C.Adj w (eFun j) := by
    intro j hj hbit
    fin_cases j
    · exact absurd (by simpa [min_eq_right, max_eq_left] using hbit) (by rw [mask_bit_3]; decide)
    · exact hB3no _ (hfB_mem 0)
    · exact absurd (by simpa [min_eq_right, max_eq_left] using hbit) (by rw [mask_bit_17]; decide)
    · exact absurd rfl hj
    · exact absurd (by simpa [min_eq_left, max_eq_right] using hbit) (by rw [mask_bit_25]; decide)
    · exact hB3no _ (hfB_mem 1)
    · exact hB3no _ (hfB_mem 2)
  refine ⟨⟨eFun, heInj⟩, ?_⟩
  intro i j hij hbit
  by_cases hi : i = 3
  · subst hi
    exact h3not j hij.symm hbit
  · by_cases hj : j = 3
    · subst hj
      rw [min_comm, max_comm] at hbit
      exact fun hadj => h3not i hij hbit hadj.symm
    · exact hIind _ (hnot3 i hi) _ (hnot3 j hj)
