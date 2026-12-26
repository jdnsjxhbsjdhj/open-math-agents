import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2
import Mathlib

/-! Pair odd vertices and join each pair through a distinct common neighbor. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2

open Finset SimpleGraph
open scoped Classical

private lemma edge_degree {n : ℕ} {x y : Fin n} (hxy : x ≠ y) (v : Fin n) :
    (edge x y).degree v = (if v = x ∨ v = y then 1 else 0) := by
  by_cases hx : v = x
  · subst v
    have h : (edge x y).neighborFinset x = {y} := by
      ext w
      simp [edge_adj, hxy, eq_comm (a := w)]
      exact fun h => h ▸ hxy
    simp [← card_neighborFinset_eq_degree, h]
  · by_cases hy : v = y
    · subst v
      have h : (edge x y).neighborFinset y = {x} := by
        ext w
        simp [edge_adj, hxy.symm, eq_comm (a := w)]
        exact fun h => h ▸ hxy.symm
      simp [← card_neighborFinset_eq_degree, h]
    · have h : (edge x y).neighborFinset v = ∅ := by
        ext w
        simp [edge_adj, hx, hy]
      simp [← card_neighborFinset_eq_degree, h, hx, hy]

private lemma seed_for {n : ℕ} (hn : 40 ≤ n) (G : SimpleGraph (Fin n))
    (hmin : ∀ v : Fin n, 9 * n ≤ 10 * G.degree v) (A : Finset (Fin n)) (hA : Even A.card) :
    ∃ (B : SimpleGraph (Fin n)) (C : Finset (Fin n)), B ≤ G ∧
      B.edgeFinset.card = A.card ∧ 2 * C.card = A.card ∧
      ∀ v : Fin n, B.degree v = (if v ∈ A then 1 else 0) + (if v ∈ C then 2 else 0) := by
  classical
  induction A using Finset.case_strong_induction_on with
  | h₀ =>
    exact ⟨⊥, ∅, bot_le, by simp, by simp, by simp⟩
  | h₁ x A hx ih =>
    rw [card_insert_of_notMem hx, Nat.even_iff] at hA
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < A.card by omega)
    have hxy : x ≠ y := fun h => hx (h ▸ hy)
    let D := A.erase y
    have hDA : D ⊆ A := erase_subset _ _
    have hDy : y ∉ D := notMem_erase _ _
    have hDx : x ∉ D := fun h => hx (hDA h)
    have hcard : D.card = A.card - 1 := card_erase_of_mem hy
    have hEven : Even D.card := Nat.even_iff.mpr (by omega)
    obtain ⟨B, C, hBG, hBc, hCc, hdeg⟩ := ih D hDA hEven
    have hC : 2 * C.card ≤ n := by
      have h := card_le_univ D
      simpa [← hCc] using h
    let bad := C ∪ (B.neighborFinset x ∪ B.neighborFinset y)
    have hBd (v : Fin n) : B.degree v ≤ 3 := by
      have hb := hdeg v
      split at hb <;> split at hb <;> omega
    have hbad : bad.card ≤ C.card + 6 := by
      have h := card_union_le (s := C) (t := B.neighborFinset x ∪ B.neighborFinset y)
      have hh := card_union_le (s := B.neighborFinset x) (t := B.neighborFinset y)
      simp only [card_neighborFinset_eq_degree] at hh
      have h₁ := hBd x
      have h₂ := hBd y
      change bad.card ≤ _ at h
      omega
    have hroom : bad.card + ∑ u ∈ ({x, y} : Finset (Fin n)), (n - G.degree u) < n := by
      rw [sum_pair hxy]
      have h₁ := hmin x
      have h₂ := hmin y
      omega
    obtain ⟨w, hwb, hw⟩ := fresh_vertex G {x, y} bad hroom
    have hwC : w ∉ C := fun h => hwb (mem_union_left _ h)
    have hwx : G.Adj x w := hw x (by simp)
    have hwy : G.Adj y w := hw y (by simp)
    have hxw : x ≠ w := hwx.ne
    have hyw : y ≠ w := hwy.ne
    have hdx : ¬B.Adj x w := fun h => hwb (mem_union_right _ (mem_union_left _
      ((mem_neighborFinset B x w).mpr h)))
    have hdy : ¬(B ⊔ edge x w).Adj y w := by
      rintro (h | h)
      · exact hwb (mem_union_right _ (mem_union_right _ ((mem_neighborFinset B y w).mpr h)))
      · simp [edge_adj, hxy.symm, hyw] at h
    have hex : edge x w ≤ G := (edge_le_iff (G := G)).mpr (Or.inr hwx)
    have hey : edge y w ≤ G := (edge_le_iff (G := G)).mpr (Or.inr hwy)
    have hdx' : Disjoint B (edge x w) := (disjoint_edge (G := B)).mpr hdx
    have hdy' : Disjoint (B ⊔ edge x w) (edge y w) :=
      (disjoint_edge (G := B ⊔ edge x w)).mpr hdy
    have edge_card (u v : Fin n) (h : u ≠ v) : (edge u v).edgeFinset.card = 1 := by
      simp [edgeFinset, edgeSet_edge_of_ne h]
    refine ⟨B ⊔ edge x w ⊔ edge y w, insert w C, sup_le (sup_le hBG hex) hey, ?_, ?_, ?_⟩
    · calc
        _ = (B ⊔ edge x w).edgeFinset.card + (edge y w).edgeFinset.card := by
          convert edge_count_union hdy' using 1
          exact edge_count_congr rfl
        _ = B.edgeFinset.card + (edge x w).edgeFinset.card + (edge y w).edgeFinset.card := by
          rw [edge_count_union hdx']
        _ = _ := by
          rw [hBc, card_insert_of_notMem hx, edge_card x w hxw, edge_card y w hyw]
          omega
    · rw [card_insert_of_notMem hwC, card_insert_of_notMem hx]
      omega
    · intro v
      rw [degree_union hdy', degree_union hdx',
        hdeg, edge_degree hxw, edge_degree hyw]
      have ha' : (if v ∈ insert x A then 1 else 0 : ℕ) =
          (if v ∈ D then 1 else 0) + (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
        have hAeq : insert x A = insert x (insert y D) := by rw [insert_erase hy]
        rw [hAeq]
        by_cases h₁ : v = x
        · subst v
          simp [hxy, hDx]
        · by_cases h₂ : v = y
          · subst v
            simp [hxy.symm, hDy]
          · simp [h₁, h₂]
      have hc' : (if v ∈ insert w C then 2 else 0 : ℕ) =
          (if v ∈ C then 2 else 0) + (if v = w then 2 else 0) := by
        by_cases h : v = w
        · subst v
          simp [hwC]
        · simp [h]
      rw [ha', hc']
      by_cases h : v = w
      · subst v
        simp [hxw.symm, hyw.symm]
        omega
      · simp [h]
        omega

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2

open Finset SimpleGraph OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2
open scoped Classical

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2.H2 := by
  classical
  intro n hn G hmin
  let A := univ.filter fun v : Fin n => Odd (Gᶜ.degree v)
  have hA : Even A.card := Gᶜ.even_card_odd_degree_vertices
  obtain ⟨B, C, hBG, hcard, _, hdeg⟩ := seed_for hn G hmin A hA
  refine ⟨B, hBG, ?_, ?_, ?_⟩
  · rw [hcard]
    simpa using card_le_univ A
  · intro v
    rw [hdeg]
    split <;> split <;> decide
  · intro v
    rw [degree_compl_difference hBG, hdeg, Nat.even_iff]
    by_cases hv : v ∈ A
    · have hodd : Odd (Gᶜ.degree v) := (mem_filter.mp hv).2
      obtain ⟨b, hb⟩ := hodd
      simp only [hv, if_true]
      split <;> omega
    · have he : Even (Gᶜ.degree v) := by
        by_contra hh
        exact hv (mem_filter.mpr ⟨mem_univ _, Nat.not_even_iff_odd.mp hh⟩)
      have hm := Nat.even_iff.mp he
      simp only [hv, if_false, zero_add]
      split <;> omega
