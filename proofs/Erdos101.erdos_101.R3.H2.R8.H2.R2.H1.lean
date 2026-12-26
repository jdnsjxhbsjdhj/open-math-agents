import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8_H2_R2

open EuclideanGeometry Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R8

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R2.H1 := by
  classical
  intro T B L p w cap sub four avoids inj hp hw sep
  let K := univ.image p ∪ univ.image (fun z : Fin 4 × Fin 4 => w z.1 z.2)
  have pk (i) : p i ∈ K := mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  have wk (i j) : w i j ∈ K :=
    mem_union_right _ (mem_image.mpr ⟨(i,j), mem_univ _, rfl⟩)
  have kt : K ⊆ T := by
    apply union_subset
    · exact image_subset_iff.mpr fun i _ => (mem_sdiff.mp (hp i).1).1
    · exact image_subset_iff.mpr fun z _ => sub ((hw z.1).1 z.2)
  have ksize : K.card ≤ 20 := calc
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add card_image_le card_image_le
    _ = 20 := by decide
  have neq (i j) : p i ≠ w i j := fun h => avoids _ ((hw i).1 j) (h ▸ (hp i).2)
  let pts (i a b : Fin 4) : Finset ℝ² := {p i, w i a, w i b}
  let extra (i a b : Fin 4) := T.filter (fun x => x ∈ line[ℝ, w i a, w i b]) \ pts i a b
  have inside {X : Finset ℝ²} (lo : K ⊆ X) (i a b : Fin 4)
      (pa : p i ∈ line[ℝ, w i a, w i b]) :
      pts i a b ⊆ X.filter (fun x => x ∈ line[ℝ, w i a, w i b]) := by
    simp only [pts, insert_subset_iff, singleton_subset_iff, mem_filter]
    exact ⟨⟨lo (pk i), pa⟩, ⟨lo (wk i a), left_mem_affineSpan_pair _ _ _⟩,
      lo (wk i b), right_mem_affineSpan_pair _ _ _⟩
  have localCert (i a b c d : Fin 4)
      (roles : ∀ j : Fin 4, j = a ∨ j = b ∨ j = c ∨ j = d)
      (ab : w i a ≠ w i b)
      (diff : line[ℝ, w i a, w i b] ≠ line[ℝ, w i c, w i d])
      (pa : p i ∈ line[ℝ, w i a, w i b]) (pc : p i ∈ line[ℝ, w i c, w i d]) :
      Disjoint K (extra i a b) ∧ (extra i a b).card ≤ 1 := by
    constructor
    · apply disjoint_left.mpr
      intro x hk he
      obtain ⟨hf, hout⟩ := mem_sdiff.mp he
      have hx := (mem_filter.mp hf).2
      rcases mem_union.mp hk with h | h
      · obtain ⟨k, _, rfl⟩ := mem_image.mp h
        have ne : p i ≠ p k := fun e => hout (by simp [pts, e])
        have hline := line_through four (hp i).2 (hp k).2 ne
        have e := affineSpan_pair_eq_of_mem_of_mem_of_ne pa hx ne
        exact avoids _ ((hw i).1 a) (hline ▸ e.symm ▸ left_mem_affineSpan_pair ℝ (w i a) (w i b))
      · obtain ⟨⟨k,j⟩, _, rfl⟩ := mem_image.mp h
        by_cases eq : i = k
        · subst k
          have other (hy : w i j ∈ line[ℝ, w i c, w i d]) : False :=
            diff ((affineSpan_pair_eq_of_mem_of_mem_of_ne pa hx (neq i j)).symm.trans
              (affineSpan_pair_eq_of_mem_of_mem_of_ne pc hy (neq i j)))
          rcases roles j with rfl | rfl | rfl | rfl
          · exact hout (by simp [pts])
          · exact hout (by simp [pts])
          · exact other (left_mem_affineSpan_pair _ _ _)
          · exact other (right_mem_affineSpan_pair _ _ _)
        · exact sep i k eq a b j ab hx
    · have hthree : (pts i a b).card = 3 := by simp [pts, neq, ab]
      have ht := line_cap_four cap (w i a) (w i b)
      dsimp only [extra]
      rw [card_sdiff_of_subset (inside kt i a b pa), hthree]
      omega
  let E (i : Fin 4) := extra i 0 1 ∪ extra i 2 3
  let D := univ.biUnion E
  have cert (i) := And.intro
    (localCert i 0 1 2 3 (by decide) (hw i).2.1 (hw i).2.2.2.1
      (hw i).2.2.2.2.1 (hw i).2.2.2.2.2)
    (localCert i 2 3 0 1 (by decide) (hw i).2.2.1 (hw i).2.2.2.1.symm
      (hw i).2.2.2.2.2 (hw i).2.2.2.2.1)
  refine ⟨K, kt, D, ?_, ?_, ksize, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    rcases mem_union.mp hi with h | h <;> exact (mem_filter.mp (mem_sdiff.mp h).1).1
  · apply disjoint_left.mpr
    intro x hk hd
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hd
    exact disjoint_left.mp (disjoint_union_right.mpr ⟨(cert i).1.1, (cert i).2.1⟩) hk hi
  · calc
      D.card ≤ ∑ i : Fin 4, (E i).card := card_biUnion_le
      _ ≤ ∑ _i : Fin 4, 2 := sum_le_sum fun i _ =>
        (card_union_le _ _).trans (Nat.add_le_add (cert i).1.2 (cert i).2.2)
      _ = 8 := by decide
  · intro X lo hi i
    have clean (a b : Fin 4) (pa : p i ∈ line[ℝ, w i a, w i b])
        (incl : extra i a b ⊆ E i) :
        X.filter (fun x => x ∈ line[ℝ, w i a, w i b]) = pts i a b := by
      refine Subset.antisymm ?_ (inside lo i a b pa)
      intro x hx
      obtain ⟨hX, hl⟩ := mem_filter.mp hx
      obtain ⟨ht, hn⟩ := mem_sdiff.mp (hi hX)
      by_contra h
      exact hn (mem_biUnion.mpr ⟨i, mem_univ _, incl (mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨ht, hl⟩, h⟩)⟩)
    exact ⟨lo (pk i), fun j => lo (wk i j),
      clean 0 1 (hw i).2.2.2.2.1 subset_union_left,
      clean 2 3 (hw i).2.2.2.2.2 subset_union_right⟩
