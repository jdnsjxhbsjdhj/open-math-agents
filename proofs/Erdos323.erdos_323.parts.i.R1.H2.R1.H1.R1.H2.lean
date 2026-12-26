import OMAReductions.R_Erdos323_erdos_323_parts_i_R1_H2_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_i_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos323_erdos_323_parts_i_R1_H2_R1_H1_R1.H2
  intro box collisions disjointCount k s m
  let positions := (univ : Finset (Fin (s+1)))
  let codes := ((positions ×ˢ positions) ×ˢ Icc 1 m) ×ˢ collisions k s m
  let restore (i : Fin (s+1)) (a : ℕ) (v : Fin s → ℕ) : Fin (s+1) → ℕ :=
    Fin.insertNth (α := fun _ => ℕ) i a v
  let covered := codes.image fun c =>
    (restore c.1.1.1 c.1.2 c.2.1, restore c.1.1.2 c.1.2 c.2.2)
  let separate := (collisions k (s+1) m).filter fun p => ∀ i j, p.1 i ≠ p.2 j
  have sub : collisions k (s+1) m ⊆ separate ∪ covered := by
    rintro ⟨x, y⟩ hp
    by_cases h : ∀ i j, x i ≠ y j
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, h⟩)
    push Not at h
    obtain ⟨i, j, e⟩ := h
    obtain ⟨hb, he⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hb
    apply mem_union_right
    refine mem_image.mpr ⟨(((i,j), x i), (i.removeNth x, j.removeNth y)), ?_, ?_⟩
    · refine mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
        Fintype.mem_piFinset.mp hx i⟩, mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩⟩
      · exact Fintype.mem_piFinset.mpr fun t => Fintype.mem_piFinset.mp hx (i.succAbove t)
      · exact Fintype.mem_piFinset.mpr fun t => Fintype.mem_piFinset.mp hy (j.succAbove t)
      · change ∑ t, x t ^ k = ∑ t, y t ^ k at he
        rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove (fun t => y t ^ k) j, e] at he
        exact Nat.add_left_cancel he
    · apply Prod.ext
      · exact Fin.insertNth_self_removeNth i x
      · change restore j (x i) (j.removeNth y) = y
        rw [e]
        exact Fin.insertNth_self_removeNth j y
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact card_image_le.trans_eq (by simp [codes, positions, sq])
