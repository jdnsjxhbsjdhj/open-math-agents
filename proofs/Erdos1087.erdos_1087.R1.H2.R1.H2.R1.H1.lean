import OMAReductions.R_Erdos1087_erdos_1087_R1_H2_R1_H2_R1

open Erdos1087 Finset
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R1_H2_R1_H2_R1.H1 := by
  intro P
  let T := (P ×ˢ P ×ˢ P).filter fun t =>
    t.2.1 ≠ t.2.2 ∧ dist t.1 t.2.1 = dist t.1 t.2.2
  let E := (P ×ˢ P ×ˢ P ×ˢ P).filter fun t =>
    dist t.1 t.2.1 = dist t.2.2.1 t.2.2.2
  let f : ℝ² × ℝ² × ℝ² × ℝ² → Finset ℝ² :=
    fun t => {t.1, t.2.1, t.2.2.1, t.2.2.2}
  unfold degenerateCount
  refine le_trans (card_le_card (t := ((P ×ˢ T).image f ∪ E.image f)) ?_) ?_
  · intro S hS
    obtain ⟨hs, hr⟩ := mem_filter.mp hS
    obtain ⟨sub, hc⟩ := mem_powersetCard.mp hs
    unfold HasRepeatedDistance at hr
    rw [hc] at hr
    obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := card_eq_four.mp hc
    have ha : a ∈ P := sub (by simp)
    have hb : b ∈ P := sub (by simp)
    have hcp : c ∈ P := sub (by simp)
    have hd : d ∈ P := sub (by simp)
    by_contra hn
    have ne0 : dist a b ≠ dist a c := by
      intro he
      apply hn
      refine mem_union.mpr (Or.inl (mem_image.mpr ⟨(d, a, b, c), ?_, ?_⟩))
      · simp [T, hbc, ha, hb, hcp, hd, he]
      · ext u
        simp [f, or_comm, or_left_comm, or_assoc]
    have ne1 : dist a b ≠ dist a d := by
      intro he
      apply hn
      refine mem_union.mpr (Or.inl (mem_image.mpr ⟨(c, a, b, d), ?_, ?_⟩))
      · simp [T, hbd, ha, hb, hcp, hd, he]
      · ext u
        simp [f, or_comm, or_left_comm, or_assoc]
    have ne2 : dist a b ≠ dist b c := by
      intro he
      apply hn
      rw [dist_comm a b] at he
      refine mem_union.mpr (Or.inl (mem_image.mpr ⟨(d, b, a, c), ?_, ?_⟩))
      · simp [T, hac, ha, hb, hcp, hd, he]
      · ext u
        simp [f, or_comm, or_left_comm, or_assoc]
    have ne3 : dist a b ≠ dist b d := by
      intro he
      apply hn
      rw [dist_comm a b] at he
      refine mem_union.mpr (Or.inl (mem_image.mpr ⟨(c, b, a, d), ?_, ?_⟩))
      · simp [T, had, ha, hb, hcp, hd, he]
      · ext u
        simp [f, or_comm, or_left_comm, or_assoc]
    have ne4 : dist a b ≠ dist c d := by
      intro he
      apply hn
      refine mem_union.mpr (Or.inr (mem_image.mpr ⟨(a, b, c, d), ?_, ?_⟩))
      · simp [E, ha, hb, hcp, hd, he]
      · ext u
        simp [f, or_comm, or_left_comm, or_assoc]
    have ne5 : dist a c ≠ dist a d := by
      intro he
      apply hn
      refine mem_union.mpr (Or.inl (mem_image.mpr ⟨(b, a, c, d), ?_, ?_⟩))
      · simp [T, hcd, ha, hb, hcp, hd, he]
      · ext u
        simp [f, or_comm, or_left_comm, or_assoc]
    have ne6 : dist a c ≠ dist b c := by
      intro he
      apply hn
      rw [dist_comm a c] at he
      rw [dist_comm b c] at he
      refine mem_union.mpr (Or.inl (mem_image.mpr ⟨(d, c, a, b), ?_, ?_⟩))
      · simp [T, hab, ha, hb, hcp, hd, he]
      · ext u
        simp [f, or_comm, or_left_comm, or_assoc]
    have ne7 : dist a c ≠ dist b d := by
      intro he
      apply hn
      refine mem_union.mpr (Or.inr (mem_image.mpr ⟨(a, c, b, d), ?_, ?_⟩))
      · simp [E, ha, hb, hcp, hd, he]
      · ext u
        simp [f, or_comm, or_left_comm, or_assoc]
    have ne8 : dist a c ≠ dist c d := by
      intro he
      apply hn
      rw [dist_comm a c] at he
      refine mem_union.mpr (Or.inl (mem_image.mpr ⟨(b, c, a, d), ?_, ?_⟩))
      · simp [T, had, ha, hb, hcp, hd, he]
      · ext u
        simp [f, or_comm, or_left_comm, or_assoc]
    have ne9 : dist a d ≠ dist b c := by
      intro he
      apply hn
      refine mem_union.mpr (Or.inr (mem_image.mpr ⟨(a, d, b, c), ?_, ?_⟩))
      · simp [E, ha, hb, hcp, hd, he]
      · ext u
        simp [f, or_comm, or_left_comm, or_assoc]
    have ne10 : dist a d ≠ dist b d := by
      intro he
      apply hn
      rw [dist_comm a d] at he
      rw [dist_comm b d] at he
      refine mem_union.mpr (Or.inl (mem_image.mpr ⟨(c, d, a, b), ?_, ?_⟩))
      · simp [T, hab, ha, hb, hcp, hd, he]
      · ext u
        simp [f, or_comm, or_left_comm, or_assoc]
    have ne11 : dist a d ≠ dist c d := by
      intro he
      apply hn
      rw [dist_comm a d] at he
      rw [dist_comm c d] at he
      refine mem_union.mpr (Or.inl (mem_image.mpr ⟨(b, d, a, c), ?_, ?_⟩))
      · simp [T, hac, ha, hb, hcp, hd, he]
      · ext u
        simp [f, or_comm, or_left_comm, or_assoc]
    have ne12 : dist b c ≠ dist b d := by
      intro he
      apply hn
      refine mem_union.mpr (Or.inl (mem_image.mpr ⟨(a, b, c, d), ?_, ?_⟩))
      · simp [T, hcd, ha, hb, hcp, hd, he]
      · ext u
        simp [f, or_comm, or_left_comm, or_assoc]
    have ne13 : dist b c ≠ dist c d := by
      intro he
      apply hn
      rw [dist_comm b c] at he
      refine mem_union.mpr (Or.inl (mem_image.mpr ⟨(a, c, b, d), ?_, ?_⟩))
      · simp [T, hbd, ha, hb, hcp, hd, he]
      · ext u
        simp [f, or_comm, or_left_comm, or_assoc]
    have ne14 : dist b d ≠ dist c d := by
      intro he
      apply hn
      rw [dist_comm b d] at he
      rw [dist_comm c d] at he
      refine mem_union.mpr (Or.inl (mem_image.mpr ⟨(a, d, b, c), ?_, ?_⟩))
      · simp [T, hbc, ha, hb, hcp, hd, he]
      · ext u
        simp [f, or_comm, or_left_comm, or_assoc]
    let D : Finset ℝ := {dist a b, dist a c, dist a d, dist b c, dist b d, dist c d}
    have hD : D ⊆ distanceSet {a,b,c,d} := by
      intro r hrD
      simp only [D, mem_insert, mem_singleton] at hrD
      rcases hrD with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_image.mpr ⟨(a,b), mem_offDiag.mpr ⟨by simp, by simp, hab⟩, rfl⟩
      · exact mem_image.mpr ⟨(a,c), mem_offDiag.mpr ⟨by simp, by simp, hac⟩, rfl⟩
      · exact mem_image.mpr ⟨(a,d), mem_offDiag.mpr ⟨by simp, by simp, had⟩, rfl⟩
      · exact mem_image.mpr ⟨(b,c), mem_offDiag.mpr ⟨by simp, by simp, hbc⟩, rfl⟩
      · exact mem_image.mpr ⟨(b,d), mem_offDiag.mpr ⟨by simp, by simp, hbd⟩, rfl⟩
      · exact mem_image.mpr ⟨(c,d), mem_offDiag.mpr ⟨by simp, by simp, hcd⟩, rfl⟩
    apply (Nat.not_le_of_lt hr)
    refine le_trans ?_ (card_le_card hD)
    unfold D
    rw [card_insert_of_notMem (by simp [ne0, ne1, ne2, ne3, ne4])]
    rw [card_insert_of_notMem (by simp [ne5, ne6, ne7, ne8])]
    rw [card_insert_of_notMem (by simp [ne9, ne10, ne11])]
    rw [card_insert_of_notMem (by simp [ne12, ne13])]
    rw [card_insert_of_notMem (by simp [ne14])]
    rw [card_singleton]
    decide
  · refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    rw [card_product]
