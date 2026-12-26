import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1

/-! The degree and expansion estimates imply the Hall inequalities for the buffer. -/

-- Credit: @bigdegenenergy

open OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H4

private def HallReady {α : Type} [DecidableEq α]
    (X Y : Finset α) (k : ℕ) (A : α → Finset α) : Prop :=
  X.card = Y.card ∧
  (∀ x ∈ X, A x ⊆ Y ∧ k ≤ (A x).card) ∧
  (∀ y ∈ Y, k ≤ (X.filter fun x => y ∈ A x).card) ∧
  (∀ S ⊆ X, k ≤ S.card → Y.card - k ≤ (S.biUnion A).card)

private theorem hallReady_match {α : Type} [DecidableEq α]
    (X Y : Finset α) (k : ℕ) (A : α → Finset α)
    (hready : HallReady X Y k A) :
    ∃ f : X → α, Function.Injective f ∧ ∀ x : X, f x ∈ A x := by
  obtain ⟨hbal, hleft, hright, hexpand⟩ := hready
  have hall (S : Finset α) (hS : S ⊆ X) : S.card ≤ (S.biUnion A).card := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    by_cases hsmall : S.card ≤ k
    · exact hsmall.trans ((hleft x (hS hx)).2.trans
        (Finset.card_le_card (fun y hy => Finset.mem_biUnion.mpr ⟨x, hx, hy⟩)))
    by_cases hmid : S.card ≤ Y.card - k
    · exact hmid.trans (hexpand S hS (by omega))
    have hyS : Y ⊆ S.biUnion A := by
      intro y hy
      by_contra hnot
      have hsub : X.filter (fun x => y ∈ A x) ⊆ X \ S := by
        intro z hz
        obtain ⟨hzX, hzy⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_sdiff.mpr
          ⟨hzX, fun hzS => hnot (Finset.mem_biUnion.mpr ⟨z, hzS, hzy⟩)⟩
      have hle := (hright y hy).trans (Finset.card_le_card hsub)
      rw [Finset.card_sdiff_of_subset hS] at hle
      have hSX := Finset.card_le_card hS
      omega
    exact (Finset.card_le_card hS).trans (hbal.le.trans (Finset.card_le_card hyS))
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun x : X => A x)).mp
  intro S
  have h := hall (S.image Subtype.val) (by
    intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    exact z.property)
  rwa [Finset.card_image_of_injective S Subtype.val_injective, Finset.image_biUnion] at h

end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H4

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1.H4 := by
  intro α _ X Y k A h
  exact OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H4.hallReady_match X Y k A h
