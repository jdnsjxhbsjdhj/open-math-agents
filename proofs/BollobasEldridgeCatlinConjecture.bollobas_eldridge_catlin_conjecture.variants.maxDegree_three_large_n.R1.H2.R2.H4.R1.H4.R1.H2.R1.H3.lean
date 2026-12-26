import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1

/-! Incidence moments and Cauchy–Schwarz give the required candidate set expansion. -/

-- Credit: @bigdegenenergy

open OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1
open scoped BigOperators

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H3

private def HallReady {α : Type} [DecidableEq α]
    (X Y : Finset α) (k : ℕ) (A : α → Finset α) : Prop :=
  X.card = Y.card ∧
  (∀ x ∈ X, A x ⊆ Y ∧ k ≤ (A x).card) ∧
  (∀ y ∈ Y, k ≤ (X.filter fun x => y ∈ A x).card) ∧
  (∀ S ⊆ X, k ≤ S.card → Y.card - k ≤ (S.biUnion A).card)

private def candidateMass {α : Type} (S : Finset α) (A : α → Finset α) : ℕ :=
  ∑ x ∈ S, (A x).card

private def codegreeMass {α : Type} [DecidableEq α] (S : Finset α) (A : α → Finset α) : ℕ :=
  ∑ x ∈ S, ∑ z ∈ S, (A x ∩ A z).card

private def MomentReady {α : Type} [DecidableEq α]
    (X W Y : Finset α) (k : ℕ) (A : α → Finset α) : Prop :=
  X.card = Y.card ∧ Y ⊆ W ∧
  (∀ x ∈ X, A x ⊆ W ∧ k ≤ (A x ∩ Y).card) ∧
  (∀ y ∈ Y, k ≤ (X.filter fun x => y ∈ A x).card) ∧
  (∀ S ⊆ X, k ≤ S.card → k < Y.card →
    0 < codegreeMass S A ∧ (W.card - k) * codegreeMass S A ≤ candidateMass S A ^ 2)

private theorem incidence_moments {α : Type} [DecidableEq α] (S : Finset α)
    (A : α → Finset α) (U : Finset α) (hA : ∀ x ∈ S, A x ⊆ U) :
    (∑ y ∈ U, (S.filter fun x => y ∈ A x).card) = candidateMass S A ∧
    (∑ y ∈ U, (S.filter fun x => y ∈ A x).card ^ 2) = codegreeMass S A := by
  let b (x y : α) : ℕ := if y ∈ A x then 1 else 0
  have hb (y : α) : (S.filter fun x => y ∈ A x).card = ∑ x ∈ S, b x y := by
    simp [b]
  constructor
  · simp only [hb, candidateMass]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x hx => (Finset.card_eq_sum_ite (hA x hx)).symm
  · simp only [hb, codegreeMass, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.card_eq_sum_ite (Finset.inter_subset_left.trans (hA x hx))]
    exact Finset.sum_congr rfl fun y _ => by
      by_cases hxy : y ∈ A x <;> by_cases hzy : y ∈ A z <;> simp [b, hxy, hzy]

private theorem moments_to_hall :
    ∀ (α : Type) [DecidableEq α] (X W Y : Finset α) (k : ℕ) (A : α → Finset α),
      MomentReady X W Y k A → HallReady X Y k (fun x => A x ∩ Y) := by
  intro α _ X W Y k A h
  obtain ⟨hbal, hYW, hleft, hright, hmom⟩ := h
  refine ⟨hbal, fun x hx => ⟨Finset.inter_subset_right, (hleft x hx).2⟩, ?_, ?_⟩
  · intro y hy
    simpa only [Finset.mem_inter, hy, and_true] using hright y hy
  · intro S hS hkS
    by_cases hkY : k < Y.card
    · obtain ⟨hpos, hmass⟩ := hmom S hS hkS hkY
      let U := S.biUnion A
      have hU (x : α) (hx : x ∈ S) : A x ⊆ U :=
        fun y hy => Finset.mem_biUnion.mpr ⟨x, hx, hy⟩
      have hUW : U ⊆ W := by
        intro y hy
        obtain ⟨x, hx, hay⟩ := Finset.mem_biUnion.mp hy
        exact (hleft x (hS hx)).1 hay
      obtain ⟨hfirst, hsecond⟩ := incidence_moments S A U hU
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℕ))
        (fun y => (S.filter fun x => y ∈ A x).card)
      simp only [one_mul, one_pow, Finset.sum_const, smul_eq_mul, mul_one, hfirst, hsecond] at hCS
      have hcard := Nat.le_of_mul_le_mul_right (hmass.trans hCS) hpos
      have huncovered : (Y \ U).card ≤ k := by
        have hsub : Y \ U ⊆ W \ U := by
          intro x hx
          obtain ⟨hy, hu⟩ := Finset.mem_sdiff.mp hx
          exact Finset.mem_sdiff.mpr ⟨hYW hy, hu⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset hUW] at hle
        omega
      have hEq : S.biUnion (fun x => A x ∩ Y) = Y ∩ U := by
        ext y
        simp only [U, Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · rintro ⟨x, hx, hA, hY⟩
          exact ⟨hY, x, hx, hA⟩
        · rintro ⟨hY, x, hx, hA⟩
          exact ⟨x, hx, hA, hY⟩
      rw [hEq]
      have hsum := Finset.card_sdiff_add_card_inter Y U
      omega
    · omega

end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1.H3 :=
  OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H3.moments_to_hall
