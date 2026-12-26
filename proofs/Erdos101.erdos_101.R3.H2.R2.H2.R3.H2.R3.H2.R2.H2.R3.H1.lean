import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2_H2_R3

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R2.H2.R3
-- Credit: @ProprietorIvan
-- H1 := ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),     (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →     4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (2 : ℝ) * p 0 = q 1 - (2 : ℝ) * q 0)).card ≤ S.card ∧     4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-2 : ℝ) * p 0 = q 1 - (-2 : ℝ) * q 0)).card ≤ S.card

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2_H2_R3.H1 := by
  intro S A hA
  have hcard : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = ↑L ∩ ↑S := by
      ext x
      simp [and_comm]
    rw [← Set.ncard_coe_finset, hset]
    exact (hA L hL).2
  have hline : ∀ L ∈ A, ∀ p q : ℝ², p ∈ L → q ∈ L → p ≠ q → line[ℝ, p, q] = L := by
    intro L hL p q hp hq hpq
    obtain ⟨a, _, b, _, _, rfl⟩ := (hA L hL).1
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq
  have hext : ∀ a b : ℝ², a 0 = b 0 → a 1 = b 1 → a = b := by
    intro a b h0 h1
    ext i
    fin_cases i <;> assumption
  have aux : ∀ (m : ℝ) (B : Finset (AffineSubspace ℝ ℝ²)), B ⊆ A →
      (∀ L ∈ B, ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - m * p 0 = q 1 - m * q 0) →
      4 * B.card ≤ S.card := by
    intro m B hBA hB
    obtain ⟨v, hv0c, hv1c⟩ : ∃ v : ℝ², v 0 = 1 ∧ v 1 = m := ⟨!₂[1, m], by simp, by simp⟩
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv0c
    have htrans : ∀ L ∈ B, ∀ x : ℝ², x ∈ L → v +ᵥ x ∈ L := by
      intro L hL x hx
      obtain ⟨p, _, q, _, hpL, hqL, hpq, hslope⟩ := hB L hL
      have hdir := AffineSubspace.vsub_mem_direction hqL hpL
      have h0 : q 0 - p 0 ≠ 0 := by
        intro h
        have e := sub_eq_zero.mp h
        rw [e] at hslope
        exact hpq (hext p q e.symm (by linarith))
      have hqp : q -ᵥ p = (q 0 - p 0) • v := by
        apply hext
        · simp [hv0c]
        · simp [hv1c]
          linarith
      apply AffineSubspace.vadd_mem_of_mem_direction _ hx
      have h := L.direction.smul_mem (q 0 - p 0)⁻¹ hdir
      rwa [hqp, smul_smul, inv_mul_cancel₀ h0, one_smul] at h
    have hdisj : (B : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
        (fun L => S.filter (fun p => p ∈ L)) := by
      intro L hL M hM hne
      apply disjoint_left.mpr
      intro x hx hy
      have hl := (mem_filter.mp hx).2
      have hm := (mem_filter.mp hy).2
      have hxy : x ≠ v +ᵥ x := by
        intro h
        apply hv0
        exact vadd_right_cancel x (h.symm.trans (zero_vadd _ x).symm)
      exact hne ((hline L (hBA hL) x _ hl (htrans L hL x hl) hxy).symm.trans
        (hline M (hBA hM) x _ hm (htrans M hM x hm) hxy))
    have hsub : B.biUnion (fun L => S.filter (fun p => p ∈ L)) ⊆ S := by
      intro x hx
      obtain ⟨L, _, h⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp h).1
    have h := card_le_card hsub
    rw [card_biUnion hdisj, sum_congr rfl (fun L hL => hcard L (hBA hL)),
      sum_const, smul_eq_mul, mul_comm] at h
    exact h
  exact ⟨aux 2 _ (filter_subset _ _) (fun L hL => (mem_filter.mp hL).2),
    aux (-2) _ (filter_subset _ _) (fun L hL => (mem_filter.mp hL).2)⟩
