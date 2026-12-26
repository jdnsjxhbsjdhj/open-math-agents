import OMAReductions.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R2
import Mathlib

-- Four-line packing argument adapted from @DPS0340.
open EuclideanGeometry Finset
open scoped Classical

private lemma line_eq_of_two_pts {S : Finset ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h2 : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p q : ℝ²} (hpq : p ≠ q)
    (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

private lemma card_inter_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hfour : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard := hfour.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_filter, and_comm]
  rw [hset, Set.ncard_coe_finset] at hncard
  exact hncard

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R2.H1 := by
  intro S A hA
  let F := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun p => p ∈ L)).offDiag
  have hF : ∀ L ∈ A, (F L).card = 12 := fun L hL => by
    dsimp only [F]
    rw [offDiag_card _, card_inter_eq_four (hA L hL)]
  have hd : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
    intro L hL M hM hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro pq hp hq
    obtain ⟨a, b, c⟩ := mem_offDiag.mp hp
    obtain ⟨d, e, _⟩ := mem_offDiag.mp hq
    exact hne (line_eq_of_two_pts (hA L hL) (hA M hM) c
      (mem_filter.mp a).2 (mem_filter.mp b).2
      (mem_filter.mp d).2 (mem_filter.mp e).2)
  have hsub : A.biUnion F ⊆ S.offDiag := by
    intro pq hp
    obtain ⟨L, _, hm⟩ := mem_biUnion.mp hp
    obtain ⟨a, b, c⟩ := mem_offDiag.mp hm
    exact mem_offDiag.mpr ⟨(mem_filter.mp a).1, (mem_filter.mp b).1, c⟩
  have h := card_le_card hsub
  rw [card_biUnion hd, sum_congr rfl hF, sum_const, smul_eq_mul, mul_comm,
    offDiag_card] at h
  exact h.trans (Nat.sub_le _ _)
