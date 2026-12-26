import OMAReductions.R_Erdos588_erdos_588_R3_H2_R1
import Mathlib

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos588_erdos_588_R3_H2_R1

lemma line_eq_of_mem {p q a b : ℝ²} (ha : a ∈ line[ℝ, p, q])
    (hb : b ∈ line[ℝ, p, q]) (hab : a ≠ b) : line[ℝ, a, b] = line[ℝ, p, q] := by
  have hc : Collinear ℝ ((line[ℝ, p, q] : AffineSubspace ℝ ℝ²) : Set ℝ²) := by
    rw [collinear_iff_of_mem (p₀ := p) (left_mem_affineSpan_pair ℝ p q)]
    refine ⟨q -ᵥ p, fun x hx => ?_⟩
    have hx' : ∃ r : ℝ, AffineMap.lineMap p q r = x :=
      mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    obtain ⟨r, hr⟩ := hx'
    exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
  have := hc.affineSpan_eq_of_ne ha hb hab
  rw [this]
  exact AffineSubspace.affineSpan_coe _

theorem OMA.solution : OMA.R_Erdos588_erdos_588_R3_H2_R1.H1 := by
  intro k hk T G U clean
  have hsub : linesWithPointsFor k (T : Set ℝ²) ⊆
      (((G.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))) ∪
       ((U.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))) : Finset _) := by
    intro L hL
    by_cases h : 3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card
    · obtain ⟨a, ha, b, hb, hne, hab⟩ := clean L hL h
      exact Finset.mem_coe.2 (Finset.mem_union_left _ (join_mem ha hb hne hab))
    · have hc := four_card hL
      have hs := Finset.card_filter_add_card_filter_not (s := T.filter fun p => p ∈ L)
        (fun p => p ∈ U)
      have h2 : 1 < ((T.filter fun p => p ∈ L).filter (fun p => p ∈ U)).card := by omega
      obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.1 h2
      simp only [Finset.mem_filter] at ha hb
      obtain ⟨⟨p, hp, q, hq, hpq, he⟩, _⟩ := hL
      have haL : a ∈ line[ℝ, p, q] := by rw [he]; exact ha.1.2
      have hbL : b ∈ line[ℝ, p, q] := by rw [he]; exact hb.1.2
      have := line_eq_of_mem haL hbL hne
      rw [he] at this
      exact Finset.mem_coe.2 (Finset.mem_union_right _
        (join_mem ha.2 hb.2 hne this))
  have hfin := (Finset.finite_toSet
    (((G.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))) ∪
       ((U.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²)))))
  calc (linesWithPointsFor k (T : Set ℝ²)).ncard
      ≤ ((((G.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))) ∪
       ((U.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²)))) : Finset _).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub hfin
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add (joins_card G) (joins_card U)
