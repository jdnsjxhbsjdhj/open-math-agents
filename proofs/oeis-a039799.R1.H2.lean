import OMAReductions.R_oeis_a039799_R1
import Mathlib

open Finset OMA.S_oeis_a039799

-- Keep the eight-point check from the original proof. The two ends of
-- the interval use the same check, with the upper end read backwards.
private def edgeSums (x : Finset ℕ) :=
  pairSums x ∩ pairSums (Icc 1 8 \ x) ∩ Icc 3 9

private lemma edge_bound : ∀ x ∈ (Icc 1 8).powerset, (edgeSums x).card ≤ 3 := by
  decide +kernel

private lemma mem_pair {u : Finset ℕ} {t : ℕ} :
    t ∈ pairSums u ↔ ∃ a b, ((a ∈ u ∧ b ∈ u) ∧ a < b) ∧ a + b = t := by
  simp only [pairSums, mem_image, mem_filter, product_eq_sprod, mem_product, Prod.exists]

theorem OMA.solution : OMA.R_oeis_a039799_R1.H2 := by
  rintro n hn m ⟨s, hs, rfl⟩
  let L := s ∩ Icc 1 8
  let R := (Icc 1 8).filter fun i => n + 1 - i ∈ s
  let rev := fun t => 2 * n + 2 - t
  have cover : pairSums s ∩ pairSums (Icc 1 n \ s) ⊆
      edgeSums L ∪ (edgeSums R).image rev ∪ Icc 10 (2 * n - 8) := by
    intro t ht
    simp only [mem_inter, mem_pair, mem_sdiff, mem_Icc] at ht
    obtain ⟨⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩, ⟨c, d, ⟨⟨hc, hd⟩, hcd⟩, he⟩⟩ := ht
    have ha' := mem_Icc.mp (hs ha)
    have hb' := mem_Icc.mp (hs hb)
    rw [mem_union, mem_union]
    by_cases low : a + b ≤ 9
    · refine Or.inl (Or.inl ?_)
      simp only [L, edgeSums, mem_inter, mem_pair, mem_sdiff, mem_Icc]
      exact ⟨⟨⟨a, b, ⟨⟨⟨ha, by omega⟩, ⟨hb, by omega⟩⟩, hab⟩, rfl⟩,
        ⟨c, d, ⟨⟨⟨by omega, fun h => hc.2 h.1⟩, ⟨by omega, fun h => hd.2 h.1⟩⟩, hcd⟩, he⟩⟩,
        by omega⟩
    by_cases mid : a + b ≤ 2 * n - 8
    · exact Or.inr (mem_Icc.mpr (by omega))
    refine Or.inl (Or.inr ?_)
    -- Reflect each summand, reversing the order of each pair.
    refine mem_image.mpr ⟨2 * n + 2 - (a + b), ?_, by dsimp [rev]; omega⟩
    simp only [R, edgeSums, mem_inter, mem_pair, mem_filter, mem_sdiff, mem_Icc]
    have back (i : ℕ) (hi : i ≤ n) : n + 1 - (n + 1 - i) = i := by omega
    refine ⟨⟨⟨n + 1 - b, n + 1 - a, ?_, ?_⟩, ⟨n + 1 - d, n + 1 - c, ?_, ?_⟩⟩, ?_⟩
    all_goals try simp only [back a ha'.2, back b hb'.2, back c hc.1.2, back d hd.1.2,
      ha, hb, hc.2, hd.2, and_true, and_false, not_false_eq_true]
    all_goals omega
  -- The middle interval has 2n - 17 elements. Each end adds at most three.
  have hl := edge_bound L (mem_powerset.mpr inter_subset_right)
  have hr := edge_bound R (mem_powerset.mpr (filter_subset _ _))
  have hi : ((edgeSums R).image rev).card ≤ 3 := card_image_le.trans hr
  apply (card_le_card cover).trans
  apply (card_union_le _ _).trans
  rw [Nat.card_Icc]
  have := card_union_le (edgeSums L) ((edgeSums R).image rev)
  omega
