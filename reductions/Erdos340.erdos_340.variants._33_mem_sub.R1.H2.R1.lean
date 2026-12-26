import OMAReductions.R_Erdos340_erdos_340_variants__33_mem_sub_R1

namespace OMA.R_Erdos340_erdos_340_variants__33_mem_sub_R1_H2_R1

open Finset
open scoped Pointwise

/-- Structural properties obtained from the increasing Sidon prefixes. -/
def H1 : Prop :=
  StrictMono greedySidon ∧ IsSidon (Set.range greedySidon)

/-- A finite sumset overlap bound. Both summands may use the entire prefix,
even for selected indices strictly below N. -/
def H2 : Prop :=
  ∃ (N : ℕ) (T : Finset ℕ), T ⊆ Icc 21 N ∧
    let A := (Iic N).image greedySidon
    let B := T.image (fun n => greedySidon n + 33)
    ((B + A) ∩ (A + A)).card < T.card

theorem main : H1 → H2 → OMA.R_Erdos340_erdos_340_variants__33_mem_sub_R1.H2 := by
  rintro ⟨hm, hs⟩ ⟨N, T, ht, hcard⟩
  let A := (Iic N).image greedySidon
  let B := T.image (fun n => greedySidon n + 33)
  by_contra h
  unfold OMA.R_Erdos340_erdos_340_variants__33_mem_sub_R1.H2 at h
  push Not at h
  have hit : ∀ n ∈ T, ∃ i ≤ n, greedySidon n + 33 + greedySidon i ∈ A + A := by
    intro n hn
    obtain ⟨hl, hu⟩ := mem_Icc.mp (ht hn)
    obtain ⟨i, j, k, hi, hj, hk, e⟩ := h n hl
    refine ⟨i, hi, ?_⟩
    rw [e]
    exact Finset.mem_add.mpr ⟨_, mem_image_of_mem _ (mem_Iic.mpr (hj.trans hu)),
      _, mem_image_of_mem _ (mem_Iic.mpr (hk.trans hu)), rfl⟩
  choose! f hf hsum using hit
  apply (not_le_of_gt hcard)
  refine Finset.card_le_card_of_injOn (fun n => greedySidon n + 33 + greedySidon (f n)) ?_ ?_
  · intro n hn
    exact mem_inter.mpr ⟨Finset.mem_add.mpr ⟨_, mem_image_of_mem _ hn, _,
      mem_image_of_mem _ (mem_Iic.mpr ((hf n hn).trans (mem_Icc.mp (ht hn)).2)), rfl⟩,
      hsum n hn⟩
  · intro n hn m hm' e
    change greedySidon n + 33 + greedySidon (f n) =
      greedySidon m + 33 + greedySidon (f m) at e
    have eq : greedySidon n + greedySidon (f n) =
        greedySidon m + greedySidon (f m) := by omega
    rcases hs _ (Set.mem_range_self n) _ (Set.mem_range_self m)
        _ (Set.mem_range_self (f n)) _ (Set.mem_range_self (f m)) eq with p | p
    · exact hm.injective p.1
    · exact le_antisymm ((hm.injective p.1).le.trans (hf m hm'))
        ((hm.injective p.2).symm.le.trans (hf n hn))

end OMA.R_Erdos340_erdos_340_variants__33_mem_sub_R1_H2_R1
