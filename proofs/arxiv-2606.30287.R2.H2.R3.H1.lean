import OMAReductions.R_arxiv_2606_30287_R2_H2_R3
import Mathlib

-- Credit: @Ico-NLE for the parent critical-subset reduction.
-- The median and largest subset weights force an impossible total gap in dimension six.

open Finset in
theorem OMA.solution : OMA.R_arxiv_2606_30287_R2_H2_R3.H1 := by
  intro m w p hw hs h0 hp hL hP S hS h3
  by_contra! hm
  have hT : ∑ j ∈ Sᶜ, w j = 1 - p := by linarith [sum_add_sum_compl S w]
  have hc : S.card + Sᶜ.card = m := by simp
  -- the complement is too heavy for two light coordinates, so both sides have size three
  have h3' : Sᶜ.card = 3 := by
    have := sum_le_card_nsmul Sᶜ w p fun j _ => (hL j).le
    rw [nsmul_eq_mul, hT] at this
    have : (2 : ℝ) < Sᶜ.card := by nlinarith
    norm_cast at this
    omega
  -- the non-partners of every coordinate weigh more than p minus its weight
  have K : ∀ k, p - w k < ∑ l ∈ univ.filter (fun l => l ≠ k ∧ ¬p < w k + w l), w l := fun k => by
    rw [sum_filter]
    have := sum_congr rfl fun l (_ : l ∈ univ) => show w l = (if l = k then w l else 0) +
      (if l ≠ k ∧ p < w k + w l then w l else 0) + if l ≠ k ∧ ¬p < w k + w l then w l else 0 by
      by_cases h : l = k <;> by_cases h' : p < w k + w l <;> simp [h, h']
    rw [sum_add_distrib, sum_add_distrib, Fintype.sum_ite_eq'] at this
    linarith [hP k]
  obtain ⟨c, hcS, hmax⟩ := S.exists_max_image w (card_pos.1 (by omega))
  -- the largest subset weight has a non-partner outside the subset
  obtain ⟨i, hi, hic⟩ : ∃ i ∈ Sᶜ, ¬p < w c + w i := by
    by_contra! h
    have : univ.filter (fun l => l ≠ c ∧ ¬p < w c + w l) ⊆ S.erase c := fun l hl =>
      mem_erase.2 ⟨(mem_filter.1 hl).2.1, of_not_not fun hlS => (mem_filter.1 hl).2.2 (h l (mem_compl.2 hlS))⟩
    linarith [K c, sum_le_sum_of_subset_of_nonneg this fun l _ _ => (hw l).le, add_sum_erase S w hcS]
  -- the median subset weight is a non-partner of every outside coordinate
  obtain ⟨b, hb, hbm⟩ := (S.erase c).exists_max_image w
    (card_pos.1 (by rw [card_erase_of_mem hcS]; omega))
  obtain ⟨o, ho⟩ := card_eq_one.1
    (by rw [card_erase_of_mem hb, card_erase_of_mem hcS]; omega : ((S.erase c).erase b).card = 1)
  have B : ∀ k ∈ Sᶜ, ¬p < w k + w b := fun k hk h => by
    have hN : univ.filter (fun l => l ≠ k ∧ ¬p < w k + w l) ⊆ {o} := ho ▸ fun l hl => by
      simp only [mem_filter, mem_univ, true_and] at hl
      have := hmax b (mem_of_mem_erase hb)
      refine mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, ?_⟩⟩ <;> try (rintro rfl; exact hl.2 (by linarith))
      by_contra hlS
      have hl' : l ∈ Sᶜ.erase k := mem_erase.2 ⟨hl.1, mem_compl.2 hlS⟩
      obtain ⟨q, hq⟩ := card_eq_one.1
        (by rw [card_erase_of_mem hl', card_erase_of_mem hk, h3'] : ((Sᶜ.erase k).erase l).card = 1)
      have := sum_erase_add _ w hl'
      rw [hq, sum_singleton] at this
      exact hl.2 (by linarith [hL q, sum_erase_add _ w hk])
    have := K k
    rcases subset_singleton_iff.1 hN with e | e <;> rw [e] at this
    · rw [sum_empty] at this
      linarith [hL k]
    · rw [sum_singleton] at this
      exact (mem_filter.1 (e ▸ mem_singleton_self o)).2.2 (by linarith)
  -- the three complementary gaps would then cover the subset weight p
  have h1 := sum_le_card_nsmul _ w _ hbm
  have h2 := sum_le_card_nsmul (Sᶜ.erase i) w (p - w b) fun k hk => by
    linarith [B k (mem_of_mem_erase hk)]
  rw [card_erase_of_mem hcS, (by omega : S.card = 3)] at h1
  rw [card_erase_of_mem hi, h3'] at h2
  norm_num at h1 h2
  linarith [add_sum_erase S w hcS, add_sum_erase Sᶜ w hi]
