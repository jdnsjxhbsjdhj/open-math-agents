import OMAStatements.S_mo_412446
open Finset
-- Perplexity GPT-6.3 Astra High shortened the argument in receipt 116418.
-- Independently checked by Codex GPT-6.3 Astra.
-- Retains @ivillar's Boltzmann product proof from PR #10423.
-- The strict subset-sum API also appears in @justusklocke-cloud's pending #22321.
-- The subset-product inequality directly removes factors bounded by one.
-- PR #22321 later closed without merging. See also Iosif Pinelis, MO answer 412458.

theorem OMA.solution : type_of% @OMA.S_mo_412446.main := by
  intro n E β S hs hn
  let w i := Real.exp (-β * E i)
  have p (i) : 0 < w i := Real.exp_pos _
  obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by simpa [eq_univ_iff_forall] using hn
  have h := sum_lt_sum_of_subset (subset_univ S) (mem_univ i) hi (p i) fun j _ _ => (p j).le
  have s := sum_pos (fun j _ => p j) hs
  have u := s.trans h
  unfold OMA.S_mo_412446.boltzmann
  exact lt_of_le_of_lt
    (prod_le_prod_of_subset_of_le_one (subset_univ S) (fun j _ => (div_pos (p j) u).le)
      fun j _ _ => (div_le_one u).2 (single_le_sum (fun k _ => (p k).le) (mem_univ j)))
    (prod_lt_prod_of_nonempty (fun j _ => div_pos (p j) u)
      (fun j _ => div_lt_div_of_pos_left (p j) s h) hs)
