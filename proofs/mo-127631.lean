import OMAStatements.S_mo_127631
import Mathlib

open OMA.S_mo_127631

theorem OMA.solution : type_of% @OMA.S_mo_127631.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ b S f hjac hcm hb0 h2
    rw [hcm, hb0, zero_sub] at hjac
    exact h2 _ (eq_neg_iff_add_eq_zero.mp hjac)
  · intro R _ δ s a b hadd hsa h1 h2 h3
    rw [h1, hadd, h2, h3, hsa]
    ring
  · intro n Fq Fp
    unfold sympBracket
    exact Finset.sum_eq_zero fun i _ => by ring
  · intro n c q p
    exact Finset.sum_eq_zero fun i _ => by ring
