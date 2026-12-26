import OMAStatements.S_mo_22395
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_22395.main := by
  refine ⟨?_, ?_⟩
  · intro P hP hne hmin
    obtain ⟨f, hfP, hf⟩ := hP.exists_mem_prime_of_ne_bot hne
    refine ⟨f, hf, ?_⟩
    refine (hmin (Ideal.span {f}) ?_ ?_ ?_).symm
    · exact (Ideal.span_singleton_prime hf.ne_zero).2 hf
    · intro h
      exact hf.ne_zero (Ideal.span_singleton_eq_bot.1 h)
    · exact (Ideal.span_singleton_le_iff_mem P).2 hfP
  · intro K _ _
    exact ⟨inferInstance, fun c => pow_card_eq_one'⟩
