import OMAStatements.S_mo_288764
import Mathlib

open OMA.S_mo_288764

theorem OMA.solution : type_of% @OMA.S_mo_288764.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Dot action group axioms
    intro W V _ _ _ ρ lam x y
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [dotAct]
    · unfold dotAct; rw [sub_add_cancel, mul_smul]
    · unfold dotAct; rw [sub_add_cancel, ← mul_smul, mul_inv_cancel, one_smul, zero_add, sub_self]
    · unfold dotAct; exact sub_eq_iff_eq_add
  · -- (2) Shifted invariance of W-invariant Casimir
    intro W V R _ _ _ Q hQ ρ lam x
    unfold dotAct; rw [sub_add_cancel, hQ]
  · -- (3) A_1 dot action
    intro lam; dsimp only; exact ⟨by ring, by ring, by omega⟩
  · -- (4) A_2 Coxeter relations and quadratic Casimir invariance
    intro ⟨a, b⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [s1A2, s2A2, casA2, Function.iterate_succ_apply'] <;> ring
  · -- (5) A_2 trivial-block orbit of 0
    dsimp only
    decide
