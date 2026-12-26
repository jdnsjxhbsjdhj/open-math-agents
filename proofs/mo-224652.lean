import OMAStatements.S_mo_224652
import Mathlib

open OMA.S_mo_224652

theorem OMA.solution : type_of% @OMA.S_mo_224652.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n d; unfold dimM0n; ring
  · intro m n; unfold dimM0n; exact ⟨by ring, by ring⟩
  · intro n d hn hst
    unfold dimM0n
    rcases hst with hd | hn3
    · nlinarith
    · nlinarith
  · intro m n₁ n₂ d₁ d₂; unfold dimM0n; ring
  · intro k _ m d hm
    refine ⟨?_, ?_⟩
    · intro s t hall
      have h0 := hall ⟨0, by omega⟩
      have h1 := hall ⟨1, by omega⟩
      simp only [monoMap, ↓reduceIte, one_ne_zero] at h0 h1
      exact ⟨eq_zero_of_pow_eq_zero h0, eq_zero_of_pow_eq_zero h1⟩
    · intro lam s t i
      unfold monoMap
      split_ifs <;> simp [mul_pow]
