import OMAStatements.S_mo_404202
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404202.main := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · intro d
    cases d with
    | zero => decide
    | succ m =>
      cases m with
      | zero => decide
      | succ k =>
        simp only [Nat.succ_sub_succ_eq_sub]
        rw [mul_comm]
        exact Nat.even_mul_succ_self k
  · intro d δ hd heq
    have hmul : 132 ≤ (d - 1) * (d - 2) := by
      have h1 : 12 ≤ d - 1 := by omega
      have h2 : 11 ≤ d - 2 := by omega
      nlinarith
    omega
  · intro d₁ d₂ δ₁ δ₂ h3 hlt h1 h2
    have hmul : (d₁ - 1) * (d₁ - 2) < (d₂ - 1) * (d₂ - 2) := by
      have h1' : d₁ - 1 < d₂ - 1 := by omega
      have h2' : d₁ - 2 < d₂ - 2 := by omega
      have hp1 : 0 < d₁ - 1 := by omega
      have hp2 : 0 < d₁ - 2 := by omega
      nlinarith
    omega
