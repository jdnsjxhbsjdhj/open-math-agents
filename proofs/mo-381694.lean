import OMAStatements.S_mo_381694
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381694.main := by
  intro X J _ div p₀ p₁ n
  have key : ∀ q p p' : X, n • (div p - div q) = n • (div p' - div q) ↔
      n • (div p - div p') = 0 := by
    intro q p p'
    rw [← sub_eq_zero, ← nsmul_sub, sub_sub_sub_cancel_right]
  refine ⟨key p₀, ?_, ?_, ?_⟩
  · intro p
    rw [← nsmul_add, sub_add_sub_cancel]
  · constructor
    · intro h a b hab
      exact h ((key p₀ a b).2 ((key p₁ a b).1 hab))
    · intro h a b hab
      exact h ((key p₁ a b).2 ((key p₀ a b).1 hab))
  · intro H w hw i j
    refine ⟨?_, ?_⟩
    · rw [nsmul_sub, hw i]
    · rw [nsmul_sub, nsmul_sub, hw i, hw j]
