import OMAStatements.S_mo_462827
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_462827.main := by
  intro R M _ _ _ D₁ D₂ h₁ h₂
  refine ⟨?_, ?_, ?_⟩
  · intro n₁ n₂ a b r m
    simp only [AddMonoidHom.sub_apply, a, b, smul_sub]
    abel
  · intro n₁ n₂ hc a b r m
    simp only [a, b, map_add, hc, smul_sub]
    abel
  · intro n₁ a k r m
    have h1 : D₁ 1 = 0 := by
      have h := h₁ 1 1
      simpa using h
    have hp : ∀ k : ℕ, D₁ (r ^ k) = (k : R) * r ^ (k - 1) * D₁ r := by
      intro k
      induction k with
      | zero => simp [h1]
      | succ n ih =>
        rw [pow_succ, h₁, ih]
        cases n with
        | zero => simp
        | succ j =>
          simp only [Nat.add_sub_cancel]
          push_cast
          ring
    rw [a, hp]
