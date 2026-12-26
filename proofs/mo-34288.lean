import OMAStatements.S_mo_34288
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_34288.main := by
  intro K L _ _ _ u t hu hspan σ
  have key : σ u = u → σ = 1 := by
    intro h
    ext x
    obtain ⟨a, b, rfl⟩ := hspan x
    simp [h]
  have hsq : σ u ^ 2 = u ^ 2 := by
    rw [← map_pow, hu, AlgEquiv.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact Or.inl (key h)
  · by_cases h2 : (2 : L) = 0
    · left
      apply key
      rw [h]
      linear_combination (-u) * h2
    · exact Or.inr ⟨h, h2⟩
