import OMAStatements.S_mo_373696

open Polynomial

theorem L {K : Type} [CommRing K] [IsDomain K] (b : ℕ) (α : Fin b → K) (hα : ∀ j, α j ≠ 0) :
    let P : K[X] := ∏ j, (1 - C (α j) * X)
    P.natDegree = b ∧ P.coeff 0 = 1 ∧ P.coeff 1 = -∑ j, α j := by
  have k j : (1 - C (α j) * X).natDegree = 1 := by
    rw [show (1 : K[X]) - C (α j) * X = C (-α j) * X + C 1 by simp; ring, natDegree_linear (neg_ne_zero.2 (hα j))]
  refine ⟨?_, ?_, ?_⟩
  · rw [natDegree_prod _ _ fun j _ h => by simpa [h] using k j]
    simp [k]
  · simp [coeff_zero_eq_eval_zero, eval_prod]
  · have h := coeff_derivative (∏ j, (1 - C (α j) * X)) 0
    simp [derivative_prod_finset, coeff_zero_eq_eval_zero, eval_finsetSum, eval_prod] at h
    simp [← h]

theorem OMA.solution : type_of% @OMA.S_mo_373696.main :=
  ⟨fun K _ _ => L, fun K _ _ b₁ b₂ α β hα hβ h => ⟨(L b₁ α hα).1.symm.trans (h ▸ (L b₂ β hβ).1), neg_inj.1 ((L b₁ α hα).2.2.symm.trans (h ▸ (L b₂ β hβ).2.2))⟩, fun g hg => ⟨Int.alternating_sum_range_choose_of_ne (by omega), Nat.choose_one_right _⟩, fun g => Nat.sum_range_choose _⟩
