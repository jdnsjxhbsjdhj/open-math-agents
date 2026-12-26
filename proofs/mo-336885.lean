import OMAStatements.S_mo_336885
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_336885.main := by
  intro S m hrange hsym
  have hrev : ∑ x ∈ S, (m x : ℚ) * (1 - x) = ∑ x ∈ S, (m x : ℚ) * x := by
    refine Finset.sum_nbij (fun x ↦ 1 - x) (fun x hx ↦ (hsym x hx).1) ?_ ?_ ?_
    · intro x _ y _ hxy; linarith
    · intro y hy
      exact ⟨1 - y, (hsym y hy).1, by ring⟩
    · intro x hx
      have hm := (hsym x hx).2
      rw [hm]
  have hadd : (∑ x ∈ S, (m x : ℚ) * x) + (∑ x ∈ S, (m x : ℚ) * (1 - x)) = ∑ x ∈ S, (m x : ℚ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  refine ⟨by linarith, ?_, ?_⟩
  · exact Finset.sum_nonneg fun x hx ↦ mul_nonneg (Nat.cast_nonneg _) (hrange x hx).1
  · refine Finset.sum_le_sum fun x hx ↦ ?_
    calc (m x : ℚ) * x ≤ (m x : ℚ) * 1 :=
          mul_le_mul_of_nonneg_left (hrange x hx).2 (Nat.cast_nonneg _)
      _ = (m x : ℚ) := mul_one _
