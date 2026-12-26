import OMAStatements.S_mo_324288

open OMA.S_mo_324288
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_324288.main := by
  have rev_val (n : ℕ) (i : Fin n) :
      (i.rev : ℤ) = (n : ℤ) - 1 - (i : ℤ) := by
    have hi := i.isLt
    change (↑(n - (i.val + 1)) : ℤ) = (n : ℤ) - 1 - (i : ℤ)
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro n μ h i j hij
    have hμ := h hij.le
    have hij' : (i : ℤ) < (j : ℤ) := by exact_mod_cast hij
    linarith
  · intro n μ
    let f : Fin n → ℤ := fun i => (n : ℤ) - 1 - (i : ℤ)
    change 2 * (∑ i : Fin n, (μ i + f i)) = _
    rw [Finset.sum_add_distrib, mul_add]
    congr 1
    have hrev : (∑ i : Fin n, f i.rev) = ∑ i : Fin n, f i := by
      exact Equiv.sum_comp Fin.revPerm f
    calc
      2 * (∑ i : Fin n, f i) =
          (∑ i : Fin n, f i) + ∑ i : Fin n, f i.rev := by rw [hrev, two_mul]
      _ = ∑ i : Fin n, (f i + f i.rev) := Finset.sum_add_distrib.symm
      _ = ∑ _i : Fin n, ((n : ℤ) - 1) := by
        apply Finset.sum_congr rfl
        intro i _
        change ((n : ℤ) - 1 - (i : ℤ)) + ((n : ℤ) - 1 - (i.rev : ℤ)) = (n : ℤ) - 1
        rw [rev_val]
        ring
      _ = _ := by simp <;> ring
  · intro n μ w h i
    rw [rev_val]
    linarith [h i]
