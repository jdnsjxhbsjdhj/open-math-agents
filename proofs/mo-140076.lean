import OMAStatements.S_mo_140076
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_140076.main := by
  intro R _
  refine ⟨fun n ↦ ?_, ?_, ?_⟩
  · dsimp only
    let w : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ if j = i.rev then 1 else 0
    have hwmul : ∀ A : Matrix (Fin n) (Fin n) R, ∀ i j : Fin n, (w * A) i j = A i.rev j := by
      intro A i j
      simp [w, Matrix.mul_apply]
    have hmulw : ∀ A : Matrix (Fin n) (Fin n) R, ∀ i j : Fin n, (A * w) i j = A i j.rev := by
      intro A i j
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single j.rev]
      · simp [w, Fin.rev_rev]
      · intro k _ hk
        have hne : j ≠ k.rev := fun h ↦ hk (by rw [h, Fin.rev_rev])
        simp [w, hne]
      · intro h; exact absurd (Finset.mem_univ j.rev) h
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      rw [hwmul]
      change (if j = i.rev.rev then (1 : R) else 0) = (1 : Matrix (Fin n) (Fin n) R) i j
      rw [Fin.rev_rev, Matrix.one_apply]
      by_cases h : i = j <;> simp [h, eq_comm]
    · intro d; ext i j
      rw [hmulw, hwmul]
      by_cases h : i = j
      · subst h; simp [Matrix.diagonal_apply]
      · have hrev : i.rev ≠ j.rev := fun heq ↦ h (Fin.rev_injective heq)
        simp [Matrix.diagonal_apply, h, hrev]
    · intro X hX i j hij
      rw [hmulw, hwmul]
      exact hX i.rev j.rev (Fin.rev_le_rev.mpr hij)
  · rw [Matrix.det_fin_two]
    simp [Fin.rev]
  · rw [Matrix.det_fin_three]
    simp [Fin.rev]
