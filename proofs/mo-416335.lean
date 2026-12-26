import OMAStatements.S_mo_416335
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416335.main := by
  refine ⟨?_, ?_⟩
  · intro G L _ _ _ _ _
    let : Fintype G := Fintype.ofFinite G
    have hdeg := FixedPoints.finrank_eq_card G L
    rw [← Nat.card_eq_fintype_card] at hdeg
    exact ⟨hdeg, ⟨(FixedPoints.toAlgAutMulEquiv G L).symm⟩⟩
  · intro R _ _ n σ τ
    refine ⟨Matrix.permMatrix_mul σ τ, Matrix.det_permutation σ, fun heq ↦ ?_⟩
    ext i
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M i (σ i)) heq
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq, ↓reduceIte] at h
    by_contra hne
    have hne' : τ i ≠ σ i := fun he ↦ hne (congrArg Fin.val he.symm)
    rw [if_neg hne'] at h
    exact one_ne_zero h
