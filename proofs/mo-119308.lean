import OMAStatements.S_mo_119308
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_119308.main := by
  constructor
  · intro n H
    let U : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ) :=
      { carrier := {g | ∀ x y, H (g.val.mulVec x) (g.val.mulVec y) = H x y}
        one_mem' := fun x y ↦ by simp
        mul_mem' := fun {g₁ g₂} h1 h2 x y ↦ by
          change H ((g₁.val * g₂.val).mulVec x) ((g₁.val * g₂.val).mulVec y) = H x y
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, h2]
        inv_mem' := fun {g} hg x y ↦ by
          have h := hg (g.inv.mulVec x) (g.inv.mulVec y)
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, g.val_inv, Matrix.one_mulVec, Matrix.one_mulVec] at h
          exact h.symm }
    refine ⟨⟨U, fun _ ↦ Iff.rfl⟩, fun hH ↦ ?_⟩
    dsimp only
    refine ⟨?_, ?_⟩
    · intro x y
      rw [hH x y, map_mul, Complex.conj_I]
      ring
    · intro g
      constructor
      · intro h x y
        exact mul_left_cancel₀ Complex.I_ne_zero (h x y)
      · intro h x y
        rw [h x y]
  · intro n m h
    omega
