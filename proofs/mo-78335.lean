import OMAStatements.S_mo_78335
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_78335.main := by
  intro R K _ _ ι n hinj
  constructor
  · intro g₁ g₂ heq
    apply Units.ext; ext i j
    have hij := congrArg (fun u : Matrix.GeneralLinearGroup (Fin n) K ↦ u.val i j) heq
    exact hinj hij
  · intro h
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨fun i j ↦ ⟨g.val i j, rfl⟩, fun i j ↦ ⟨g.inv i j, rfl⟩⟩
    · rintro ⟨hval, hinv⟩
      choose A hA using fun i j ↦ hval i j
      choose B hB using fun i j ↦ hinv i j
      have hAB_map : (Matrix.of A * Matrix.of B).map ι = 1 := by
        ext i j
        have hl : ((Matrix.of A * Matrix.of B).map ι) i j = (h.val * h.inv) i j := by
          simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.of_apply, hA, hB]
        rw [hl, h.val_inv]
      have hBA_map : (Matrix.of B * Matrix.of A).map ι = 1 := by
        ext i j
        have hl : ((Matrix.of B * Matrix.of A).map ι) i j = (h.inv * h.val) i j := by
          simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.of_apply, hA, hB]
        rw [hl, h.inv_val]
      have hAB : Matrix.of A * Matrix.of B = 1 := by
        ext i j
        exact hinj (by
          have hij := congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M i j) hAB_map
          simpa [Matrix.one_apply] using hij)
      have hBA : Matrix.of B * Matrix.of A = 1 := by
        ext i j
        exact hinj (by
          have hij := congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M i j) hBA_map
          simpa [Matrix.one_apply] using hij)
      refine ⟨⟨Matrix.of A, Matrix.of B, hAB, hBA⟩, ?_⟩
      apply Units.ext; ext i j
      exact hA i j
