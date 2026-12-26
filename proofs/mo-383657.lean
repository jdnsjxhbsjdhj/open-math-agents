import OMAStatements.S_mo_383657
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_383657

theorem diag (n : ℕ) (i : Fin (n + 1)) : beilMat n i i = 1 := by
  simp [beilMat, beilChi]

theorem lower (n : ℕ) (i j : Fin (n + 1)) (h : j < i) : beilMat n i j = 0 := by
  have h' : (j.1 : ℤ) < i.1 := by exact_mod_cast h
  simp only [beilMat, beilChi, Matrix.of_apply]
  rw [if_neg (by omega)]

theorem det_one (n : ℕ) : (beilMat n).det = 1 := by
  rw [Matrix.det_of_upperTriangular (fun i j h => lower n i j h)]
  simp [diag]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_383657.main := by
  refine ⟨fun C IsMono IsInj => Iff.rfl, ?_, fun n => ⟨OMA_Helpers.diag n, OMA_Helpers.lower n, OMA_Helpers.det_one n⟩, ?_, ?_, OMA_Helpers.det_one 2⟩
  · intro C _ IsInj
    constructor
    · intro h X
      obtain ⟨I, hI, f, hf⟩ := h X.unop
      exact ⟨Opposite.op I, hI, f.op, inferInstance⟩
    · intro h X
      obtain ⟨P, hP, f, hf⟩ := h (Opposite.op X)
      exact ⟨P.unop, hP, f.unop, inferInstance⟩
  · decide +kernel
  · decide +kernel
