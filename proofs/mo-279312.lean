import OMAStatements.S_mo_279312
import Mathlib

open OMA.S_mo_279312

theorem OMA.solution : type_of% @OMA.S_mo_279312.main := by
  have htrans : ∀ (k : Type _) [Field k] (v : Fin 2 → k), v ≠ 0 →
      ∃ g : Matrix (Fin 2) (Fin 2) k, g.det = 1 ∧ g.mulVec ![1, 0] = v := by
    intro k _ v hv
    by_cases h0 : v 0 ≠ 0
    · refine ⟨Matrix.of fun (i j : Fin 2) => match i, j with
          | 0, 0 => v 0 | 0, 1 => 0 | 1, 0 => v 1 | 1, 1 => (v 0)⁻¹, ?_, ?_⟩
      · rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ h0]
      · funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · push Not at h0
      have h1 : v 1 ≠ 0 := by
        intro h1; apply hv; funext i; fin_cases i <;> [exact h0; exact h1]
      refine ⟨Matrix.of fun (i j : Fin 2) => match i, j with
          | 0, 0 => 0 | 0, 1 => -(v 1)⁻¹ | 1, 0 => v 1 | 1, 1 => 0, ?_, ?_⟩
      · rw [Matrix.det_fin_two]; simp [inv_mul_cancel₀ h1]
      · funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]
  refine ⟨htrans, ?_, ?_, ?_⟩
  · intro k _ f hinv v hv
    obtain ⟨g, hg, hgv⟩ := htrans k v hv
    rw [← hgv, hinv g hg ![1, 0]]
  · intro R _ g h q v
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [evalQuad, actQuad, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · rcases q with ⟨a, b, c⟩
      simp [actQuad, Matrix.one_apply]
    · rcases q with ⟨a, b, c⟩
      simp only [actQuad, Matrix.mul_apply, Fin.sum_univ_two]
      refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    · rcases q with ⟨a, b, c⟩
      simp only [discQuad, actQuad, Matrix.det_fin_two]
      ring
    · intro hdet
      rcases q with ⟨a, b, c⟩
      simp only [discQuad, actQuad, Matrix.det_fin_two] at hdet ⊢
      have : (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 = 1 := by rw [hdet]; ring
      calc (2 * a * g 0 0 * g 0 1 + b * (g 0 0 * g 1 1 + g 0 1 * g 1 0) + 2 * c * g 1 0 * g 1 1) ^ 2 -
              4 * (a * g 0 0 ^ 2 + b * g 0 0 * g 1 0 + c * g 1 0 ^ 2) *
                (a * g 0 1 ^ 2 + b * g 0 1 * g 1 1 + c * g 1 1 ^ 2)
          = (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 * (b ^ 2 - 4 * a * c) := by ring
        _ = b ^ 2 - 4 * a * c := by rw [this, one_mul]
  · intro R _; simp only [discQuad]; refine ⟨by ring, by ring, by ring⟩
