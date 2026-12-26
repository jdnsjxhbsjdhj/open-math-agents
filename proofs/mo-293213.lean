import OMAStatements.S_mo_293213
import Mathlib

open OMA.S_mo_293213

theorem OMA.solution : type_of% @OMA.S_mo_293213.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ r v g
    refine ⟨Matrix.det_mul _ _, fun i j hij heq => ?_⟩
    exact Matrix.det_zero_of_row_eq hij heq
  · intro R _ r c M
    rw [Matrix.det_smul, Fintype.card_fin]
  · intro r m K
    simp [Finset.sum_const]
  · intro s C₀ c a e ha hCc he m i hm
    calc e m i ≤ C₀ * m := he m i hm
      _ ≤ c * m := Nat.mul_le_mul_right m hCc
      _ = c * m * 1 := by ring
      _ ≤ c * m * a i := Nat.mul_le_mul_left (c * m) (ha i)
  · rintro ⟨c, hc⟩
    have h := hc (c + 1) (by omega)
    nlinarith
