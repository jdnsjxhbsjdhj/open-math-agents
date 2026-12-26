import OMAStatements.S_mo_339886
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_339886

theorem posdef (x : Fin 8 → ℝ) (hx : x ≠ 0) :
    0 < dotProduct x ((E8.map (Int.cast : ℤ → ℝ)).mulVec x) := by
  have key : dotProduct x ((E8.map (Int.cast : ℤ → ℝ)).mulVec x) =
      2 * (x 0 - x 2 / 2) ^ 2 + 3 / 2 * (x 2 - 2 / 3 * x 3) ^ 2 + 2 * (x 1 - x 3 / 2) ^ 2
      + 2 * (x 7 - x 6 / 2) ^ 2 + 3 / 2 * (x 6 - 2 / 3 * x 5) ^ 2
      + 4 / 3 * (x 5 - 3 / 4 * x 4) ^ 2 + 5 / 4 * (x 4 - 4 / 5 * x 3) ^ 2
      + 1 / 30 * (x 3) ^ 2 := by
    simp [E8, dotProduct, Matrix.mulVec, Fin.sum_univ_eight]
    ring
  rw [key]
  by_contra hcon
  apply hx
  have h1 := sq_nonneg (x 0 - x 2 / 2)
  have h2 := sq_nonneg (x 2 - 2 / 3 * x 3)
  have h3 := sq_nonneg (x 1 - x 3 / 2)
  have h4 := sq_nonneg (x 7 - x 6 / 2)
  have h5 := sq_nonneg (x 6 - 2 / 3 * x 5)
  have h6 := sq_nonneg (x 5 - 3 / 4 * x 4)
  have h7 := sq_nonneg (x 4 - 4 / 5 * x 3)
  have h8 := sq_nonneg (x 3)
  have e8 : x 3 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have e7 : x 4 - 4 / 5 * x 3 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have e6 : x 5 - 3 / 4 * x 4 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have e5 : x 6 - 2 / 3 * x 5 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have e4 : x 7 - x 6 / 2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have e3 : x 1 - x 3 / 2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have e2 : x 2 - 2 / 3 * x 3 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have e1 : x 0 - x 2 / 2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  ext i
  fin_cases i <;> simp <;> linarith

theorem even (x : Fin 8 → ℤ) : Even (dotProduct x (E8.mulVec x)) := by
  refine ⟨x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2
    - x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6 - x 6 * x 7, ?_⟩
  simp [E8, dotProduct, Matrix.mulVec, Fin.sum_univ_eight]
  ring

def U : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 1, 2, 2, 2, 2, 2; 0, 1, 0, 3, 3, 3, 3, 3; 0, 0, 2, 4, 4, 4, 4, 4;
     0, 0, 0, 6, 6, 6, 6, 6; 0, 0, 0, 0, 5, 5, 5, 5; 0, 0, 0, 0, 0, 4, 4, 4;
     0, 0, 0, 0, 0, 0, 3, 3; 0, 0, 0, 0, 0, 0, 0, 2]

def B : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 0, 0, 0, 0, 0, 0, 0; 0, 2, 0, 0, 0, 0, 0, 0; -1, 0, 3, 0, 0, 0, 0, 0;
     0, -1, -2, 5, 0, 0, 0, 0; 0, 0, 0, -6, 4, 0, 0, 0; 0, 0, 0, 0, -5, 3, 0, 0;
     0, 0, 0, 0, 0, -4, 2, 0; 0, 0, 0, 0, 0, 0, -3, 1]

theorem mul_eq : E8 * U = B := by decide +kernel

theorem detU : U.det = 1440 := by
  have h : ∀ i j : Fin 8, j < i → U i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  rw [Matrix.det_of_upperTriangular (fun i j hij => h i j hij)]
  simp [U, Fin.prod_univ_eight]

theorem detB : B.det = 1440 := by
  have h : ∀ i j : Fin 8, i < j → B i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  rw [Matrix.det_of_lowerTriangular B (fun i j hij => h i j hij)]
  simp [B, Fin.prod_univ_eight]

theorem det : E8.det = 1 := by
  have h := congrArg Matrix.det mul_eq
  rw [Matrix.det_mul, detU, detB] at h
  omega

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_339886.main := by
  refine ⟨?_, by decide +kernel, OMA_Helpers.even, OMA_Helpers.det, OMA_Helpers.posdef⟩
  intro X E _ _ _ _ p hp
  refine ⟨fun e₀ => ?_, fun s t hs ht ⟨x, hx⟩ => ?_⟩
  · obtain ⟨F, ⟨h1, h2⟩, h3⟩ :=
      hp.existsUnique_continuousMap_lifts (ContinuousMap.id X) (p e₀) e₀ rfl
    exact ⟨F, ⟨h1, fun x => congrFun h2 x⟩, fun G hG => h3 G ⟨hG.1, funext hG.2⟩⟩
  · obtain ⟨F, _, h3⟩ :=
      hp.existsUnique_continuousMap_lifts (ContinuousMap.id X) x (s x) (hs x)
    exact (h3 s ⟨rfl, funext hs⟩).trans (h3 t ⟨hx.symm, funext ht⟩).symm
