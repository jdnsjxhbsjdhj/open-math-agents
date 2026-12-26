import OMAStatements.S_arxiv_2604_26696

open OMA.S_arxiv_2604_26696

namespace OMA.P_arxiv_2604_26696

lemma wedge01 (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x y : FrameVector) :
    wedgeCoord (rotate c s x) (rotate c s y) 0 1 = wedgeCoord x y 0 1 := by
  simp only [wedgeCoord, rotate, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (x 0 * y 1 - x 1 * y 0) * h

lemma wedge23 (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x y : FrameVector) :
    wedgeCoord (rotate c s x) (rotate c s y) 2 3 = wedgeCoord x y 2 3 := by
  simp only [wedgeCoord, rotate, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination (x 2 * y 3 - x 3 * y 2) * h

lemma wedgeSum (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x y : FrameVector) :
    wedgeCoord (rotate c s x) (rotate c s y) 0 2 +
      wedgeCoord (rotate c s x) (rotate c s y) 1 3 =
    wedgeCoord x y 0 2 + wedgeCoord x y 1 3 := by
  simp only [wedgeCoord, rotate, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (x 0 * y 2 - x 2 * y 0 + (x 1 * y 3 - x 3 * y 1)) * h

lemma wedgeDiff (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x y : FrameVector) :
    wedgeCoord (rotate c s x) (rotate c s y) 0 3 -
      wedgeCoord (rotate c s x) (rotate c s y) 1 2 =
    wedgeCoord x y 0 3 - wedgeCoord x y 1 2 := by
  simp only [wedgeCoord, rotate, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (x 0 * y 3 - x 3 * y 0 - (x 1 * y 2 - x 2 * y 1)) * h

end OMA.P_arxiv_2604_26696

open OMA.P_arxiv_2604_26696

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_26696.main := by
  intro lam σ c s h
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [metric, rotate, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) * h
  · intro x
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp only [rotate, complexStructure, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · intro x y z w
    simp only [curvature, wedge01 c s h, wedge23 c s h, wedgeSum c s h, wedgeDiff c s h]
