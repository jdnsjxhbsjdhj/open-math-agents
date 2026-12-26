import OMAStatements.S_mo_316754
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FinCases

open Matrix OMA.S_mo_316754

namespace Frame316754

abbrev Rot := Matrix.specialOrthogonalGroup (Fin 3) ℝ

lemma cross_unit (p : POC) :
    (p.val.1 ⨯₃ p.val.2) ⬝ᵥ (p.val.1 ⨯₃ p.val.2) = 1 := by
  rw [cross_dot_cross, p.property.1, p.property.2.1, p.property.2.2, zero_mul,
    sub_zero, one_mul]

def frame (p : POC) : Rot := by
  refine ⟨![p.val.1, p.val.2, p.val.1 ⨯₃ p.val.2], ?_⟩
  apply mem_specialOrthogonalGroup_iff.mpr
  constructor
  · apply (mem_orthogonalGroup_iff (Fin 3) ℝ).mpr
    ext i j
    rw [Matrix.one_apply]
    fin_cases i <;> fin_cases j
    · exact p.property.1
    · exact p.property.2.2
    · exact dot_self_cross _ _
    · exact (dotProduct_comm _ _).trans p.property.2.2
    · exact p.property.2.1
    · exact dot_cross_self _ _
    · exact (dotProduct_comm _ _).trans (dot_self_cross _ _)
    · exact (dotProduct_comm _ _).trans (dot_cross_self _ _)
    · exact cross_unit p
  · rw [← triple_product_eq_det, ← triple_product_permutation]
    exact cross_unit p

lemma rows (A : Rot) (i j : Fin 3) :
    A.val i ⬝ᵥ A.val j = if i = j then 1 else 0 := by
  have h := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp
    (mem_specialOrthogonalGroup_iff.mp A.property).1
  change (A.val * A.valᵀ) i j = _
  rw [h, Matrix.one_apply]

def pair (A : Rot) : POC :=
  ⟨(A.val 0, A.val 1), by
    exact ⟨by simpa using rows A 0 0, by simpa using rows A 1 1,
      by simpa using rows A 0 1⟩⟩

lemma last_row (A : Rot) : A.val 0 ⨯₃ A.val 1 = A.val 2 := by
  have hM : (![A.val 0, A.val 1, A.val 2] : Matrix (Fin 3) (Fin 3) ℝ) = A.val := by
    ext i j
    fin_cases i <;> rfl
  have h : A.val 2 ⬝ᵥ (A.val 0 ⨯₃ A.val 1) = 1 := by
    rw [triple_product_permutation, triple_product_eq_det, hM]
    exact (mem_specialOrthogonalGroup_iff.mp A.property).2
  have hc : (A.val 0 ⨯₃ A.val 1) ⬝ᵥ (A.val 0 ⨯₃ A.val 1) = 1 :=
    cross_unit (pair A)
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hc, h, rows,
    dotProduct_comm _ (A.val 2), h]
  simp

lemma continuous_frame : Continuous frame := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i
  · change Continuous (fun p : POC => p.val.1 j)
    fun_prop
  · change Continuous (fun p : POC => p.val.2 j)
    fun_prop
  · change Continuous (fun p : POC => (p.val.1 ⨯₃ p.val.2) j)
    fin_cases j <;> simp [cross_apply] <;> fun_prop

lemma continuous_pair : Continuous pair := by
  apply Continuous.subtype_mk
  exact (continuous_pi fun j => continuous_subtype_val.matrix_elem 0 j).prodMk
    (continuous_pi fun j => continuous_subtype_val.matrix_elem 1 j)

end Frame316754

open Frame316754

theorem OMA.solution : type_of% @OMA.S_mo_316754.main := by
  refine ⟨{ toFun := frame
            invFun := pair
            left_inv := fun _ => rfl
            right_inv := ?_
            continuous_toFun := continuous_frame
            continuous_invFun := continuous_pair }⟩
  intro A
  apply Subtype.ext
  ext i j
  fin_cases i
  · rfl
  · rfl
  · exact congrFun (last_row A) j
