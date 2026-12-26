import OMAStatements.S_mo_462592
import Mathlib

namespace OMA.P_mo_462592

open OMA.S_mo_462592

lemma lbr_trace (A B : Matrix (Fin 3) (Fin 3) ℂ) : (lbr A B).trace = 0 := by
  simp only [lbr, Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

lemma hirzDot_eq (n : ℕ) (u v : Fin 2 → ℤ) :
    hirzDot n u v = -(n : ℤ) * u 0 * v 0 + u 0 * v 1 + u 1 * v 0 := by
  simp [hirzDot, dotProduct, Matrix.mulVec, hirzMat, Fin.sum_univ_two]; ring

end OMA.P_mo_462592

open OMA.P_mo_462592 OMA.S_mo_462592 in
theorem OMA.solution : type_of% @OMA.S_mo_462592.main := by
  intro n A B
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hdet : (hirzMat n).det = -1 := by
      rw [Matrix.det_fin_two]; simp [hirzMat]
    have hdisc : 0 < (n : ℤ) ^ 2 + 4 := by nlinarith
    refine ⟨hdet, hdisc, ?_⟩
    constructor
    · intro hev
      have h1 := hev 1 0
      rw [hirzDot_eq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      norm_num at h1
      exact_mod_cast h1
    · intro h2n a b
      rw [hirzDot_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases h2n with ⟨k, hk⟩
      refine ⟨-(k : ℤ) * a * a + a * b, ?_⟩
      push_cast [hk]; ring
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hirzDot_eq, hirzDot_eq]; simp [hirzK]
    · rw [hirzDot_eq, hirzDot_eq]; simp [hirzK]; ring
    · rw [hirzDot_eq]; simp [hirzK]; ring
    · rw [hirzDot_eq]; simp [hirzK]; ring
    · rw [hirzDot_eq, hirzDot_eq]; simp [hirzK]; omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨_, hA10, hA20⟩ ⟨_, hB10, hB20⟩
      refine ⟨lbr_trace A B, ?_, ?_⟩
      · simp [lbr, Matrix.mul_apply, Fin.sum_univ_three, hA10, hA20, hB10, hB20]
      · simp [lbr, Matrix.mul_apply, Fin.sum_univ_three, hA10, hA20, hB10, hB20]
    · rintro ⟨_, hA10, hA20⟩ hB i j hij
      simp only [lbr, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp_all [hB 0 0 (by decide), hB 1 0 (by decide), hB 1 1 (by decide), hB 1 2 (by decide),
          hB 2 0 (by decide), hB 2 1 (by decide), hB 2 2 (by decide)]
    · intro hA hB
      apply Matrix.ext; intro i j
      simp only [lbr, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.zero_apply]
      fin_cases i <;> fin_cases j <;>
        simp [hA 0 0 (by decide), hA 1 0 (by decide), hA 1 1 (by decide), hA 1 2 (by decide),
          hA 2 0 (by decide), hA 2 1 (by decide), hA 2 2 (by decide),
          hB 0 0 (by decide), hB 1 0 (by decide), hB 1 1 (by decide), hB 1 2 (by decide),
          hB 2 0 (by decide), hB 2 1 (by decide), hB 2 2 (by decide)]
    · let H : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![2, -1, -1]
      let N : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
      refine ⟨H, N, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · rw [Matrix.trace_diagonal, Fin.sum_univ_three]
          change (2 : ℂ) + (-1 : ℂ) + (-1 : ℂ) = 0; norm_num
        · simp [H]
        · simp [H]
      · intro i j hij
        simp only [N, Matrix.of_apply]
        have : ¬(i = 0 ∧ j = 1) := fun ⟨h1, h2⟩ => hij ⟨h1, Or.inl h2⟩
        simp [this]
      · intro h0
        have h01 := congrFun (congrFun h0 0) 1
        simp only [lbr, H, N, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three,
          Matrix.diagonal_apply, Matrix.of_apply, Matrix.zero_apply] at h01
        norm_num [Fin.ext_iff] at h01
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨_, hA10, hA20, hA01, hA21⟩ ⟨_, hB10, hB20, hB01, hB21⟩
      refine ⟨lbr_trace A B, ?_, ?_, ?_, ?_⟩ <;>
        simp [lbr, Matrix.mul_apply, Fin.sum_univ_three, hA10, hA20, hA01, hA21, hB10, hB20, hB01, hB21]
    · rintro ⟨_, hA10, hA20, hA01, hA21⟩ hB i j hij
      simp only [lbr, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp_all [hB 0 0 (by decide), hB 0 1 (by decide), hB 1 0 (by decide), hB 1 1 (by decide),
          hB 2 0 (by decide), hB 2 1 (by decide), hB 2 2 (by decide)]
    · intro hA hB
      apply Matrix.ext; intro i j
      simp only [lbr, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.zero_apply]
      fin_cases i <;> fin_cases j <;>
        simp [hA 0 0 (by decide), hA 0 1 (by decide), hA 1 0 (by decide), hA 1 1 (by decide),
          hA 2 0 (by decide), hA 2 1 (by decide), hA 2 2 (by decide),
          hB 0 0 (by decide), hB 0 1 (by decide), hB 1 0 (by decide), hB 1 1 (by decide),
          hB 2 0 (by decide), hB 2 1 (by decide), hB 2 2 (by decide)]
    · let H : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 1, -2]
      let N : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => if i = 0 ∧ j = 2 then 1 else 0
      refine ⟨H, N, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [Matrix.trace_diagonal, Fin.sum_univ_three]
          change (1 : ℂ) + (1 : ℂ) + (-2 : ℂ) = 0; norm_num
        · simp [H]
        · simp [H]
        · simp [H]
        · simp [H]
      · intro i j hij
        simp only [N, Matrix.of_apply]
        have : ¬(i = 0 ∧ j = 2) := fun ⟨h1, h2⟩ => hij ⟨Or.inl h1, h2⟩
        simp [this]
      · intro h0
        have h02 := congrFun (congrFun h0 0) 2
        simp only [lbr, H, N, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three,
          Matrix.diagonal_apply, Matrix.of_apply, Matrix.zero_apply] at h02
        norm_num [Fin.ext_iff, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h02
  · constructor
    · rintro ⟨_, hA⟩ ⟨_, hB⟩
      apply Matrix.ext; intro i j
      simp only [lbr, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.zero_apply]
      fin_cases i <;> fin_cases j <;>
        simp [hA 0 1 (by decide), hA 0 2 (by decide), hA 1 0 (by decide), hA 1 2 (by decide),
          hA 2 0 (by decide), hA 2 1 (by decide),
          hB 0 1 (by decide), hB 0 2 (by decide), hB 1 0 (by decide), hB 1 2 (by decide),
          hB 2 0 (by decide), hB 2 1 (by decide)] <;> ring
    · intro k hk; omega
