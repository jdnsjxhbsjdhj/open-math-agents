import OMAStatements.S_mo_167604
import Mathlib

namespace OMA.P_mo_167604

open OMA.S_mo_167604

lemma eps_fst {R : Type*} [CommRing R] : (DualNumber.eps : DualNumber R).fst = 0 := rfl
lemma eps_snd {R : Type*} [CommRing R] : (DualNumber.eps : DualNumber R).snd = 1 := rfl

lemma matInf_fst {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (matInf A i j).fst = if i = j then 1 else 0 := by
  simp only [matInf, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, eps_fst, zero_mul, add_zero]
  split_ifs <;> simp [TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_zero]

lemma matInf_snd {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (matInf A i j).snd = A i j := by
  simp only [matInf, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, eps_fst, eps_snd, zero_mul, one_mul, zero_add,
    TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl]
  split_ifs <;> simp [TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_zero]

lemma matInf_mul {R : Type*} [CommRing R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    matInf A * matInf B = matInf (A + B) := by
  ext i j
  · simp only [Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul,
      matInf_fst]
    simp [Finset.sum_ite_eq]
  · simp only [Matrix.mul_apply, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul,
      matInf_fst, matInf_snd, Matrix.add_apply]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', add_comm]

end OMA.P_mo_167604

open OMA.P_mo_167604 OMA.S_mo_167604 in
theorem OMA.solution : type_of% @OMA.S_mo_167604.main := by
  intro R _ x y z a b K _ u n A B w
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩,
    ⟨matInf_mul A B, by rw [matInf_mul, matInf_mul, add_comm],
      by
        rw [matInf_mul, add_neg_cancel]
        refine Matrix.ext fun i j => TrivSqZeroExt.ext ?_ ?_
        · rw [matInf_fst]; simp only [Matrix.one_apply]; split_ifs <;> simp [TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_zero]
        · rw [matInf_snd]; simp only [Matrix.zero_apply, Matrix.one_apply]; split_ifs <;> simp [TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_zero],
      ?_, ?_⟩, ?_⟩
  · unfold fga; ring
  · unfold fga; ring
  · unfold fga; ring
  · unfold fga; ring
  · unfold fgm; ring
  · unfold fgm; ring
  · unfold fgm; ring
  · unfold fgm; ring
  · intro hu; unfold fgm; field_simp [hu]; ring
  · exact TrivSqZeroExt.isUnit_iff_isUnit_fst
  · apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_smul,
        TrivSqZeroExt.fst_one, eps_fst, smul_eq_mul, mul_zero, add_zero, mul_one]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_one,
        TrivSqZeroExt.snd_one, eps_fst, eps_snd, smul_eq_mul, mul_zero, mul_one,
        add_zero, zero_add, one_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring
  · apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_smul,
        TrivSqZeroExt.fst_one, eps_fst, smul_eq_mul, mul_zero, add_zero, mul_one]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_one,
        TrivSqZeroExt.snd_one, eps_fst, eps_snd, smul_eq_mul, mul_zero, mul_one,
        add_zero, zero_add, one_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring
  · ext i j; simp [matAug, matInf_fst, Matrix.one_apply]
  · intro h; ext i j
    have := congrArg (fun M : Matrix (Fin n) (Fin n) (DualNumber R) => (M i j).snd) h
    simpa [matInf_snd] using this
  · intro M hM
    refine ⟨M.map TrivSqZeroExt.snd, ?_⟩
    ext i j
    · have hij := congrArg (fun N : Matrix (Fin n) (Fin n) R => N i j) hM
      simpa [matAug, matInf_fst, Matrix.one_apply] using hij
    · simp [matInf_snd]
