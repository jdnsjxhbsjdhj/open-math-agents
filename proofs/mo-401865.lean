import OMAStatements.S_mo_401865

-- Problem: mo-401865
-- Credit: @apullin

section
open OMA.S_mo_401865 Matrix

variable {n : ℕ}

lemma qa_JJt : Jblock n * (Jblock n)ᵀ = 1 := by
  rw [Jblock, blockDiagonal_transpose, ← blockDiagonal_mul]
  convert blockDiagonal_one using 2
  ext k i j
  fin_cases i <;> fin_cases j <;> norm_num [J0, mul_apply, Fin.sum_univ_succ, one_apply]

lemma qa_ba v i r : (Jblock n *ᵥ v) (i, r) = ∑ k, J0 i k * v (k, r) := by
  simp [Jblock, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul]

lemma qa_sy w i r :
    (toQuatVec n).symm w (i, r) = ![(w r).re, (w r).imI, (w r).imJ, -(w r).imK] i := by
  fin_cases i <;> rfl

lemma qa_bq v r : toQuatVec n (Jblock n *ᵥ v) r = toQuatVec n v r * ⟨0, 0, 1, 0⟩ := by
  rw [Quaternion.ext_iff]
  erw [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, toQuatVec,
    Equiv.coe_fn_mk]
  simp [qa_ba, J0, Fin.sum_univ_succ]

lemma qa_bc v : toComplexVec n (Jblock n *ᵥ v) = J (Fin n) ℂ *ᵥ star (toComplexVec n v) := by
  rw [J, fromBlocks_mulVec]
  ext (_ | r) <;> simp [Complex.ext_iff, toComplexVec, qa_ba, J0, Fin.sum_univ_succ, neg_mulVec]

lemma qa_tm A : (conjJ n A).1 * J (Fin n) ℂ = J (Fin n) ℂ * A.1.map star :=
  (Matrix.mul_assoc _ _ _).trans (by simp [J_squared])

lemma qa_fi A : conjJ n A = A ↔ A.1 * J (Fin n) ℂ = J (Fin n) ℂ * A.1.map star := by
  rw [← qa_tm, ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)).mul_left_inj, Subtype.ext_iff, eq_comm]

lemma qa_ta A v : act n (conjJ n A) (Jblock n *ᵥ v) = Jblock n *ᵥ act n A v := by
  have hs x : star (A.1 *ᵥ x) = A.1.map star *ᵥ star x := by
    ext
    simp [mulVec, dotProduct]
  apply (toComplexVec n).injective
  simp [act, qa_bc, hs, mulVec_mulVec, qa_tm]

lemma qa_ca A v : act n (conjJ n A) v = Jblock n *ᵥ act n A ((Jblock n)ᵀ *ᵥ v) := by
  simpa [mulVec_mulVec, qa_JJt] using qa_ta A ((Jblock n)ᵀ *ᵥ v)

lemma qa_ot (hn : 0 < n) : ¬ ∃ g, ∀ A, conjJ n A = g * A * g⁻¹ := by
  rintro ⟨g, hg⟩
  have e := congrFun₂ ((qa_fi ⟨Complex.I • 1, by simp [mem_unitaryGroup_iff, star_smul, smul_smul]⟩).1
    (by rw [hg, mul_inv_eq_iff_eq_mul]; ext; simp)) (.inr ⟨0, hn⟩) (.inl ⟨0, hn⟩)
  norm_num [J, smul_one_eq_diagonal, Complex.ext_iff] at e

lemma qa_rf (w : Fin n → Quaternion ℝ) (q : Quaternion ℝ) :
    toComplexVec n ((toQuatVec n).symm (fun r => w r * q)) =
      (⟨q.re, q.imI⟩ : ℂ) • toComplexVec n ((toQuatVec n).symm w) +
      (⟨q.imJ, -q.imK⟩ : ℂ) • toComplexVec n (Jblock n *ᵥ (toQuatVec n).symm w) := by
  ext (_ | r) <;> apply Complex.ext <;> simp [toComplexVec, qa_sy, qa_ba, J0, Fin.sum_univ_succ] <;> ring

lemma qa_cx A v : toComplexVec n (act n A v) = A.1 *ᵥ toComplexVec n v :=
  Equiv.apply_symm_apply _ _

theorem OMA.solution : type_of% @OMA.S_mo_401865.main := by
  intro n hn
  refine ⟨(mem_orthogonalGroup_iff _ _).2 qa_JJt, qa_bq, qa_ca, (conjJ n).symm_apply_apply,
    fun h => qa_ot hn ⟨1, by simp [h]⟩, qa_ot hn, fun A => ?_, fun A => ⟨fun h w q => ?_, fun h => ?_⟩⟩
  · have h := (UnitaryGroup.transpose A).2
    have h₂ : A.1.map star * A.1ᵀ = 1 := mem_unitaryGroup_iff'.mp h
    rw [qa_fi, SymplecticGroup.mem_iff, ← (show IsUnit A.1ᵀ from
      ⟨⟨_, _, mem_unitaryGroup_iff.mp h, h₂⟩, rfl⟩).mul_left_inj, Matrix.mul_assoc (J _ ℂ), h₂,
      Matrix.mul_one]
  · apply (toQuatVec n).symm.injective
    apply (toComplexVec n).injective
    simp [qa_cx, qa_rf, mulVec_add, mulVec_smul, ← qa_ta, h]
  · have c v : act n A (Jblock n *ᵥ v) = Jblock n *ᵥ act n A v := by
      simpa [← qa_bq] using h (toQuatVec n v) ⟨0, 0, 1, 0⟩
    exact Subtype.ext (ext_iff_mulVec.2 ((toComplexVec n).surjective.forall.2 fun v => by
      simp [← qa_cx, qa_ca, ← c, mulVec_mulVec, qa_JJt]))

end
