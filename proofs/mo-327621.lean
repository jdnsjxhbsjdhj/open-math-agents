import OMAStatements.S_mo_327621

open OMA.S_mo_327621
open scoped Matrix Cardinal

universe u

noncomputable section

private theorem matrix_rel :
    matI * matI = -1 ∧ matJ * matJ = -1 ∧ matK * matK = -1 ∧
    matI * matJ = matK ∧ matJ * matK = matI ∧ matK * matI = matJ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [matI, matJ, matK, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.I_mul_I]

private def qmat : QuaternionAlgebra ℂ (-1) 0 (-1) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  QuaternionAlgebra.lift ⟨matI, matJ, matK, by simpa using matrix_rel.1,
    by simpa using matrix_rel.2.1, matrix_rel.2.2.2.1, by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [matI, matJ, matK, Matrix.mul_apply, Fin.sum_univ_two]⟩

private theorem qmat_entries (q : QuaternionAlgebra ℂ (-1) 0 (-1)) :
    qmat q 0 0 = q.re + q.imI * Complex.I ∧
    qmat q 0 1 = -q.imJ - q.imK * Complex.I ∧
    qmat q 1 0 = q.imJ - q.imK * Complex.I ∧
    qmat q 1 1 = q.re - q.imI * Complex.I := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [qmat, QuaternionAlgebra.lift, QuaternionAlgebra.Basis.liftHom,
      QuaternionAlgebra.Basis.lift, Algebra.algebraMap_eq_smul_one, matI, matJ, matK,
      Matrix.one_apply, sub_eq_add_neg] <;> ring

private theorem qmat_bij : Function.Bijective qmat := by
  constructor
  · intro a b h
    obtain ⟨a₀, a₁, a₂, a₃⟩ := qmat_entries a
    obtain ⟨b₀, b₁, b₂, b₃⟩ := qmat_entries b
    rw [h, b₀] at a₀
    rw [h, b₁] at a₁
    rw [h, b₂] at a₂
    rw [h, b₃] at a₃
    apply QuaternionAlgebra.ext
    · linear_combination -(a₀ + a₃) / 2
    · linear_combination Complex.I * (a₀ - a₃) / 2 +
        (a.imI - b.imI) * Complex.I_sq
    · linear_combination (a₁ - a₂) / 2
    · linear_combination -Complex.I * (a₁ + a₂) / 2 +
        (a.imK - b.imK) * Complex.I_sq
  · intro M
    let q : QuaternionAlgebra ℂ (-1) 0 (-1) :=
      ⟨(M 0 0 + M 1 1) / 2, (M 1 1 - M 0 0) * Complex.I / 2,
        (M 1 0 - M 0 1) / 2, (M 0 1 + M 1 0) * Complex.I / 2⟩
    refine ⟨q, Matrix.ext fun i j => ?_⟩
    obtain ⟨h₀, h₁, h₂, h₃⟩ := qmat_entries q
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue]
    · change qmat q 0 0 = M 0 0
      rw [h₀]
      dsimp [q]
      linear_combination (M 1 1 - M 0 0) / 2 * Complex.I_sq
    · change qmat q 0 1 = M 0 1
      rw [h₁]
      dsimp [q]
      linear_combination -(M 0 1 + M 1 0) / 2 * Complex.I_sq
    · change qmat q 1 0 = M 1 0
      rw [h₂]
      dsimp [q]
      linear_combination -(M 0 1 + M 1 0) / 2 * Complex.I_sq
    · change qmat q 1 1 = M 1 1
      rw [h₃]
      dsimp [q]
      linear_combination -(M 1 1 - M 0 0) / 2 * Complex.I_sq

private theorem anti_smul (c : ℂ) (w : ℂ × ℂ) :
    antipodal (c • w) = star c • antipodal w := by
  apply Prod.ext <;> simp [antipodal, smul_eq_mul, mul_comm]

private theorem anti_sq (w : ℂ × ℂ) : antipodal (antipodal w) = -w := by
  apply Prod.ext <;> simp [antipodal]

private theorem anti_free (w : ℂ × ℂ) (hw : w ≠ 0) (c : ℂ) :
    antipodal w ≠ c • w := by
  intro h
  have hs := anti_sq w
  rw [h, anti_smul, h, smul_smul] at hs
  have hp : star c * c + 1 ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp [Complex.mul_re, Complex.add_re] at hr
    nlinarith [sq_nonneg c.re, sq_nonneg c.im]
  apply hw
  have hz : (star c * c + 1) • w = 0 := by rw [add_smul, hs, one_smul, neg_add_cancel]
  exact (smul_eq_zero.mp hz).resolve_left hp

private def act (E : Type u) [AddCommGroup E] [Module ℂ E] :
    Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Module.End ℂ (E × E) where
  toFun := matAct
  map_zero' := by ext x <;> simp [matAct]
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Prod.ext <;> simp [matAct, Matrix.one_apply]
  map_add' A B := by
    apply LinearMap.ext
    intro x
    apply Prod.ext <;> simp [matAct, add_smul, add_add_add_comm]
  map_mul' A B := by
    apply LinearMap.ext
    intro x
    apply Prod.ext <;>
      simp [matAct, Matrix.mul_apply, Fin.sum_univ_two, add_smul, smul_add, mul_smul,
        add_add_add_comm]
  commutes' c := by
    apply LinearMap.ext
    intro x
    apply Prod.ext <;> simp [matAct, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]

private theorem j_smul {E : Type u} [AddCommGroup E] [Module ℂ E] (j : E →ₗ[ℝ] E)
    (hj : ∀ v, j (Complex.I • v) = -Complex.I • j v) (c : ℂ) (v : E) :
    j (c • v) = star c • j v := by
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hs : ∀ (r : ℝ) (x : E), (r : ℂ) • x = r • x := fun r x =>
    IsScalarTower.algebraMap_smul ℂ r x
  have h (a b : ℝ) :
      j (((a : ℂ) + (b : ℂ) * Complex.I) • v) =
        (star ((a : ℂ) + (b : ℂ) * Complex.I)) • j v := by
    change _ = (starRingEnd ℂ ((a : ℂ) + (b : ℂ) * Complex.I)) • j v
    rw [map_add, map_mul]
    rw [Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    simp only [add_smul, mul_smul, hs, map_add, map_smul, hj, neg_smul]
  exact hc.symm ▸ h c.re c.im

theorem OMA.solution : type_of% @OMA.S_mo_327621.main := by
  obtain ⟨hI, hJ, hK, hIJ, hJK, hKI⟩ := matrix_rel
  refine ⟨?_, ⟨hI, hJ, hK, hIJ, hJK, hKI, by rw [hIJ, hK]⟩,
    ⟨anti_smul, anti_sq, anti_free⟩, ?_⟩
  · exact ⟨AlgEquiv.ofBijective qmat qmat_bij⟩
  intro E _ _ n j hf hj hjj
  have hjc := j_smul j hj
  have ht : ∀ c : ℂ, ∀ x : E × E, tau j (c • x) = star c • tau j x := by
    intro c x
    apply Prod.ext <;> simp [tau, hjc, smul_neg]
  have hsq : ∀ x : E × E, tau j (tau j x) = x := by
    intro x
    apply Prod.ext <;> simp [tau, hjj]
  have hcomm : ∀ x : E × E, matAct matI (tau j x) = tau j (matAct matI x) ∧
      matAct matJ (tau j x) = tau j (matAct matJ x) ∧
      matAct matK (tau j x) = tau j (matAct matK x) := by
    intro x
    refine ⟨?_, ?_, ?_⟩ <;> apply Prod.ext <;>
      simp [matAct, matI, matJ, matK, tau, hj, neg_smul, smul_neg]
  refine ⟨⟨act E, fun _ => rfl⟩, ?_, ht, hsq, hcomm, ?_, ?_, ?_⟩
  · by_cases h : Module.rank ℂ E < ℵ₀
    · letI := Module.rank_lt_aleph0_iff.mp h
      rw [Module.finrank_prod, hf]
      omega
    · have hi := le_of_not_gt h
      have hz : Module.finrank ℂ E = 0 := Cardinal.toNat_eq_zero.mpr (Or.inr hi)
      have hp : ℵ₀ ≤ Module.rank ℂ (E × E) := by
        rw [rank_prod']
        exact hi.trans le_self_add
      have hzp : Module.finrank ℂ (E × E) = 0 := Cardinal.toNat_eq_zero.mpr (Or.inr hp)
      omega
  · let F (M : Matrix (Fin 2) (Fin 2) ℂ)
        (hM : ∀ x, matAct M (tau j x) = tau j (matAct M x)) :
        Module.End ℝ (fixedTau j) :=
      ((matAct M).restrictScalars ℝ).restrict (fun x hx => by
        change tau j x = x at hx
        change tau j (matAct M x) = matAct M x
        rw [← hM, hx])
    refine ⟨F matI (fun x => (hcomm x).1), F matJ (fun x => (hcomm x).2.1),
      F matK (fun x => (hcomm x).2.2), ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      apply LinearMap.ext
      intro x
      apply Subtype.ext
    · change matAct matI (matAct matI x.1) = -x.1
      have he := congrArg (fun A => act E A x.1) hI
      simp at he
      exact he
    · change matAct matJ (matAct matJ x.1) = -x.1
      have he := congrArg (fun A => act E A x.1) hJ
      simp at he
      exact he
    · change matAct matK (matAct matK x.1) = -x.1
      have he := congrArg (fun A => act E A x.1) hK
      simp at he
      exact he
    · change matAct matI (matAct matJ x.1) = matAct matK x.1
      have he := congrArg (fun A => act E A x.1) hIJ
      simp at he
      exact he
    · change matAct matJ (matAct matK x.1) = matAct matI x.1
      have he := congrArg (fun A => act E A x.1) hJK
      simp at he
      exact he
    · change matAct matK (matAct matI x.1) = matAct matJ x.1
      have he := congrArg (fun A => act E A x.1) hKI
      simp at he
      exact he
  · let e : E ≃ₗ[ℝ] fixedTau j :=
      { toFun := fun v => ⟨(v, j v), by change (-j (j v), j v) = (v, j v); simp [hjj]⟩
        invFun := fun x => x.1.1
        left_inv := fun _ => rfl
        right_inv := fun x => by
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · have h := congrArg Prod.snd (show tau j x.1 = x.1 from x.2)
            exact h
        map_add' := fun a b => Subtype.ext (Prod.ext rfl (j.map_add a b))
        map_smul' := fun r v => Subtype.ext (Prod.ext rfl (j.map_smul r v)) }
    rw [← e.finrank_eq, ← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex, hf]
    omega
  · intro w x hx
    change tau j x = x at hx
    have hx₁ := congrArg Prod.fst hx
    have hx₂ := congrArg Prod.snd hx
    change -j x.2 = x.1 at hx₁
    change j x.1 = x.2 at hx₂
    have hx₁' : j x.2 = -x.1 := neg_eq_iff_eq_neg.mp hx₁
    simp [ev, antipodal, hjc, hx₂, hx₁', neg_smul, smul_neg, add_comm]
