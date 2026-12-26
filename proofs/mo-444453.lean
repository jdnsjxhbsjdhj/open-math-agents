import OMAStatements.S_mo_444453
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_444453

theorem loop_mul {M : Type} [TopologicalSpace M] [Monoid M] [ContinuousMul M]
    (a b : Path (1 : M) 1) (h : ∀ t, a t * b t = 1) :
    (Path.refl (1 : M)).Homotopic (a.trans b) := by
  have F : (a.trans (Path.refl 1)).Homotopy a := Path.Homotopy.transRefl a
  have G : ((Path.refl 1).trans b).Homotopy b := Path.Homotopy.reflTrans b
  refine Path.Homotopic.symm ⟨⟨⟨⟨fun x => F x * G x, by fun_prop⟩, ?_, ?_⟩, ?_⟩⟩
  · intro t
    simp only [ContinuousMap.HomotopyWith.apply_zero, Path.coe_toContinuousMap, Path.trans_apply]
    split_ifs <;> simp
  · intro t
    simpa using h t
  · intro t x hx
    rcases hx with hx | hx
    · subst hx
      simp
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      simp

variable {S I : Type} [TopologicalSpace S] [Fintype I] [DecidableEq I]

theorem contMul : ContinuousMul (Matrix.orthogonalGroup I ℝ) :=
  ⟨Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)) _⟩

theorem bott_mul (J : C(S, CStr I)) (t : unitInterval) : bott J t * bott (oppose J) t = 1 := by
  ext1 s
  apply Subtype.ext
  have h : ∀ (c s : ℝ) (A : Matrix I I ℝ), (c • (1 : Matrix I I ℝ) + s • A) * (c • (1 : Matrix I I ℝ) + s • (-A)) =
      (c * c) • (1 : Matrix I I ℝ) - (s * s) • (A * A) := by
    intro c s A
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, mul_neg]
    module
  change (Real.cos (Real.pi * t) • (1 : Matrix I I ℝ) + Real.sin (Real.pi * t) • (J s).1) *
    (Real.cos (Real.pi * t) • (1 : Matrix I I ℝ) + Real.sin (Real.pi * t) • (-(J s).1)) = 1
  rw [h, (J s).2.2, smul_neg, sub_neg_eq_add, ← add_smul, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, one_smul]

theorem bott_homotopic {J J' : C(S, CStr I)} (h : J.Homotopic J') :
    (bott J).Homotopic (bott J') := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨⟨fun x => ⟨fun s => bottPt x.2 (H (x.1, s)), by unfold bottPt; fun_prop⟩, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    unfold bottPt Function.uncurry
    simp only [ContinuousMap.coe_mk]
    fun_prop
  · intro t
    ext1 s
    simp [bott]
  · intro t
    ext1 s
    simp [bott]
  · intro t x hx
    rcases hx with hx | hx
    · subst hx
      ext s i j
      simp [bottPt]
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      ext s i j
      simp [bott, bottPt]

theorem diff_congr {J J' K K' : C(S, CStr I)} (h : J.Homotopic J') (h' : K.Homotopic K') :
    diff J K = diff J' K' :=
  Path.Homotopic.Quotient.eq.2 ((bott_homotopic h).hcomp (bott_homotopic h').symm₂)

theorem diff_opp [LocallyCompactSpace S] (J K : C(S, CStr I)) :
    diff (oppose J) (oppose K) = (diff J K)⁻¹ := by
  haveI : ContinuousMul (Matrix.orthogonalGroup I ℝ) := contMul
  apply eq_inv_of_mul_eq_one_left
  symm
  refine Path.Homotopic.Quotient.eq.2 (loop_mul _ _ ?_)
  intro t
  simp only [Path.trans_apply]
  split_ifs
  · exact bott_mul _ _
  · exact bott_mul _ _

theorem const_homotopic (K L : CStr I) (h : K.1 * L.1 = -(L.1 * K.1)) :
    (oppose (ContinuousMap.const S K)).Homotopic (ContinuousMap.const S K) := by
  symm
  refine ⟨⟨⟨fun x => ⟨Real.cos (Real.pi * x.1) • K.1 + Real.sin (Real.pi * x.1) • L.1, ?_, ?_⟩, ?_⟩, ?_, ?_⟩⟩
  · rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, K.2.1, L.2.1]
    module
  · simp only [add_mul, mul_add, smul_mul_smul_comm, K.2.2, L.2.2, h]
    have := Real.cos_sq_add_sin_sq (Real.pi * x.1)
    trans (-(Real.cos (Real.pi * x.1) ^ 2 + Real.sin (Real.pi * x.1) ^ 2)) • (1 : Matrix I I ℝ)
    · module
    · rw [this]; simp
  · fun_prop
  · intro s
    apply Subtype.ext
    simp
  · intro s
    apply Subtype.ext
    simp [oppose, opp]

end OMA_Helpers

open OMA.S_mo_444453 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_444453.main := by
  refine ⟨?_, ?_⟩
  · intro S I _ _ _ _
    refine ⟨fun J J' K K' h h' => diff_congr h h', diff_opp, ?_⟩
    intro J K0 L0 h
    have key : diff (oppose J) (ContinuousMap.const S K0) = (diff J (ContinuousMap.const S K0))⁻¹ := by
      rw [← diff_opp]
      exact diff_congr (.refl _) (const_homotopic K0 L0 h).symm
    refine ⟨key, ?_⟩
    intro A _ f hf
    rw [key, map_inv]
    exact inv_eq_of_mul_eq_one_left (by rw [← sq]; exact hf)
  · intro I _ _
    have hA : ∀ A : Matrix (Fin 4) (Fin 4) ℝ, A.transpose = -A → A * A = -1 →
        (Matrix.kronecker A (1 : Matrix I I ℝ)).transpose = -(Matrix.kronecker A (1 : Matrix I I ℝ)) ∧
        Matrix.kronecker A (1 : Matrix I I ℝ) * Matrix.kronecker A (1 : Matrix I I ℝ) = -1 := by
      intro A h1 h2
      constructor
      · ext ⟨i, k⟩ ⟨j, l⟩
        have := congrFun (congrFun h1 i) j
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
        simp only [Matrix.kronecker, Matrix.transpose_apply, Matrix.neg_apply,
          Matrix.kroneckerMap_apply, this, Matrix.one_apply, eq_comm (a := l)]
        split_ifs <;> simp
      · unfold Matrix.kronecker
        rw [← Matrix.mul_kronecker_mul, h2, one_mul]
        ext ⟨i, k⟩ ⟨j, l⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.neg_apply, Matrix.one_apply, Prod.mk.injEq]
        by_cases h3 : i = j <;> by_cases h4 : k = l <;> simp [h3, h4]
    refine ⟨⟨Matrix.kronecker !![0,-1,0,0;1,0,0,0;0,0,0,-1;0,0,1,0] 1, hA _ ?_ ?_⟩,
      ⟨Matrix.kronecker !![0,0,-1,0;0,0,0,1;1,0,0,0;0,-1,0,0] 1, hA _ ?_ ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
    · unfold Matrix.kronecker
      simp only
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      ext ⟨i, k⟩ ⟨j, l⟩
      rw [Matrix.neg_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, ← neg_mul]
      congr 1
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
