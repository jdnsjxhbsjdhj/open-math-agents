import OMAStatements.S_mo_319265
import Mathlib

open OMA.S_mo_319265

theorem OMA.solution : type_of% @OMA.S_mo_319265.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Split exact sequence M ≃ₗ[R] N × ker r
    intro R M N _ _ _ _ _ r s hrs
    have hrs_apply : ∀ y : N, r (s y) = y := fun y => DFunLike.congr_fun hrs y
    let e : M ≃ₗ[R] N × LinearMap.ker r :=
      { toFun := fun m => (r m, ⟨m - s (r m), by
          rw [LinearMap.mem_ker, map_sub, hrs_apply, sub_self]⟩)
        invFun := fun p => s p.1 + p.2.val
        map_add' := fun m₁ m₂ => by
          apply Prod.ext
          · exact map_add r m₁ m₂
          · apply Subtype.ext
            simp only [map_add, Prod.snd_add, Submodule.coe_add]
            abel
        map_smul' := fun c m => by
          apply Prod.ext
          · exact map_smul r c m
          · apply Subtype.ext
            simp only [map_smul, Prod.smul_snd, Submodule.coe_smul_of_tower, RingHom.id_apply,
              smul_sub]
        left_inv := fun m => by
          dsimp
          abel
        right_inv := fun ⟨y, ⟨k, hk⟩⟩ => by
          rw [LinearMap.mem_ker] at hk
          apply Prod.ext
          · dsimp
            rw [map_add, hrs_apply, hk, add_zero]
          · apply Subtype.ext
            dsimp
            rw [map_add, hrs_apply, hk, add_zero]
            abel }
    exact ⟨e, fun _ => ⟨rfl, rfl⟩⟩
  · -- (2) APS suspended operator: Hermitian, square, invertibility for θ ≠ 0
    intro n A θ hA
    have hAh : A.conjTranspose = A := hA
    have hθconj : star (Complex.I * (θ : ℂ)) = -(Complex.I * (θ : ℂ)) := by
      simp [mul_comm]
    have hBc : (A - (Complex.I * (θ : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)).conjTranspose =
        A + (Complex.I * (θ : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [Matrix.conjTranspose_sub, hAh, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, hθconj, neg_smul, sub_neg_eq_add]
    have hCc : (A + (Complex.I * (θ : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)).conjTranspose =
        A - (Complex.I * (θ : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [Matrix.conjTranspose_add, hAh, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, hθconj, neg_smul, ← sub_eq_add_neg]
    have hsq1 : (A - (Complex.I * (θ : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (A + (Complex.I * (θ : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
        A * A + ((θ : ℂ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [sub_mul, mul_add, mul_add, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul, one_mul, smul_smul]
      have hI : (Complex.I * (θ : ℂ)) * (Complex.I * (θ : ℂ)) = -((θ : ℂ) ^ 2) := by
        calc (Complex.I * (θ : ℂ)) * (Complex.I * (θ : ℂ))
            = (Complex.I * Complex.I) * ((θ : ℂ) ^ 2) := by ring
          _ = -1 * ((θ : ℂ) ^ 2) := by rw [Complex.I_mul_I]
          _ = -((θ : ℂ) ^ 2) := by ring
      rw [hI, neg_smul]
      abel
    have hsq2 : (A + (Complex.I * (θ : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (A - (Complex.I * (θ : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
        A * A + ((θ : ℂ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [add_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul, one_mul, smul_smul]
      have hI : (Complex.I * (θ : ℂ)) * (Complex.I * (θ : ℂ)) = -((θ : ℂ) ^ 2) := by
        calc (Complex.I * (θ : ℂ)) * (Complex.I * (θ : ℂ))
            = (Complex.I * Complex.I) * ((θ : ℂ) ^ 2) := by ring
          _ = -1 * ((θ : ℂ) ^ 2) := by rw [Complex.I_mul_I]
          _ = -((θ : ℂ) ^ 2) := by ring
      rw [hI, neg_smul]
      abel
    have hDsq : apsSuspend A θ * apsSuspend A θ =
        Matrix.fromBlocks (A * A + ((θ : ℂ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ)) 0 0
          (A * A + ((θ : ℂ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
      unfold apsSuspend
      rw [Matrix.fromBlocks_multiply]
      simp [hsq1, hsq2]
    refine ⟨?_, hDsq, ?_⟩
    · change (apsSuspend A θ).conjTranspose = apsSuspend A θ
      unfold apsSuspend
      rw [Matrix.fromBlocks_conjTranspose]
      simp [hBc, hCc]
    · intro hθ v hv
      have hD2v : (apsSuspend A θ * apsSuspend A θ).mulVec v = 0 := by
        rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
      rw [hDsq] at hD2v
      have hpos : ∀ w : Fin n → ℂ, (A * A + ((θ : ℂ) ^ 2) • 1).mulVec w = 0 → w = 0 := by
        intro w hw
        have hdot : dotProduct (star w) ((A * A + ((θ : ℂ) ^ 2) • 1).mulVec w) = 0 := by
          rw [hw, dotProduct_zero]
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_add, dotProduct_smul, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec] at hdot
        have hst : Matrix.vecMul (star w) A = star (A.mulVec w) := by
          ext j
          simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
            star_sum, star_mul']
          refine Finset.sum_congr rfl fun i _ => ?_
          have hij : A i j = star (A j i) := by
            have := congrFun (congrFun hAh i) j
            simpa [Matrix.conjTranspose_apply] using this.symm
          rw [hij]
          ring
        rw [hst] at hdot
        have hre := congrArg Complex.re hdot
        simp only [Complex.add_re, Complex.zero_re] at hre
        have hsum1 : (dotProduct (star (A.mulVec w)) (A.mulVec w)).re =
            ∑ i : Fin n, ((A.mulVec w i).re ^ 2 + (A.mulVec w i).im ^ 2) := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
            Complex.mul_re, Complex.conj_re, Complex.conj_im]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hsum2 : (dotProduct (star w) w).re =
            ∑ i : Fin n, ((w i).re ^ 2 + (w i).im ^ 2) := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
            Complex.mul_re, Complex.conj_re, Complex.conj_im]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hsum2im : (dotProduct (star w) w).im = 0 := by
          simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.star_def,
            Complex.mul_im, Complex.conj_re, Complex.conj_im]
          refine Finset.sum_eq_zero fun i _ => by ring
        have hθsq : ((θ : ℂ) ^ 2) * dotProduct (star w) w =
            ((θ ^ 2 : ℝ) : ℂ) * dotProduct (star w) w := by push_cast; rfl
        rw [hsum1] at hre
        have hmul_re : ((θ : ℂ) ^ 2 • dotProduct (star w) w).re =
            θ ^ 2 * ∑ i : Fin n, ((w i).re ^ 2 + (w i).im ^ 2) := by
          rw [smul_eq_mul, hθsq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, hsum2]
        have hre' : (∑ i : Fin n, ((A.mulVec w i).re ^ 2 + (A.mulVec w i).im ^ 2)) +
            θ ^ 2 * ∑ i : Fin n, ((w i).re ^ 2 + (w i).im ^ 2) = 0 := by
          rwa [hmul_re] at hre
        have hnn1 : 0 ≤ ∑ i : Fin n, ((A.mulVec w i).re ^ 2 + (A.mulVec w i).im ^ 2) :=
          Finset.sum_nonneg fun i _ => by positivity
        have hnn2 : 0 ≤ ∑ i : Fin n, ((w i).re ^ 2 + (w i).im ^ 2) :=
          Finset.sum_nonneg fun i _ => by positivity
        have hθp : 0 < θ ^ 2 := by positivity
        have hsum0 : ∑ i : Fin n, ((w i).re ^ 2 + (w i).im ^ 2) = 0 := by nlinarith
        ext i
        have hi : (w i).re ^ 2 + (w i).im ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp hsum0 i (Finset.mem_univ i)
        apply Complex.ext <;> simp only [Pi.zero_apply, Complex.zero_re, Complex.zero_im] <;>
          nlinarith [sq_nonneg (w i).re, sq_nonneg (w i).im]
      have h1 : (A * A + ((θ : ℂ) ^ 2) • 1).mulVec (v ∘ Sum.inl) = 0 := by
        ext i
        have := congrFun hD2v (Sum.inl i)
        simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks] using this
      have h2 : (A * A + ((θ : ℂ) ^ 2) • 1).mulVec (v ∘ Sum.inr) = 0 := by
        ext i
        have := congrFun hD2v (Sum.inr i)
        simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks] using this
      have hv1 := hpos _ h1
      have hv2 := hpos _ h2
      ext x
      cases x with
      | inl i => exact congrFun hv1 i
      | inr i => exact congrFun hv2 i
  · -- (3) Hermitian matrices have real eigenvalues and zero finite-dim Fredholm index
    intro n A hA
    have hAh : A.conjTranspose = A := hA
    refine ⟨?_, by rw [hAh]⟩
    intro μ v hv heig
    have hd1 : dotProduct (star v) (A.mulVec v) = μ * dotProduct (star v) v := by
      rw [heig, dotProduct_smul, smul_eq_mul]
    have hd2 : dotProduct (star v) (A.mulVec v) = star μ * dotProduct (star v) v := by
      have : dotProduct (star (A.mulVec v)) v = dotProduct (star v) (A.mulVec v) := by
        simp only [dotProduct, Pi.star_apply, Matrix.mulVec, star_sum, star_mul',
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hij : star (A j i) = A i j := by
          have := congrFun (congrFun hAh i) j
          simpa [Matrix.conjTranspose_apply] using this
        rw [hij]
        ring
      rw [← this, heig, star_smul, smul_dotProduct, smul_eq_mul]
    have hnorm_ne : dotProduct (star v) v ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.zero_re] at hre
      have hpos : ∀ j ∈ Finset.univ, 0 ≤ (v j).re * (v j).re - -(v j).im * (v j).im :=
        fun j _ => by nlinarith [sq_nonneg (v j).re, sq_nonneg (v j).im]
      apply hv; ext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg hpos).mp hre i (Finset.mem_univ i)
      apply Complex.ext <;> simp only [Pi.zero_apply, Complex.zero_re, Complex.zero_im] <;>
        nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    have hμ : μ = star μ := mul_right_cancel₀ hnorm_ne (hd1.symm.trans hd2)
    have him := congrArg Complex.im hμ
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  · -- (4) Odd-class square vanishing and anticommuting square sum
    intro R _ h2 u v hu huv
    refine ⟨?_, ?_⟩
    · apply h2
      rw [two_mul]
      nth_rw 2 [hu]
      exact add_neg_cancel _
    · calc (u + v) * (u + v)
          = u * u + (u * v + v * u) + v * v := by noncomm_ring
        _ = u * u + (-(v * u) + v * u) + v * v := by rw [huv]
        _ = u * u + v * v := by simp
