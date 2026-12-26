import OMAStatements.S_mo_70727

open OMA.S_mo_70727


theorem OMA.solution : type_of% @OMA.S_mo_70727.main := by
  refine ⟨?_, ?_⟩
  · intro n m p q
    constructor
    · intro h
      set P : (Fin m → ℝ) →ₗ[ℝ] E n := Fintype.linearCombination ℝ p with hP
      set Q : (Fin m → ℝ) →ₗ[ℝ] E n := Fintype.linearCombination ℝ q with hQ
      have hn : ∀ c, ‖Q c‖ = ‖P c‖ := by
        intro c
        have e : inner ℝ (Q c) (Q c) = inner ℝ (P c) (P c) := by
          simp only [hP, hQ, Fintype.linearCombination_apply, sum_inner, inner_sum, real_inner_smul_left,
            real_inner_smul_right, h]
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, e]
      have hk : LinearMap.ker P ≤ LinearMap.ker Q := by
        intro c hc
        rw [LinearMap.mem_ker] at hc ⊢
        rw [← norm_eq_zero, hn, hc, norm_zero]
      set L : LinearMap.range P →ₗ[ℝ] E n :=
        (Submodule.liftQ (LinearMap.ker P) Q hk).comp P.quotKerEquivRange.symm.toLinearMap with hL
      have hLP : ∀ c, L ⟨P c, LinearMap.mem_range_self P c⟩ = Q c := by
        intro c
        have : P.quotKerEquivRange.symm ⟨P c, LinearMap.mem_range_self P c⟩ = Submodule.Quotient.mk c :=
          P.quotKerEquivRange_symm_apply_image c _
        simp [hL, this]
      have hiso : ∀ x, ‖L x‖ = ‖x‖ := by
        rintro ⟨x, c, rfl⟩
        rw [hLP, hn]
        rfl
      set Li : LinearMap.range P →ₗᵢ[ℝ] E n := ⟨L, hiso⟩
      refine ⟨Li.extend.toLinearIsometryEquiv rfl, fun i => ?_⟩
      have hp : P (Pi.single i 1) = p i := by simp [hP]
      have hq : Q (Pi.single i 1) = q i := by simp [hQ]
      have := Li.extend_apply ⟨P (Pi.single i 1), LinearMap.mem_range_self P _⟩
      change Li.extend (p i) = q i
      rw [← hp, ← hq]
      exact this.trans (hLP _)
    · rintro ⟨g, hg⟩ i j
      rw [← hg, ← hg, g.inner_map_map]
  · intro n m G
    constructor
    · rintro ⟨p, hp, hG⟩
      have e : G = Matrix.gram ℝ p := by
        ext i j; rw [Matrix.gram_apply, hG]
      refine ⟨e ▸ Matrix.posSemidef_gram ℝ p, ?_, fun i => ?_⟩
      · set A : Matrix (Fin (n + 1)) (Fin m) ℝ := Matrix.of fun k j => p j k with hA
        have : G = A.transpose * A := by
          ext i j
          rw [← hG, PiLp.inner_apply, Matrix.mul_apply]
          simp [hA, mul_comm]
        rw [this]
        exact (Matrix.rank_mul_le_right _ _).trans A.rank_le_height
      · rw [← hG, real_inner_self_eq_norm_sq, hp, one_pow]
    · rintro ⟨hpsd, hrank, hdiag⟩
      obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin m) (Fin m) ℝ, G = B.conjTranspose * B := by
        open scoped MatrixOrder in
        exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpsd.nonneg
      let v : Fin m → EuclideanSpace ℝ (Fin m) := fun j => WithLp.toLp 2 (fun k => B k j)
      have hv : ∀ i j, inner ℝ (v i) (v j) = G i j := by
        intro i j
        rw [hB, PiLp.inner_apply, Matrix.mul_apply]
        simp [v, mul_comm]
      set W := Submodule.span ℝ (Set.range v) with hW
      have hdim : Module.finrank ℝ W ≤ n + 1 := by
        have h1 : Module.finrank ℝ W = B.rank := by
          rw [B.rank_eq_finrank_span_cols]
          have : W = (Submodule.span ℝ (Set.range B.col)).map
              (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap := by
            rw [Submodule.map_span, ← Set.range_comp]
            rfl
          rw [this, LinearEquiv.finrank_map_eq]
        rw [h1, ← Matrix.rank_conjTranspose_mul_self, ← hB]
        exact hrank
      let b := stdOrthonormalBasis ℝ W
      let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
      let f : W →ₗ[ℝ] E n := b.toBasis.constr ℝ (fun k => e (Fin.castLE hdim k))
      have hf : Orthonormal ℝ (f ∘ b.toBasis) := by
        have : f ∘ b.toBasis = e ∘ Fin.castLE hdim := by
          funext k; simp only [Function.comp, f, Module.Basis.constr_basis]
        rw [this]
        exact e.orthonormal.comp _ (Fin.castLE_injective hdim)
      let fi : W →ₗᵢ[ℝ] E n := f.isometryOfOrthonormal (v := b.toBasis)
        (by rw [b.coe_toBasis]; exact b.orthonormal) hf
      let w : Fin m → W := fun j => ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
      have key : ∀ i j, inner ℝ (fi (w i)) (fi (w j)) = G i j := by
        intro i j
        rw [fi.inner_map_map]
        exact hv i j
      refine ⟨fun j => fi (w j), fun i => ?_, key⟩
      rw [norm_eq_sqrt_real_inner, key, hdiag, Real.sqrt_one]
