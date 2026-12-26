import OMAReductions.R_mo_485683_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy


namespace OMA.P_mo_485683_R1_H3_R1_H4

private theorem extendRationalAction (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (u : ℚ → E ≃ₗᵢ[ℂ] E) (hZero : ∀ v, u 0 v = v)
    (hAdd : ∀ p q v, u (p + q) v = u p (u q v))
    (hCont : ∀ v, ContinuousAt (fun q => u q v) 0) :
    ∃ U : ℝ → E ≃ₗᵢ[ℂ] E, (∀ q : ℚ, ∀ v, U q v = u q v) ∧
      (∀ s t v, U (s + t) v = U s (U t v)) ∧ ∀ v, Continuous (fun t => U t v) := by
  let castQ : ℚ → ℝ := fun q => q
  have hd : DenseRange castQ := Rat.denseRange_cast
  have hi : IsUniformInducing castQ := Rat.isUniformEmbedding_coe_real.isUniformInducing
  let F (t : ℝ) (v : E) : E := (hi.isDenseInducing hd).extend (fun q => u q v) t
  have hUnif (v : E) : UniformContinuous (fun q => u q v) := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hh⟩ := Metric.continuousAt_iff.mp (hCont v) ε hε
    refine ⟨δ, hδ, fun p q hpq => ?_⟩
    have hClose : dist (p - q) 0 < δ := by
      simpa only [dist_eq_norm, sub_zero] using hpq
    calc
      dist (u p v) (u q v) = dist (u q (u (p - q) v)) (u q v) := by
        rw [← hAdd, show q + (p - q) = p by ring]
      _ = dist (u (p - q) v) v := (u q).isometry.dist_eq _ _
      _ < ε := by simpa only [hZero] using hh hClose
  have hEq (q : ℚ) (v : E) : F (castQ q) v = u q v :=
    uniformly_extend_of_ind hi hd (hUnif v) q
  have hContinuity (v : E) : Continuous (fun t => F t v) :=
    (uniformContinuous_uniformly_extend hi hd (hUnif v)).continuous
  have hFAdd (t : ℝ) (v w : E) : F t (v + w) = F t v + F t w := by
    refine hd.induction_on t (isClosed_eq (hContinuity (v + w)) ((hContinuity v).add (hContinuity w))) ?_
    intro q
    simp only [hEq, map_add]
  have hFSmul (t : ℝ) (c : ℂ) (v : E) : F t (c • v) = c • F t v := by
    refine hd.induction_on t (isClosed_eq (hContinuity (c • v)) ((hContinuity v).const_smul c)) ?_
    intro q
    simp only [hEq, map_smul]
  have hNorm (t : ℝ) (v : E) : ‖F t v‖ = ‖v‖ := by
    refine hd.induction_on t (isClosed_eq (hContinuity v).norm continuous_const) ?_
    intro q
    simp only [hEq, LinearIsometryEquiv.norm_map]
  have hSemiRat (q : ℚ) (t : ℝ) (v : E) : F (castQ q + t) v = u q (F t v) := by
    have hLeft : Continuous (fun x => F (castQ q + x) v) :=
      (hContinuity v).comp (continuous_const.add continuous_id)
    have hRight : Continuous (fun x => u q (F x v)) :=
      (u q).continuous.comp (hContinuity v)
    refine hd.induction_on t (isClosed_eq hLeft hRight) ?_
    intro p
    have hCast : castQ q + castQ p = castQ (q + p) := (Rat.cast_add q p).symm
    rw [hCast, hEq, hEq, hAdd]
  have hSemi (s t : ℝ) (v : E) : F (s + t) v = F s (F t v) := by
    have hLeft : Continuous (fun x => F (x + t) v) :=
      (hContinuity v).comp (continuous_id.add continuous_const)
    refine hd.induction_on s (isClosed_eq hLeft (hContinuity (F t v))) ?_
    intro q
    rw [hEq, hSemiRat]
  have hId (v : E) : F 0 v = v := by
    simpa only [castQ, Rat.cast_zero, hZero] using hEq 0 v
  let L (t : ℝ) : E →ₗᵢ[ℂ] E :=
    { toLinearMap := { toFun := F t, map_add' := hFAdd t, map_smul' := hFSmul t }
      norm_map' := hNorm t }
  have hSurj (t : ℝ) : Function.Surjective (L t) := by
    intro v
    refine ⟨F (-t) v, ?_⟩
    change F t (F (-t) v) = v
    rw [← hSemi, add_neg_cancel, hId]
  let U (t : ℝ) : E ≃ₗᵢ[ℂ] E := LinearIsometryEquiv.ofSurjective (L t) (hSurj t)
  exact ⟨U, hEq, hSemi, hContinuity⟩

end OMA.P_mo_485683_R1_H3_R1_H4


namespace OMA.P_mo_485683_R1_H3_R1_H4

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem continuousActionApply (U : ℝ → E ≃ₗᵢ[ℂ] E)
    (hU : ∀ v, Continuous (fun t => U t v)) (f : ℝ → E) (hf : Continuous f) :
    Continuous (fun t => U t (f t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δf, hfPos, hfNear⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (by positivity)
  obtain ⟨δu, huPos, huNear⟩ :=
    Metric.continuousAt_iff.mp (hU (f t)).continuousAt (ε / 2) (by positivity)
  refine ⟨min δf δu, lt_min hfPos huPos, fun s hs => ?_⟩
  have h1 := hfNear (hs.trans_le (min_le_left δf δu))
  have h2 := huNear (hs.trans_le (min_le_right δf δu))
  calc
    dist (U s (f s)) (U t (f t)) ≤
        dist (U s (f s)) (U s (f t)) + dist (U s (f t)) (U t (f t)) := dist_triangle _ _ _
    _ = dist (f s) (f t) + dist (U s (f t)) (U t (f t)) := by rw [(U s).isometry.dist_eq]
    _ < ε := by linarith

private def asOperator (u : E ≃ₗᵢ[ℂ] E) : E →L[ℂ] E :=
  u.toLinearIsometry.toContinuousLinearMap

variable [CompleteSpace E]
private theorem normalizesAllTimes (U : ℝ → E ≃ₗᵢ[ℂ] E)
    (hU : ∀ v, Continuous (fun t => U t v)) (K : VonNeumannAlgebra E)
    (hRat : ∀ q : ℚ, ∀ T ∈ K, asOperator (U q) * T * asOperator (U (-q)) ∈ K)
    (t : ℝ) (T : E →L[ℂ] E) (hT : T ∈ K) :
    asOperator (U t) * T * asOperator (U (-t)) ∈ K := by
  let C (t : ℝ) (S : E →L[ℂ] E) := asOperator (U t) * S * asOperator (U (-t))
  have hCont (ξ : E) : Continuous (fun t => C t T ξ) :=
    continuousActionApply U hU _ (T.continuous.comp ((hU ξ).comp continuous_neg))
  change C t T ∈ K
  rw [← SetLike.mem_coe, ← K.centralizer_centralizer, Set.mem_centralizer_iff]
  intro B hB
  ext ξ
  change B (C t T ξ) = C t T (B ξ)
  refine Rat.denseRange_cast.induction_on t
    (isClosed_eq (B.continuous.comp (hCont ξ)) (hCont (B ξ))) ?_
  intro q
  have hC : C (q : ℝ) T ∈ (K : Set (E →L[ℂ] E)) := by
    change C (q : ℝ) T ∈ K
    simpa only [C, Rat.cast_neg] using (hRat q T hT : _)
  exact congrArg (fun S : E →L[ℂ] E => S ξ) (Set.mem_centralizer_iff.mp hB _ hC).symm

end OMA.P_mo_485683_R1_H3_R1_H4

namespace OMA.P_mo_485683_R1_H3_R1_H4

open OMA.S_mo_485683
open scoped ENNReal InnerProductSpace

set_option maxHeartbeats 1500000 in
private theorem positiveData_of_rationalSpatial
    (G : Type) [Group G] (N : VonNeumannAlgebra (H G ℕ))
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (K : VonNeumannAlgebra E)
    (ρ : N.toStarSubalgebra ≃⋆ₐ[ℂ] K.toStarSubalgebra)
    (j : H G ℕ →ₗᵢ[ℂ] E)
    (hj : ∀ (T : N.toStarSubalgebra) (ξ : H G ℕ),
      j ((T : Op G ℕ) ξ) = (ρ T : E →L[ℂ] E) (j ξ))
    (u : ℚ → E ≃ₗᵢ[ℂ] E) (huZero : ∀ v, u 0 v = v)
    (huAdd : ∀ p q v, u (p + q) v = u p (u q v))
    (huCont : ∀ v, ContinuousAt (fun q => u q v) 0)
    (d : ℚ → N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)
    (hd : ∀ q (T : N.toStarSubalgebra),
      (u q).conjStarAlgEquiv (ρ T : E →L[ℂ] E) = (ρ (d q T) : E →L[ℂ] E)) :
    ∃ b : ℝ → N.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra,
      (∀ q : ℚ, ∀ T, b q T = d q T) ∧
      (∀ s t T, b (s + t) T = b s (b t T)) ∧
      ∀ (T : N.toStarSubalgebra) (v w : G × ℕ),
        ContinuousAt (fun t => ⟪basisVector v, (b t T : Op G ℕ) (basisVector w)⟫_ℂ) 1 := by
  obtain ⟨U, hCast, hAdd, hCont⟩ := extendRationalAction E u huZero huAdd huCont
  have hEq (q : ℚ) : U q = u q := LinearIsometryEquiv.ext (hCast q)
  have hZero (v : E) : U 0 v = v := by
    simpa only [Rat.cast_zero, huZero] using hCast 0 v
  have hInv (t : ℝ) (v : E) : (U t).symm v = U (-t) v := by
    apply (U t).injective
    rw [LinearIsometryEquiv.apply_symm_apply, ← hAdd, add_neg_cancel, hZero]
  let C (t : ℝ) := (U t).conjStarAlgEquiv
  have hEval (t : ℝ) (X : E →L[ℂ] E) (v : E) : C t X v = U t (X (U (-t) v)) := by
    change (U t).conjStarAlgEquiv X v = _
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hInv]
  have hOp (t : ℝ) (X : E →L[ℂ] E) :
      C t X = asOperator (U t) * X * asOperator (U (-t)) := by
    ext v
    exact hEval t X v
  have hOnRat (q : ℚ) (T : N.toStarSubalgebra) :
      C q (ρ T : E →L[ℂ] E) = (ρ (d q T) : E →L[ℂ] E) := by
    change (U q).conjStarAlgEquiv (ρ T : E →L[ℂ] E) = _
    rw [hEq, hd]
  have hMem (t : ℝ) (X : E →L[ℂ] E) (hX : X ∈ K) : C t X ∈ K := by
    rw [hOp]
    refine normalizesAllTimes U hCont K ?_ t X hX
    intro q Y hY
    have hY' : (ρ (ρ.symm ⟨Y, hY⟩) : E →L[ℂ] E) = Y :=
      congrArg Subtype.val (ρ.apply_symm_apply ⟨Y, hY⟩)
    rw [← hY', ← hOp, hOnRat]
    exact (ρ (d q (ρ.symm ⟨Y, hY⟩))).property
  let k (t : ℝ) : K.toStarSubalgebra →⋆ₐ[ℂ] K.toStarSubalgebra :=
    ((C t).toStarAlgHom.comp K.toStarSubalgebra.subtype).codRestrict K.toStarSubalgebra
      (fun X => hMem t X X.property)
  let b (t : ℝ) : N.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra :=
    ρ.symm.toStarAlgHom.comp ((k t).comp ρ.toStarAlgHom)
  have hB (t : ℝ) (T : N.toStarSubalgebra) :
      (ρ (b t T) : E →L[ℂ] E) = C t (ρ T : E →L[ℂ] E) := by
    change (ρ (ρ.symm (k t (ρ T))) : E →L[ℂ] E) = _
    rw [ρ.apply_symm_apply]
    rfl
  have hBRat (q : ℚ) (T : N.toStarSubalgebra) : b q T = d q T := by
    apply ρ.injective
    apply Subtype.ext
    change (ρ (b q T) : E →L[ℂ] E) = (ρ (d q T) : E →L[ℂ] E)
    rw [hB, hOnRat]
  have hSemi (s t : ℝ) (T : N.toStarSubalgebra) : b (s + t) T = b s (b t T) := by
    apply ρ.injective
    apply Subtype.ext
    change (ρ (b (s + t) T) : E →L[ℂ] E) = (ρ (b s (b t T)) : E →L[ℂ] E)
    rw [hB, hB, hB]
    ext v
    rw [hEval, hEval, hEval, hAdd, neg_add, add_comm (-s) (-t), hAdd]
  refine ⟨b, hBRat, hSemi, ?_⟩
  · intro T v w
    have hSOT : Continuous (fun t => (b t T : Op G ℕ) (basisVector w)) := by
      rw [j.isEmbedding.continuous_iff]
      have hfun (t : ℝ) :
          j ((b t T : Op G ℕ) (basisVector w)) =
          U t ((ρ T : E →L[ℂ] E) (U (-t) (j (basisVector w)))) := by
        rw [hj, hB, hEval]
      change Continuous (fun t => j ((b t T : Op G ℕ) (basisVector w)))
      simp_rw [hfun]
      exact
        continuousActionApply U hCont _ ((ρ T : E →L[ℂ] E).continuous.comp
          ((hCont (j (basisVector w))).comp continuous_neg))
    exact (continuous_const.inner hSOT).continuousAt

end OMA.P_mo_485683_R1_H3_R1_H4

theorem OMA.solution : OMA.R_mo_485683_R1_H3_R1.H4 := by
  intro G _ N E _ _ _ K ρ j u d hj hu0 huAdd huCont hd
  exact OMA.P_mo_485683_R1_H3_R1_H4.positiveData_of_rationalSpatial G N E K ρ j hj u hu0 huAdd huCont d hd
