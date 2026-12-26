-- Credit: @bigdegenenergy
-- Credit: @longvvy
import OMAReductions.R_mo_375198_R1

namespace OMA.P_mo_375198_R1_H1

open OMA.S_mo_375198 OMA.R_mo_375198_R1 Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold

noncomputable section

private lemma contMDiff_fromAngles :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) TorusModel ∞ fromAngles :=
  (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
    (contMDiff_circleExp.comp contDiff_snd.contMDiff)

section LinearAlgebra

variable {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]

private lemma productInner_symm (g : SurfaceMetric S) (p : S × Circle)
    (v w : TangentSpace SurfaceCircleModel p) :
    productInner g p v w = productInner g p w v := by
  let D := mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2
  have h1 : g.inner p.1 v.1 w.1 = g.inner p.1 w.1 v.1 := g.symm p.1 v.1 w.1
  have h2 : @inner ℝ ℂ _ (D v.2) (D w.2) = @inner ℝ ℂ _ (D w.2) (D v.2) :=
    real_inner_comm (D w.2) (D v.2)
  exact congrArg₂ (· + ·) h1 h2

private lemma productInner_add_left (g : SurfaceMetric S) (p : S × Circle)
    (v₁ v₂ w : TangentSpace SurfaceCircleModel p) :
    productInner g p (v₁ + v₂) w = productInner g p v₁ w + productInner g p v₂ w := by
  let D := mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2
  have h1 : g.inner p.1 (v₁.1 + v₂.1) w.1 = g.inner p.1 v₁.1 w.1 + g.inner p.1 v₂.1 w.1 := by
    have := map_add (g.inner p.1) (v₁.1 : TangentSpace (𝓡 2) p.1) (v₂.1 : TangentSpace (𝓡 2) p.1)
    exact DFunLike.congr_fun this w.1
  have hD : (D (v₁.2 + v₂.2) : ℂ) = (D v₁.2 : ℂ) + (D v₂.2 : ℂ) :=
    map_add D (v₁.2 : TangentSpace (𝓡 1) p.2) (v₂.2 : TangentSpace (𝓡 1) p.2)
  have h2 : @inner ℝ ℂ _ (D (v₁.2 + v₂.2)) (D w.2) =
      @inner ℝ ℂ _ (D v₁.2) (D w.2) + @inner ℝ ℂ _ (D v₂.2) (D w.2) :=
    (congrArg (fun x : ℂ => @inner ℝ ℂ _ x (D w.2)) hD).trans
      (inner_add_left (𝕜 := ℝ) (D v₁.2 : ℂ) (D v₂.2 : ℂ) (D w.2 : ℂ))
  change g.inner p.1 (v₁.1 + v₂.1) w.1 + @inner ℝ ℂ _ (D (v₁.2 + v₂.2)) (D w.2) =
    (g.inner p.1 v₁.1 w.1 + @inner ℝ ℂ _ (D v₁.2) (D w.2)) +
    (g.inner p.1 v₂.1 w.1 + @inner ℝ ℂ _ (D v₂.2) (D w.2))
  linarith

private lemma productInner_add_right (g : SurfaceMetric S) (p : S × Circle)
    (v w₁ w₂ : TangentSpace SurfaceCircleModel p) :
    productInner g p v (w₁ + w₂) = productInner g p v w₁ + productInner g p v w₂ := by
  rw [productInner_symm, productInner_add_left, productInner_symm g p w₁ v,
    productInner_symm g p w₂ v]

private lemma productInner_smul_left (g : SurfaceMetric S) (p : S × Circle) (r : ℝ)
    (v w : TangentSpace SurfaceCircleModel p) :
    productInner g p (r • v) w = r * productInner g p v w := by
  let D := mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2
  have h1 : g.inner p.1 (r • v.1) w.1 = r * g.inner p.1 v.1 w.1 := by
    have := map_smul (g.inner p.1) r (v.1 : TangentSpace (𝓡 2) p.1)
    exact (DFunLike.congr_fun this w.1).trans (smul_eq_mul _ _)
  have hD : (D (r • v.2) : ℂ) = r • (D v.2 : ℂ) :=
    map_smul D r (v.2 : TangentSpace (𝓡 1) p.2)
  have h2 : @inner ℝ ℂ _ (D (r • v.2)) (D w.2) = r * @inner ℝ ℂ _ (D v.2) (D w.2) :=
    (congrArg (fun x : ℂ => @inner ℝ ℂ _ x (D w.2)) hD).trans
      (real_inner_smul_left (D v.2 : ℂ) (D w.2 : ℂ) r)
  change g.inner p.1 (r • v.1) w.1 + @inner ℝ ℂ _ (D (r • v.2)) (D w.2) =
    r * (g.inner p.1 v.1 w.1 + @inner ℝ ℂ _ (D v.2) (D w.2))
  linarith

private lemma productInner_smul_right (g : SurfaceMetric S) (p : S × Circle) (r : ℝ)
    (v w : TangentSpace SurfaceCircleModel p) :
    productInner g p v (r • w) = r * productInner g p v w := by
  rw [productInner_symm, productInner_smul_left, productInner_symm]

private lemma det_clm_prod_real (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := (LinearEquiv.finTwoArrow ℝ ℝ).symm
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := (Pi.basisFun ℝ (Fin 2)).map e.symm
  have hb0 : b 0 = (1, 0) := by
    simp [b, e, LinearEquiv.finTwoArrow]
  have hb1 : b 1 = (0, 1) := by
    simp [b, e, LinearEquiv.finTwoArrow]
  have hcoord : ∀ x : ℝ × ℝ, b.repr x 0 = x.1 ∧ b.repr x 1 = x.2 := by
    intro x
    simp [b, e, LinearEquiv.finTwoArrow]
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hb0, hb1,
    (hcoord (L (1, 0))).1, (hcoord (L (1, 0))).2,
    (hcoord (L (0, 1))).1, (hcoord (L (0, 1))).2]

private lemma areaElement_comp (g : SurfaceMetric S) (p : S × Circle)
    (D : (ℝ × ℝ) →L[ℝ] TangentSpace SurfaceCircleModel p)
    (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    Real.sqrt
      (productInner g p (D (L (1, 0))) (D (L (1, 0))) *
        productInner g p (D (L (0, 1))) (D (L (0, 1))) -
        productInner g p (D (L (1, 0))) (D (L (0, 1))) ^ 2) =
      |L.det| * Real.sqrt
        (productInner g p (D (1, 0)) (D (1, 0)) *
          productInner g p (D (0, 1)) (D (0, 1)) -
          productInner g p (D (1, 0)) (D (0, 1)) ^ 2) := by
  let a := (L (1, 0)).1
  let c := (L (1, 0)).2
  let b := (L (0, 1)).1
  let d := (L (0, 1)).2
  have hL1 : L (1, 0) = a • (1, 0) + c • (0, 1) := by
    ext <;> simp [a, c]
  have hL2 : L (0, 1) = b • (1, 0) + d • (0, 1) := by
    ext <;> simp [b, d]
  have hD1 : D (L (1, 0)) = a • D (1, 0) + c • D (0, 1) := by
    rw [hL1, map_add, map_smul, map_smul]
  have hD2 : D (L (0, 1)) = b • D (1, 0) + d • D (0, 1) := by
    rw [hL2, map_add, map_smul, map_smul]
  have h11 : productInner g p (D (L (1, 0))) (D (L (1, 0))) =
      a ^ 2 * productInner g p (D (1, 0)) (D (1, 0)) +
      2 * a * c * productInner g p (D (1, 0)) (D (0, 1)) +
      c ^ 2 * productInner g p (D (0, 1)) (D (0, 1)) := by
    rw [hD1, productInner_add_left, productInner_add_right, productInner_add_right,
      productInner_smul_left, productInner_smul_left, productInner_smul_left,
      productInner_smul_left, productInner_smul_right, productInner_smul_right,
      productInner_smul_right, productInner_smul_right,
      productInner_symm g p (D (0, 1)) (D (1, 0))]
    ring
  have h22 : productInner g p (D (L (0, 1))) (D (L (0, 1))) =
      b ^ 2 * productInner g p (D (1, 0)) (D (1, 0)) +
      2 * b * d * productInner g p (D (1, 0)) (D (0, 1)) +
      d ^ 2 * productInner g p (D (0, 1)) (D (0, 1)) := by
    rw [hD2, productInner_add_left, productInner_add_right, productInner_add_right,
      productInner_smul_left, productInner_smul_left, productInner_smul_left,
      productInner_smul_left, productInner_smul_right, productInner_smul_right,
      productInner_smul_right, productInner_smul_right,
      productInner_symm g p (D (0, 1)) (D (1, 0))]
    ring
  have h12 : productInner g p (D (L (1, 0))) (D (L (0, 1))) =
      a * b * productInner g p (D (1, 0)) (D (1, 0)) +
      (a * d + b * c) * productInner g p (D (1, 0)) (D (0, 1)) +
      c * d * productInner g p (D (0, 1)) (D (0, 1)) := by
    rw [hD1, hD2, productInner_add_left, productInner_add_right, productInner_add_right,
      productInner_smul_left, productInner_smul_left, productInner_smul_left,
      productInner_smul_left, productInner_smul_right, productInner_smul_right,
      productInner_smul_right, productInner_smul_right,
      productInner_symm g p (D (0, 1)) (D (1, 0))]
    ring
  have hdet : L.det = a * d - b * c := det_clm_prod_real L
  have halg :
      productInner g p (D (L (1, 0))) (D (L (1, 0))) *
        productInner g p (D (L (0, 1))) (D (L (0, 1))) -
        productInner g p (D (L (1, 0))) (D (L (0, 1))) ^ 2 =
      L.det ^ 2 *
        (productInner g p (D (1, 0)) (D (1, 0)) *
          productInner g p (D (0, 1)) (D (0, 1)) -
          productInner g p (D (1, 0)) (D (0, 1)) ^ 2) := by
    rw [h11, h22, h12, hdet]
    ring
  rw [halg, Real.sqrt_mul (sq_nonneg L.det), Real.sqrt_sq_eq_abs]

end LinearAlgebra

section CircleAngles

private def angle02pi (z : Circle) : ℝ :=
  Complex.arg (-(z : ℂ)) + Real.pi

private def toAngles (p : Circle × Circle) : ℝ × ℝ :=
  (angle02pi p.1, angle02pi p.2)

private def openSquare : Set (ℝ × ℝ) :=
  Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi)

private def openTorus : Set (Circle × Circle) :=
  {z : Circle | z ≠ 1} ×ˢ {z : Circle | z ≠ 1}

private lemma neg_coe_mem_slitPlane {z : Circle} (hz : z ≠ 1) :
    (-(z : ℂ)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  rcases h with ⟨hre, him⟩
  simp only [Complex.neg_re, Complex.neg_im, neg_nonpos, neg_eq_zero] at hre him
  have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have hn : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
    have hsq := Complex.normSq_eq_norm_sq (z : ℂ)
    rw [hn, one_pow, Complex.normSq_apply] at hsq
    nlinarith
  rw [him] at hnorm
  have hre1 : (z : ℂ).re = 1 := by nlinarith
  apply hz
  apply Subtype.ext
  apply Complex.ext
  · simpa using hre1
  · simpa using him

private lemma angle02pi_mem_Ioo {z : Circle} (hz : z ≠ 1) :
    angle02pi z ∈ Ioo 0 (2 * Real.pi) := by
  have hslit := neg_coe_mem_slitPlane hz
  have h1 : -Real.pi < Complex.arg (-(z : ℂ)) := Complex.neg_pi_lt_arg _
  have h2 : Complex.arg (-(z : ℂ)) < Real.pi :=
    Complex.arg_lt_pi_iff.mpr (by
      rw [Complex.mem_slitPlane_iff] at hslit
      rcases hslit with hre | him
      · exact Or.inl (le_of_lt hre)
      · exact Or.inr him)
  exact ⟨by unfold angle02pi; linarith, by unfold angle02pi; linarith⟩

private lemma circleExp_pi : Circle.exp Real.pi = -1 := by
  apply Subtype.ext
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

private lemma circleExp_angle02pi (z : Circle) :
    Circle.exp (angle02pi z) = z := by
  unfold angle02pi
  rw [Circle.exp_add, circleExp_pi]
  have harg : Circle.exp (Complex.arg (-(z : ℂ))) = -z := by
    simpa [Circle.coe_neg] using Circle.exp_arg (-z)
  rw [harg]
  simp

private lemma circleExp_ne_one {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    Circle.exp θ ≠ 1 := by
  intro h
  have h0 : Circle.exp θ = Circle.exp 0 := by simpa using h
  rw [Circle.exp_eq_exp] at h0
  rcases h0 with ⟨m, hm⟩
  rw [zero_add] at hm
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) * (2 * Real.pi) := by linarith [hθ.1]
    nlinarith
  have hm_lt : (m : ℝ) < 1 := by
    have : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [hθ.2]
    nlinarith
  have hm1 : (1 : ℤ) ≤ m := by
    have : (0 : ℤ) < m := by exact_mod_cast hm_pos
    omega
  have hm0 : m < 1 := by exact_mod_cast hm_lt
  omega

private lemma angle02pi_circleExp {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    angle02pi (Circle.exp θ) = θ := by
  unfold angle02pi
  have hneg : -(Circle.exp θ : ℂ) = (Circle.exp (θ - Real.pi) : ℂ) := by
    rw [Circle.exp_sub, circleExp_pi]
    simp [div_neg, div_one]
  rw [hneg, Circle.arg_exp (by linarith [hθ.1]) (by linarith [hθ.2])]
  ring

private lemma contMDiffAt_angle02pi {z : Circle} (hz : z ≠ 1) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ angle02pi z := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have heq : angle02pi = fun w : Circle => Complex.imCLM (Complex.log (-(w : ℂ))) + Real.pi := by
    ext w
    simp [angle02pi, Complex.log_im]
  rw [heq]
  have hlog : ContDiffAt ℝ ∞ Complex.log (-(z : ℂ)) :=
    (Complex.contDiffAt_log (neg_coe_mem_slitPlane hz)).restrict_scalars ℝ
  have houter : ContDiffAt ℝ ∞ (fun c : ℂ => Complex.imCLM (Complex.log (-c)) + Real.pi) (z : ℂ) :=
    ((Complex.imCLM.contDiff.contDiffAt.comp (-(z : ℂ)) hlog).comp (z : ℂ)
      contDiff_neg.contDiffAt).add contDiffAt_const
  exact houter.contMDiffAt.comp z (contMDiff_coe_sphere z)

private lemma contMDiffAt_toAngles {p : Circle × Circle} (hp : p ∈ openTorus) :
    ContMDiffAt TorusModel 𝓘(ℝ, ℝ × ℝ) ∞ toAngles p := by
  have h1 : ContMDiffAt TorusModel 𝓘(ℝ, ℝ) ∞ (fun q : Circle × Circle => angle02pi q.1) p :=
    (contMDiffAt_angle02pi hp.1).comp p contMDiffAt_fst
  have h2 : ContMDiffAt TorusModel 𝓘(ℝ, ℝ) ∞ (fun q : Circle × Circle => angle02pi q.2) p :=
    (contMDiffAt_angle02pi hp.2).comp p contMDiffAt_snd
  exact h1.prodMk_space h2

private lemma fromAngles_mem_openTorus {a : ℝ × ℝ} (ha : a ∈ openSquare) :
    fromAngles a ∈ openTorus :=
  ⟨circleExp_ne_one ha.1, circleExp_ne_one ha.2⟩

private lemma toAngles_mem_openSquare {p : Circle × Circle} (hp : p ∈ openTorus) :
    toAngles p ∈ openSquare :=
  ⟨angle02pi_mem_Ioo hp.1, angle02pi_mem_Ioo hp.2⟩

private lemma fromAngles_toAngles (p : Circle × Circle) :
    fromAngles (toAngles p) = p := by
  ext <;> simp [fromAngles, toAngles, circleExp_angle02pi]

private lemma toAngles_fromAngles {a : ℝ × ℝ} (ha : a ∈ openSquare) :
    toAngles (fromAngles a) = a := by
  ext <;> simp [fromAngles, toAngles, angle02pi_circleExp ha.1, angle02pi_circleExp ha.2]

private lemma isOpen_openSquare : IsOpen openSquare :=
  isOpen_Ioo.prod isOpen_Ioo

private lemma isOpen_openTorus : IsOpen openTorus :=
  (isClosed_singleton (x := (1 : Circle))).isOpen_compl.prod
    (isClosed_singleton (x := (1 : Circle))).isOpen_compl

end CircleAngles

section NullSet

private lemma volume_openSquare_ae_eq_Icc :
    openSquare =ᵐ[volume] (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · have hsub : openSquare ⊆ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi) :=
      prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
    have hemp : openSquare \ (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) = ∅ :=
      eq_empty_of_forall_notMem (fun _ hx => hx.2 (hsub hx.1))
    rw [hemp, measure_empty]
  · have hsub : (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) \ openSquare ⊆
        (({0, 2 * Real.pi} : Set ℝ) ×ˢ univ) ∪ (univ ×ˢ ({0, 2 * Real.pi} : Set ℝ)) := by
      rintro ⟨x, y⟩ ⟨⟨⟨hx0, hx2⟩, ⟨hy0, hy2⟩⟩, hnot⟩
      simp only [openSquare, mem_prod, mem_Ioo, not_and_or, not_lt] at hnot
      rcases hnot with (h | h) | (h | h)
      · exact Or.inl ⟨Or.inl (le_antisymm h hx0), mem_univ _⟩
      · exact Or.inl ⟨Or.inr (le_antisymm hx2 h), mem_univ _⟩
      · exact Or.inr ⟨mem_univ _, Or.inl (le_antisymm h hy0)⟩
      · exact Or.inr ⟨mem_univ _, Or.inr (le_antisymm hy2 h)⟩
    have hfin : volume ({0, 2 * Real.pi} : Set ℝ) = 0 :=
      (Set.toFinite _).measure_zero volume
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp [hfin]
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp [hfin]

private lemma volume_diff_preimage_openTorus
    (φ : Diffeomorph TorusModel TorusModel (Circle × Circle) (Circle × Circle) ∞) :
    volume (openSquare \ (openSquare ∩ fromAngles ⁻¹' (φ ⁻¹' openTorus))) = 0 := by
  let S₁ : Set (ℝ × ℝ) := openSquare ∩ fromAngles ⁻¹' (φ ⁻¹' ({1} ×ˢ univ))
  let S₂ : Set (ℝ × ℝ) := openSquare ∩ fromAngles ⁻¹' (φ ⁻¹' (univ ×ˢ {1}))
  have hsub : openSquare \ (openSquare ∩ fromAngles ⁻¹' (φ ⁻¹' openTorus)) ⊆ S₁ ∪ S₂ := by
    intro a ha
    rcases ha with ⟨haQ, hnot⟩
    have hnotT : φ (fromAngles a) ∉ openTorus := fun hT => hnot ⟨haQ, hT⟩
    simp only [openTorus, mem_prod, mem_ofPred_eq, not_and_or, not_not] at hnotT
    rcases hnotT with h1 | h2
    · exact Or.inl ⟨haQ, ⟨h1, mem_univ _⟩⟩
    · exact Or.inr ⟨haQ, ⟨mem_univ _, h2⟩⟩
  have hS₁ : volume S₁ = 0 := by
    let F₁ : ℝ × ℝ → ℝ × ℝ := fun x => toAngles (φ.symm (1, Circle.exp x.1))
    let W₁ : Set (ℝ × ℝ) := {x : ℝ × ℝ | φ.symm (1, Circle.exp x.1) ∈ openTorus} ∩ (univ ×ˢ {0})
    have hW₁_null : volume W₁ = 0 := by
      refine measure_mono_null inter_subset_right ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp
    have hF₁_diff : DifferentiableOn ℝ F₁ W₁ := by
      intro x hx
      have hcurve : ContMDiff 𝓘(ℝ, ℝ × ℝ) TorusModel ∞
          (fun y : ℝ × ℝ => φ.symm (1, Circle.exp y.1)) :=
        φ.symm.contMDiff.comp
          (contMDiff_const.prodMk (contMDiff_circleExp.comp contDiff_fst.contMDiff))
      have hcmd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ F₁ x :=
        (contMDiffAt_toAngles hx.1).comp x (hcurve x)
      exact ((contMDiffAt_iff_contDiffAt.mp hcmd).differentiableAt (by simp)).differentiableWithinAt
    have hS₁_sub : S₁ ⊆ F₁ '' W₁ := by
      intro a ha
      rcases ha with ⟨haQ, h1, _⟩
      let t : ℝ := Complex.arg ((φ (fromAngles a)).2 : ℂ)
      have hpair : ((1 : Circle), Circle.exp t) = φ (fromAngles a) := by
        apply Prod.ext
        · exact h1.symm
        · exact Circle.exp_arg (φ (fromAngles a)).2
      have hsymm : φ.symm (1, Circle.exp t) = fromAngles a := by
        rw [hpair, φ.symm_apply_apply]
      refine ⟨(t, 0), ⟨?_, mem_univ _, rfl⟩, ?_⟩
      · simpa [hsymm] using fromAngles_mem_openTorus haQ
      · simp [F₁, hsymm, toAngles_fromAngles haQ]
    exact measure_mono_null hS₁_sub
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hF₁_diff hW₁_null)
  have hS₂ : volume S₂ = 0 := by
    let F₂ : ℝ × ℝ → ℝ × ℝ := fun x => toAngles (φ.symm (Circle.exp x.1, 1))
    let W₂ : Set (ℝ × ℝ) := {x : ℝ × ℝ | φ.symm (Circle.exp x.1, 1) ∈ openTorus} ∩ (univ ×ˢ {0})
    have hW₂_null : volume W₂ = 0 := by
      refine measure_mono_null inter_subset_right ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp
    have hF₂_diff : DifferentiableOn ℝ F₂ W₂ := by
      intro x hx
      have hcurve : ContMDiff 𝓘(ℝ, ℝ × ℝ) TorusModel ∞
          (fun y : ℝ × ℝ => φ.symm (Circle.exp y.1, 1)) :=
        φ.symm.contMDiff.comp
          ((contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk contMDiff_const)
      have hcmd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ F₂ x :=
        (contMDiffAt_toAngles hx.1).comp x (hcurve x)
      exact ((contMDiffAt_iff_contDiffAt.mp hcmd).differentiableAt (by simp)).differentiableWithinAt
    have hS₂_sub : S₂ ⊆ F₂ '' W₂ := by
      intro a ha
      rcases ha with ⟨haQ, _, h2⟩
      let t : ℝ := Complex.arg ((φ (fromAngles a)).1 : ℂ)
      have hpair : (Circle.exp t, (1 : Circle)) = φ (fromAngles a) := by
        apply Prod.ext
        · exact Circle.exp_arg (φ (fromAngles a)).1
        · exact h2.symm
      have hsymm : φ.symm (Circle.exp t, 1) = fromAngles a := by
        rw [hpair, φ.symm_apply_apply]
      refine ⟨(t, 0), ⟨?_, mem_univ _, rfl⟩, ?_⟩
      · simpa [hsymm] using fromAngles_mem_openTorus haQ
      · simp [F₂, hsymm, toAngles_fromAngles haQ]
    exact measure_mono_null hS₂_sub
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hF₂_diff hW₂_null)
  exact measure_mono_null hsub (measure_union_null hS₁ hS₂)

private lemma preimage_openTorus_ae_eq_Icc
    (φ : Diffeomorph TorusModel TorusModel (Circle × Circle) (Circle × Circle) ∞) :
    (openSquare ∩ fromAngles ⁻¹' (φ ⁻¹' openTorus) : Set (ℝ × ℝ)) =ᵐ[volume]
      (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) := by
  have h1 : (openSquare ∩ fromAngles ⁻¹' (φ ⁻¹' openTorus) : Set (ℝ × ℝ)) =ᵐ[volume]
      openSquare := by
    rw [ae_eq_set]
    refine ⟨?_, volume_diff_preimage_openTorus φ⟩
    have hemp : (openSquare ∩ fromAngles ⁻¹' (φ ⁻¹' openTorus) : Set (ℝ × ℝ)) \ openSquare = ∅ :=
      eq_empty_of_forall_notMem (fun _ hx => hx.2 hx.1.1)
    rw [hemp, measure_empty]
  exact h1.trans volume_openSquare_ae_eq_Icc

end NullSet

section AreaInvariance

variable {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]

private def areaIntegrand (g : SurfaceMetric S) (f : Circle × Circle → S × Circle)
    (a : ℝ × ℝ) : ℝ :=
  let p := f (fromAngles a)
  let D := mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (f ∘ fromAngles) a
  let v := D (1, 0)
  let w := D (0, 1)
  Real.sqrt (productInner g p v v * productInner g p w w - productInner g p v w ^ 2)

private lemma torusArea_comp_isometry (g : SurfaceMetric S)
    (A : Diffeomorph SurfaceCircleModel SurfaceCircleModel (S × Circle) (S × Circle) ∞)
    (hA_iso : ∀ p v w,
      let D := mfderiv SurfaceCircleModel SurfaceCircleModel A p
      productInner g (A p) (D v) (D w) = productInner g p v w)
    (f : Circle × Circle → S × Circle)
    (hf : ContMDiff TorusModel SurfaceCircleModel ∞ f) :
    torusArea g (A ∘ f) = torusArea g f := by
  unfold torusArea
  congr 1
  ext a
  have hfa : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (f ∘ fromAngles) a :=
    (hf.comp contMDiff_fromAngles).mdifferentiableAt (by simp)
  have hA : MDifferentiableAt SurfaceCircleModel SurfaceCircleModel A (f (fromAngles a)) :=
    A.contMDiff.mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((A ∘ f) ∘ fromAngles) a =
      (mfderiv SurfaceCircleModel SurfaceCircleModel A (f (fromAngles a))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (f ∘ fromAngles) a) := by
    change mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (A ∘ (f ∘ fromAngles)) a = _
    exact mfderiv_comp a hA hfa
  let e1 : TangentSpace 𝓘(ℝ, ℝ × ℝ) a := (1, 0)
  let e2 : TangentSpace 𝓘(ℝ, ℝ × ℝ) a := (0, 1)
  have hv : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((A ∘ f) ∘ fromAngles) a e1 =
      mfderiv SurfaceCircleModel SurfaceCircleModel A (f (fromAngles a))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (f ∘ fromAngles) a e1) :=
    DFunLike.congr_fun hcomp e1
  have hw : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((A ∘ f) ∘ fromAngles) a e2 =
      mfderiv SurfaceCircleModel SurfaceCircleModel A (f (fromAngles a))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (f ∘ fromAngles) a e2) :=
    DFunLike.congr_fun hcomp e2
  dsimp only [Function.comp_apply]
  change Real.sqrt (productInner g (A (f (fromAngles a)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((A ∘ f) ∘ fromAngles) a e1)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((A ∘ f) ∘ fromAngles) a e1) *
    productInner g (A (f (fromAngles a)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((A ∘ f) ∘ fromAngles) a e2)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((A ∘ f) ∘ fromAngles) a e2) -
    productInner g (A (f (fromAngles a)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((A ∘ f) ∘ fromAngles) a e1)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((A ∘ f) ∘ fromAngles) a e2) ^ 2) = _
  rw [hv, hw, hA_iso, hA_iso, hA_iso]

private lemma torusArea_comp_diffeo (g : SurfaceMetric S)
    (h : Circle × Circle → S × Circle)
    (hh : ContMDiff TorusModel SurfaceCircleModel ∞ h)
    (φ : Diffeomorph TorusModel TorusModel (Circle × Circle) (Circle × Circle) ∞) :
    torusArea g (h ∘ φ) = torusArea g h := by
  let U : Set (ℝ × ℝ) := openSquare ∩ fromAngles ⁻¹' (φ ⁻¹' openTorus)
  let V : Set (ℝ × ℝ) := openSquare ∩ fromAngles ⁻¹' (φ.symm ⁻¹' openTorus)
  let ψ : ℝ × ℝ → ℝ × ℝ := toAngles ∘ φ ∘ fromAngles
  let ψ_inv : ℝ × ℝ → ℝ × ℝ := toAngles ∘ φ.symm ∘ fromAngles
  have hU_open : IsOpen U :=
    isOpen_openSquare.inter
      ((isOpen_openTorus.preimage φ.continuous).preimage contMDiff_fromAngles.continuous)
  have hU_ae : U =ᵐ[volume] (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) :=
    preimage_openTorus_ae_eq_Icc φ
  have hV_ae : V =ᵐ[volume] (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) :=
    preimage_openTorus_ae_eq_Icc φ.symm
  have hψ_fromAngles : ∀ a ∈ U, fromAngles (ψ a) = φ (fromAngles a) := by
    intro a _
    exact fromAngles_toAngles (φ (fromAngles a))
  have hψ_maps : MapsTo ψ U V := by
    intro a ha
    refine ⟨toAngles_mem_openSquare ha.2, ?_⟩
    show φ.symm (fromAngles (ψ a)) ∈ openTorus
    rw [hψ_fromAngles a ha, φ.symm_apply_apply]
    exact fromAngles_mem_openTorus ha.1
  have hψ_inv_maps : MapsTo ψ_inv V U := by
    intro b hb
    refine ⟨toAngles_mem_openSquare hb.2, ?_⟩
    show φ (fromAngles (ψ_inv b)) ∈ openTorus
    dsimp only [ψ_inv, Function.comp_apply]
    rw [fromAngles_toAngles, φ.apply_symm_apply]
    exact fromAngles_mem_openTorus hb.1
  have hψ_left : ∀ a ∈ U, ψ_inv (ψ a) = a := by
    intro a ha
    dsimp only [ψ_inv, Function.comp_apply]
    rw [hψ_fromAngles a ha, φ.symm_apply_apply, toAngles_fromAngles ha.1]
  have hψ_right : ∀ b ∈ V, ψ (ψ_inv b) = b := by
    intro b hb
    dsimp only [ψ, ψ_inv, Function.comp_apply]
    rw [fromAngles_toAngles, φ.apply_symm_apply, toAngles_fromAngles hb.1]
  have hψ_img : ψ '' U = V := by
    apply Subset.antisymm
    · exact hψ_maps.image_subset
    · intro b hb
      exact ⟨ψ_inv b, hψ_inv_maps hb, hψ_right b hb⟩
  have hψ_inj : InjOn ψ U := by
    intro a₁ ha₁ a₂ ha₂ heq
    rw [← hψ_left a₁ ha₁, ← hψ_left a₂ ha₂, heq]
  have hψ_diff : ∀ a ∈ U, DifferentiableAt ℝ ψ a := by
    intro a ha
    have hcmd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ ψ a :=
      (contMDiffAt_toAngles ha.2).comp a ((φ.contMDiff.comp contMDiff_fromAngles) a)
    exact (contMDiffAt_iff_contDiffAt.mp hcmd).differentiableAt (by simp)
  have hψ_fderiv : ∀ a ∈ U, HasFDerivWithinAt ψ (fderiv ℝ ψ a) U a :=
    fun a ha => (hψ_diff a ha).hasFDerivAt.hasFDerivWithinAt
  have hintegrand : ∀ a ∈ U,
      |(fderiv ℝ ψ a).det| • areaIntegrand g h (ψ a) = areaIntegrand g (h ∘ φ) a := by
    intro a ha
    have hev : (h ∘ φ) ∘ fromAngles =ᶠ[nhds a] (h ∘ fromAngles) ∘ ψ := by
      filter_upwards [hU_open.mem_nhds ha] with x hx
      simp only [Function.comp_apply, hψ_fromAngles x hx]
    have hmf_eq : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ φ) ∘ fromAngles) a =
        mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ fromAngles) ∘ ψ) a :=
      hev.mfderiv_eq
    have h_diff_h : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (h ∘ fromAngles) (ψ a) :=
      (hh.comp contMDiff_fromAngles).mdifferentiableAt (by simp)
    have h_diff_ψ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ψ a :=
      (hψ_diff a ha).mdifferentiableAt
    have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ fromAngles) ∘ ψ) a =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (h ∘ fromAngles) (ψ a)).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ψ a) :=
      mfderiv_comp a h_diff_h h_diff_ψ
    have hmf_ψ : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ψ a = fderiv ℝ ψ a :=
      mfderiv_eq_fderiv
    have hp_eq : (h ∘ φ) (fromAngles a) = h (fromAngles (ψ a)) := by
      simp only [Function.comp_apply, hψ_fromAngles a ha]
    have hD_eq : ∀ u : ℝ × ℝ,
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ φ) ∘ fromAngles) a u :
          Coordinates × EuclideanSpace ℝ (Fin 1)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (h ∘ fromAngles) (ψ a) (fderiv ℝ ψ a u) := by
      intro u
      have h1 := DFunLike.congr_fun hmf_eq u
      have h2 := DFunLike.congr_fun hcomp u
      have h3 := DFunLike.congr_fun hmf_ψ u
      exact (h1.trans h2).trans
        (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (h ∘ fromAngles) (ψ a)) h3)
    let D₀ : (ℝ × ℝ) →L[ℝ] TangentSpace SurfaceCircleModel (h (fromAngles (ψ a))) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (h ∘ fromAngles) (ψ a)
    have harea := areaElement_comp g (h (fromAngles (ψ a))) D₀ (fderiv ℝ ψ a)
    have hcast : ∀ (q₁ q₂ : S × Circle) (hq : q₁ = q₂)
        (D₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ) a →L[ℝ] TangentSpace SurfaceCircleModel q₁)
        (D₂ : (ℝ × ℝ) →L[ℝ] TangentSpace SurfaceCircleModel q₂),
        (∀ u : ℝ × ℝ, (D₁ u : Coordinates × EuclideanSpace ℝ (Fin 1)) = D₂ u) →
        productInner g q₁ (D₁ (1, 0)) (D₁ (1, 0)) * productInner g q₁ (D₁ (0, 1)) (D₁ (0, 1)) -
          productInner g q₁ (D₁ (1, 0)) (D₁ (0, 1)) ^ 2 =
        productInner g q₂ (D₂ (1, 0)) (D₂ (1, 0)) * productInner g q₂ (D₂ (0, 1)) (D₂ (0, 1)) -
          productInner g q₂ (D₂ (1, 0)) (D₂ (0, 1)) ^ 2 := by
      intro q₁ q₂ hq D₁ D₂ hD
      subst hq
      have h1 : D₁ (1, 0) = D₂ (1, 0) := hD (1, 0)
      have h2 : D₁ (0, 1) = D₂ (0, 1) := hD (0, 1)
      rw [h1, h2]
    have hrad :
        productInner g ((h ∘ φ) (fromAngles a))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ φ) ∘ fromAngles) a (1, 0))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ φ) ∘ fromAngles) a (1, 0)) *
          productInner g ((h ∘ φ) (fromAngles a))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ φ) ∘ fromAngles) a (0, 1))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ φ) ∘ fromAngles) a (0, 1)) -
          productInner g ((h ∘ φ) (fromAngles a))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ φ) ∘ fromAngles) a (1, 0))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ φ) ∘ fromAngles) a (0, 1)) ^ 2 =
        productInner g (h (fromAngles (ψ a))) (D₀ (fderiv ℝ ψ a (1, 0))) (D₀ (fderiv ℝ ψ a (1, 0))) *
          productInner g (h (fromAngles (ψ a))) (D₀ (fderiv ℝ ψ a (0, 1))) (D₀ (fderiv ℝ ψ a (0, 1))) -
          productInner g (h (fromAngles (ψ a))) (D₀ (fderiv ℝ ψ a (1, 0))) (D₀ (fderiv ℝ ψ a (0, 1))) ^ 2 :=
      hcast ((h ∘ φ) (fromAngles a)) (h (fromAngles (ψ a))) hp_eq
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ φ) ∘ fromAngles) a)
        (D₀.comp (fderiv ℝ ψ a)) hD_eq
    change |(fderiv ℝ ψ a).det| •
        Real.sqrt (productInner g (h (fromAngles (ψ a))) (D₀ (1, 0)) (D₀ (1, 0)) *
          productInner g (h (fromAngles (ψ a))) (D₀ (0, 1)) (D₀ (0, 1)) -
          productInner g (h (fromAngles (ψ a))) (D₀ (1, 0)) (D₀ (0, 1)) ^ 2) =
      Real.sqrt (productInner g ((h ∘ φ) (fromAngles a))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ φ) ∘ fromAngles) a (1, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ φ) ∘ fromAngles) a (1, 0)) *
        productInner g ((h ∘ φ) (fromAngles a))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ φ) ∘ fromAngles) a (0, 1))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ φ) ∘ fromAngles) a (0, 1)) -
        productInner g ((h ∘ φ) (fromAngles a))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ φ) ∘ fromAngles) a (1, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ φ) ∘ fromAngles) a (0, 1)) ^ 2)
    rw [smul_eq_mul, hrad, ← harea]
  symm
  calc
    torusArea g h
      = ∫ b in (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)), areaIntegrand g h b := rfl
    _ = ∫ b in V, areaIntegrand g h b := setIntegral_congr_set hV_ae.symm
    _ = ∫ b in ψ '' U, areaIntegrand g h b := by rw [hψ_img]
    _ = ∫ a in U, |(fderiv ℝ ψ a).det| • areaIntegrand g h (ψ a) :=
      integral_image_eq_integral_abs_det_fderiv_smul volume hU_open.measurableSet hψ_fderiv hψ_inj _
    _ = ∫ a in U, areaIntegrand g (h ∘ φ) a :=
      setIntegral_congr_fun hU_open.measurableSet hintegrand
    _ = ∫ a in (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)), areaIntegrand g (h ∘ φ) a :=
      setIntegral_congr_set hU_ae
    _ = torusArea g (h ∘ φ) := rfl

private def inducedDiffeo
    (A : Diffeomorph SurfaceCircleModel SurfaceCircleModel (S × Circle) (S × Circle) ∞)
    {f h : Circle × Circle → S × Circle}
    (hf : IsSmoothEmbedding TorusModel SurfaceCircleModel ∞ f)
    (hh : IsSmoothEmbedding TorusModel SurfaceCircleModel ∞ h)
    (himg : A '' range f = range h) :
    {φ : Diffeomorph TorusModel TorusModel (Circle × Circle) (Circle × Circle) ∞ //
      h ∘ φ = A ∘ f} := by
  have hrange : range (A ∘ f) = range h := by
    rw [range_comp, himg]
  have hf'_emb : Topology.IsEmbedding (A ∘ f) :=
    A.toHomeomorph.isEmbedding.comp hf.isEmbedding
  let e : (Circle × Circle) ≃ₜ (Circle × Circle) :=
    (hf'_emb.toHomeomorph.trans (Homeomorph.setCongr hrange)).trans hh.isEmbedding.toHomeomorph.symm
  have hcomp : h ∘ e = A ∘ f := by
    funext x
    have hx : hh.isEmbedding.toHomeomorph (e x) =
        ⟨A (f x), hrange ▸ mem_range_self x⟩ := by
      simp only [e, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
      rfl
    exact congrArg Subtype.val hx
  have hcomp_symm : f ∘ e.symm = A.symm ∘ h := by
    funext y
    have hy := congrFun hcomp (e.symm y)
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply] at hy
    have := congrArg A.symm hy
    simpa using this.symm
  have he_smooth : ContMDiff TorusModel TorusModel ∞ e := by
    rw [ContMDiff.iff_comp_isImmersion hh.isImmersion]
    refine ⟨e.continuous, ?_⟩
    rw [hcomp]
    exact A.contMDiff.comp hf.contMDiff
  have he_symm_smooth : ContMDiff TorusModel TorusModel ∞ e.symm := by
    rw [ContMDiff.iff_comp_isImmersion hf.isImmersion]
    refine ⟨e.symm.continuous, ?_⟩
    rw [hcomp_symm]
    exact A.symm.contMDiff.comp hh.contMDiff
  refine ⟨⟨e.toEquiv, he_smooth, he_symm_smooth⟩, hcomp⟩

end AreaInvariance

end

end OMA.P_mo_375198_R1_H1

theorem OMA.solution : OMA.R_mo_375198_R1.H1 := by
  intro S _ _ _ _ _ _ g f h hf hh hcong
  rcases hcong with ⟨A, hA_iso, hA_img⟩
  rcases OMA.P_mo_375198_R1_H1.inducedDiffeo A hf hh hA_img with ⟨φ, hφ⟩
  calc
    OMA.S_mo_375198.torusArea g f
      = OMA.S_mo_375198.torusArea g (A ∘ f) :=
        (OMA.P_mo_375198_R1_H1.torusArea_comp_isometry g A hA_iso f hf.contMDiff).symm
    _ = OMA.S_mo_375198.torusArea g (h ∘ φ) := by rw [hφ]
    _ = OMA.S_mo_375198.torusArea g h :=
        OMA.P_mo_375198_R1_H1.torusArea_comp_diffeo g h hh.contMDiff φ
