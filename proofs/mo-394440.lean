import OMAStatements.S_mo_394440

open OMA.S_mo_394440
open scoped Topology Real ContDiff

open MeasureTheory
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_394440.main := by
  intro E _ _ _ _ _ h hh
  have hd : Differentiable ℝ h := hh.differentiable (by norm_num)
  set T : (E →L[ℝ] ℝ) →L[ℝ] E :=
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv : (E →L[ℝ] ℝ) ≃L[ℝ] E).toContinuousLinearMap with hT
  set G : ℝ × E → E := fun p => T ((fderiv ℝ h p).comp (ContinuousLinearMap.inr ℝ ℝ E)) with hG
  have hGc : ContDiff ℝ 1 G :=
    T.contDiff.comp ((hh.fderiv_right (by norm_num)).clm_comp contDiff_const)
  have hGd : Differentiable ℝ G := hGc.differentiable one_ne_zero
  have hslice : ∀ p : ℝ × E, HasFDerivAt (fun y => h (p.1, y))
      ((fderiv ℝ h p).comp (ContinuousLinearMap.inr ℝ ℝ E)) p.2 := fun p => by
    have := (hd (p.1, p.2)).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    exact this
  have hGinner : ∀ (p : ℝ × E) (v : E), ⟪G p, v⟫ = fderiv ℝ h p (0, v) := by
    intro p v
    exact InnerProductSpace.toDual_symm_apply
  have hpd : ∀ (a : E) (c : ℝ) (p : ℝ × E), HasFDerivAt (perturb h a c)
      (fderiv ℝ h p + (innerSL ℝ a).comp (ContinuousLinearMap.snd ℝ ℝ E)) p := fun a c p =>
    ((hd p).hasFDerivAt.add ((innerSL ℝ a).hasFDerivAt.comp p hasFDerivAt_snd)).add_const c
  have hgrad : ∀ (a : E) (c : ℝ) (p : ℝ × E), spaceGrad (perturb h a c) p = G p + a := by
    intro a c p
    have h1 : HasFDerivAt (fun y => perturb h a c (p.1, y))
        ((fderiv ℝ h p).comp (ContinuousLinearMap.inr ℝ ℝ E) + innerSL ℝ a) p.2 :=
      ((hslice p).add (innerSL ℝ a).hasFDerivAt).add_const c
    have h2 : HasGradientAt (fun y => perturb h a c (p.1, y)) (G p + a) p.2 := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine h1.congr_fderiv ?_
      ext v
      simp [hGinner]
    exact h2.gradient
  set Φ : ℝ × E → ℝ × E := fun p => (h p - ⟪G p, p.2⟫, G p) with hΦ
  have hΦd : Differentiable ℝ Φ :=
    (hd.sub (hGd.inner ℝ differentiable_snd)).prodMk hGd
  set s : Set (ℝ × E) := {p | (fderiv ℝ Φ p).det = 0} with hs
  have hnull : (volume.prod volume : Measure (ℝ × E)) (Φ '' s) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (volume.prod volume)
      (fun x _ => (hΦd x).hasFDerivAt.hasFDerivWithinAt) (fun x hx => hx)
  have hae : ∀ᵐ q : ℝ × E ∂(volume.prod volume), -q ∉ Φ '' s := by
    have h0 : ∀ᵐ q : ℝ × E ∂(volume.prod volume), q ∉ Φ '' s := measure_eq_zero_iff_ae_notMem.mp hnull
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure E))).quasiMeasurePreserving.ae h0
  filter_upwards [hae] with q hq p hp
  obtain ⟨c, a⟩ := q
  simp only at hp ⊢
  have hfd : ∀ w : ℝ × E, fderiv ℝ (perturb h a c) p w = fderiv ℝ h p w + ⟪a, w.2⟫ := by
    intro w
    rw [(hpd a c p).fderiv]
    simp
  have hsplit : ∀ w : ℝ × E, fderiv ℝ h p w = w.1 * fderiv ℝ h p (1, 0) + ⟪G p, w.2⟫ := by
    intro w
    have e : w = w.1 • ((1 : ℝ), (0 : E)) + ((0 : ℝ), w.2) := by
      apply Prod.ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, map_smul, smul_eq_mul, hGinner]
  have main : G p + a = 0 → fderiv ℝ h p (1, 0) ≠ 0 ∧
      Function.Bijective (fderiv ℝ (fun y => G (p.1, y)) p.2) := by
    intro hGa
    have hGp : G p = -a := eq_neg_of_add_eq_zero_left hGa
    have hΦp : Φ p = -(c, a) := by
      have e1 : h p - ⟪G p, p.2⟫ = -c := by
        rw [hGp, inner_neg_left]
        unfold perturb at hp
        linarith
      show (h p - ⟪G p, p.2⟫, G p) = -(c, a)
      rw [e1, hGp]
      rfl
    have hdet : (fderiv ℝ Φ p).det ≠ 0 := fun h0 => hq ⟨p, h0, hΦp⟩
    have hsurj : Function.Surjective (fderiv ℝ Φ p) := by
      exact (LinearMap.equivOfDetNeZero
        ((fderiv ℝ Φ p : ℝ × E →L[ℝ] ℝ × E) : ℝ × E →ₗ[ℝ] ℝ × E) hdet).surjective
    have hΦ' : ∀ w : ℝ × E, fderiv ℝ Φ p w
        = (w.1 * fderiv ℝ h p (1, 0) - ⟪fderiv ℝ G p w, p.2⟫, fderiv ℝ G p w) := by
      intro w
      have h1 := ((hd p).hasFDerivAt.sub
        (((hGd p).hasFDerivAt).inner ℝ (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))).prodMk (hGd p).hasFDerivAt
      have h2 : fderiv ℝ Φ p = _ := h1.fderiv
      rw [h2]
      apply Prod.ext
      · simp [fderivInnerCLM_apply, hsplit w]
        ring
      · simp
    have ht : fderiv ℝ h p (1, 0) ≠ 0 := by
      intro h0
      obtain ⟨w, hw⟩ := hsurj (1, 0)
      rw [hΦ'] at hw
      have hw2 : fderiv ℝ G p w = 0 := (Prod.mk.inj hw).2
      have hw1 := (Prod.mk.inj hw).1
      rw [hw2, h0] at hw1
      simp at hw1
    refine ⟨ht, ?_⟩
    have hsl : HasFDerivAt (fun y => G (p.1, y))
        ((fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ E)) p.2 := by
      have := (hGd (p.1, p.2)).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
      exact this
    rw [hsl.fderiv]
    have hs' : Function.Surjective ((fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
      intro ξ
      obtain ⟨w, hw⟩ := hsurj (-⟪ξ, p.2⟫, ξ)
      rw [hΦ'] at hw
      have hw2 : fderiv ℝ G p w = ξ := (Prod.mk.inj hw).2
      have hw1 := (Prod.mk.inj hw).1
      rw [hw2] at hw1
      have h3 : w.1 * fderiv ℝ h p (1, 0) = 0 := by linarith
      have h4 : w.1 = 0 := (mul_eq_zero.mp h3).resolve_right ht
      refine ⟨w.2, ?_⟩
      have e : ((0 : ℝ), w.2) = w := by rw [← h4]
      show fderiv ℝ G p (0, w.2) = ξ
      rw [e, hw2]
    exact ⟨(LinearMap.injective_iff_surjective
      (f := (((fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ E) : E →L[ℝ] E) : E →ₗ[ℝ] E))).mpr hs', hs'⟩
  refine ⟨?_, ?_⟩
  · intro h0
    have e : ∀ w : ℝ × E, fderiv ℝ h p w + ⟪a, w.2⟫ = 0 := fun w => by
      rw [← hfd, h0]
      rfl
    have hGa : G p + a = 0 := by
      apply ext_inner_right ℝ
      intro v
      rw [inner_add_left, hGinner, inner_zero_left]
      exact e (0, v)
    apply (main hGa).1
    simpa using e (1, 0)
  · intro hg
    rw [hgrad] at hg
    have e : (fun y => spaceGrad (perturb h a c) (p.1, y)) = fun y => G (p.1, y) + a := by
      funext y
      exact hgrad a c (p.1, y)
    rw [e, fderiv_add_const]
    exact main hg
