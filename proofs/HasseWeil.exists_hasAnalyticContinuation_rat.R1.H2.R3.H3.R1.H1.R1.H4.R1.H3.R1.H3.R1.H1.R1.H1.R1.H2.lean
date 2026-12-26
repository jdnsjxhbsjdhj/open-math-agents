import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_Period_CuspForm_exists_equivariantPrimitive_gamma0.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_Period_CuspForm_periodHom_ne_zero_of_ne_zero.lean
-- Adapted from work copyright 2026 Anthropic, PBC. Apache-2.0.


/-!
# Integrating a form of weight two

Division by the Fourier parameter extends the integrand through zero.
At every cusp this constructs a primitive with a finite limit. If all
periods vanished, the primitive would be a weight-zero modular form and
would be constant. The chain rule then rules out a nonzero differential.
-/

noncomputable section

namespace Periods

open UpperHalfPlane Filter Topology Complex Function ModularForm Metric
open scoped MatrixGroups Real CongruenceSubgroup ModularForm Manifold

private theorem hasDerivAt_qParam (h : ℝ) (z : ℂ) :
    HasDerivAt (Function.Periodic.qParam h) (2 * π * Complex.I / h * Function.Periodic.qParam h z) z := by
  have h1 : HasDerivAt (fun w : ℂ => 2 * ↑π * Complex.I * w / ↑h)
      (2 * ↑π * Complex.I / ↑h) z := by
    simpa using ((hasDerivAt_id z).const_mul (2 * ↑π * Complex.I)).div_const (↑h : ℂ)
  have h2 := h1.cexp
  have hval : 2 * (π:ℂ) * Complex.I / ↑h * Function.Periodic.qParam h z
      = cexp (2 * ↑π * Complex.I * z / ↑h) * (2 * ↑π * Complex.I / ↑h) := by
    simp only [Function.Periodic.qParam]
    ring
  rw [hval]
  exact h2

section Primitive

variable {h : ℝ} {g : ℍ → ℂ}

private theorem exists_primitive (hh : 0 < h) (hper : Periodic (g ∘ ofComplex) h)
    (hhol : MDiff g) (hzero : IsZeroAtImInfty g) :
    ∃ G : ℍ → ℂ, (∀ τ : ℍ, HasDerivAt (G ∘ ofComplex) (g τ) ↑τ) ∧
      Tendsto G atImInfty (𝓝 0) := by
  have hbdd : IsBoundedAtImInfty g := hzero.boundedAtFilter

  set Φ : ℂ → ℂ := cuspFunction h g with hΦ
  have hΦdiff : DifferentiableOn ℂ Φ (ball 0 1) :=
    differentiableOn_cuspFunction_ball hh hper hhol hbdd
  have hΦ0 : Φ 0 = 0 := by
    rw [hΦ, cuspFunction_apply_zero hh (analyticAt_cuspFunction_zero hh hper hhol hbdd) hper]
    exact hzero.valueAtInfty_eq_zero

  set Φ₁ : ℂ → ℂ := dslope Φ 0 with hΦ₁
  have hΦ₁diff : DifferentiableOn ℂ Φ₁ (ball 0 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).mpr hΦdiff
  have hΦ₁mul : ∀ q : ℂ, q * Φ₁ q = Φ q := fun q => by
    have := sub_smul_dslope Φ 0 q
    simpa [hΦ0, smul_eq_mul] using this

  obtain ⟨Ψ, hΨ0, hΨ⟩ := (hΦ₁diff.isExactOn_ball).with_val_at 0 0

  have hqball : ∀ τ : ℍ, Function.Periodic.qParam h ↑τ ∈ ball (0:ℂ) 1 := by
    intro τ
    rw [mem_ball_zero_iff, Function.Periodic.norm_qParam]
    have him : (0:ℝ) < Complex.im ↑τ := τ.2
    calc Real.exp (-2 * π * Complex.im ↑τ / h) < Real.exp 0 :=
          Real.exp_lt_exp.mpr (by
            apply div_neg_of_neg_of_pos _ hh
            nlinarith [Real.pi_pos])
      _ = 1 := Real.exp_zero

  refine ⟨fun τ : ℍ => ↑h / (2 * π * Complex.I) * Ψ (Function.Periodic.qParam h ↑τ), fun τ => ?_, ?_⟩
  ·
    have hchain : HasDerivAt (fun z : ℂ => ↑h / (2 * π * Complex.I) * Ψ (Function.Periodic.qParam h z)) (g τ) ↑τ := by
      have h1 : HasDerivAt (fun z : ℂ => Ψ (Function.Periodic.qParam h z))
          (Φ₁ (Function.Periodic.qParam h ↑τ) * (2 * π * Complex.I / h * Function.Periodic.qParam h ↑τ)) ↑τ :=
        (hΨ _ (hqball τ)).comp (↑τ : ℂ) (hasDerivAt_qParam h ↑τ)
      have h2 := h1.const_mul (↑h / (2 * π * Complex.I))
      convert h2 using 1 <;> try rfl
      have hne : (↑h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
      have h3 : ↑h / (2 * ↑π * Complex.I) * (Φ₁ (Function.Periodic.qParam h ↑τ) * (2 * ↑π * Complex.I / ↑h * Function.Periodic.qParam h ↑τ))
          = Function.Periodic.qParam h ↑τ * Φ₁ (Function.Periodic.qParam h ↑τ) := by
        field_simp
      rw [h3, hΦ₁mul]
      exact (eq_cuspFunction τ hh.ne' hper).symm

    refine hchain.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz]
  ·
    have hΨcont : ContinuousAt Ψ 0 :=
      (hΨ 0 (mem_ball_self one_pos)).differentiableAt.continuousAt
    have hq0 : Tendsto (fun τ : ℍ => Function.Periodic.qParam h ↑τ) atImInfty (𝓝 0) :=
      qParam_tendsto_atImInfty hh
    have : Tendsto (fun τ : ℍ => Ψ (Function.Periodic.qParam h ↑τ)) atImInfty (𝓝 (Ψ 0)) :=
      (hΨcont.tendsto).comp hq0
    rw [hΨ0] at this
    simpa using this.const_mul (↑h / (2 * π * Complex.I))

end Primitive

section Constancy

private theorem apply_eq_apply_of_hasDerivAt_zero {D : ℂ → ℂ}
    (hD : ∀ τ : ℍ, HasDerivAt D 0 ↑τ) (z w : ℍ) : D ↑z = D ↑w := by
  have hmem : ∀ σ : ℍ, (↑σ : ℂ) ∈ {c : ℂ | 0 < c.im} := fun σ => σ.2
  refine isOpen_upperHalfPlaneSet.is_const_of_fderiv_eq_zero
    ((convex_halfSpace_im_gt 0).isPreconnected)
    (fun x hx => ((hD ⟨x, hx⟩).differentiableAt).differentiableWithinAt)
    (fun x hx => ?_) (hmem z) (hmem w)
  have h0 := ((hD ⟨x, hx⟩).hasFDerivAt).fderiv
  rw [Pi.zero_apply, h0]
  ext1
  simp

private theorem sub_eq_const_of_forall_hasDerivAt {F G : ℂ → ℂ} {f : ℍ → ℂ}
    (hF : ∀ τ : ℍ, HasDerivAt F (f τ) ↑τ) (hG : ∀ τ : ℍ, HasDerivAt G (f τ) ↑τ) :
    ∃ c : ℂ, ∀ τ : ℍ, F ↑τ - G ↑τ = c := by
  refine ⟨F ↑UpperHalfPlane.I - G ↑UpperHalfPlane.I, fun τ => ?_⟩
  exact apply_eq_apply_of_hasDerivAt_zero
    (D := fun z => F z - G z)
    (fun σ => by have h := (hF σ).sub (hG σ); rw [sub_self] at h; exact h) τ UpperHalfPlane.I

end Constancy

section ChainRule

private theorem hasDerivAt_smul_ofComplex (γ : SL(2, ℤ)) (τ : ℍ) :
    HasDerivAt (fun z : ℂ => ((γ • ofComplex z : ℍ) : ℂ))
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) ↑τ ^ (-2 : ℤ)) ↑τ := by
  set G : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ with hG
  have hdet : (G : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, hG, Matrix.SpecialLinearGroup.det_mapGL,
      Units.val_one]
  have hpos : (0:ℝ) < (G : Matrix (Fin 2) (Fin 2) ℝ).det := by rw [hdet]; norm_num
  have h1 := (UpperHalfPlane.hasStrictDerivAt_smul hpos τ).hasDerivAt
  have h2 : (fun z : ℂ => ((G • ofComplex z : ℍ) : ℂ))
      = fun z : ℂ => ((γ • ofComplex z : ℍ) : ℂ) := by
    funext z
    rw [MulAction.compHom_smul_def]
  rw [h2] at h1
  convert h1 using 1 <;> try rfl
  rw [hdet]
  push_cast
  rw [zpow_neg, one_div]
  norm_cast

private theorem hasDerivAt_comp_smul {G : ℍ → ℂ} {g : ℍ → ℂ}
    (hG : ∀ τ : ℍ, HasDerivAt (G ∘ ofComplex) (g τ) ↑τ) (γ : SL(2, ℤ)) (τ : ℍ) :
    HasDerivAt (fun z : ℂ => G (γ • ofComplex z)) ((g ∣[(2:ℤ)] γ) τ) ↑τ := by

  have hfun : (fun z : ℂ => G (γ • ofComplex z))
      = (G ∘ ofComplex) ∘ (fun z : ℂ => ((γ • ofComplex z : ℍ) : ℂ)) := by
    funext z
    simp only [Function.comp_apply, ofComplex_apply]

  have houter : HasDerivAt (G ∘ ofComplex) (g (γ • τ))
      ((fun z : ℂ => ((γ • ofComplex z : ℍ) : ℂ)) ↑τ) := by
    simpa only [ofComplex_apply] using hG (γ • τ)
  have hcomp := houter.comp (↑τ : ℂ) (hasDerivAt_smul_ofComplex γ τ)
  rw [← hfun] at hcomp
  convert hcomp using 1 <;> try rfl
  exact SL_slash_apply (g : ℍ → ℂ) γ τ

end ChainRule

section Assembly

open CongruenceSubgroup Matrix.SpecialLinearGroup

open scoped Pointwise in
private theorem natCast_mem_strictPeriods_conj {Γ : Subgroup SL(2, ℤ)} {N : ℕ}
    (hΓ : CongruenceSubgroup.Gamma N ≤ Γ) (δ : SL(2, ℤ)) :
    (N : ℝ) ∈ Subgroup.strictPeriods
      (ConjAct.toConjAct (Matrix.SpecialLinearGroup.mapGL ℝ δ)⁻¹ •
        (Γ : Subgroup (GL (Fin 2) ℝ))) := by
  rw [Subgroup.mem_strictPeriods_iff, map_inv, Subgroup.mem_inv_pointwise_smul_iff,
    ConjAct.toConjAct_smul]

  have hT1 : Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T
      = Matrix.GeneralLinearGroup.upperRightHom (1 : ℝ) := by
    rw [Units.ext_iff, Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
      Matrix.GeneralLinearGroup.upperRightHom_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.T]
  have hTN : Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ (N : ℤ))
      = Matrix.GeneralLinearGroup.upperRightHom (N : ℝ) := by
    rw [zpow_natCast, map_pow, hT1, ← AddChar.map_nsmul_eq_pow]
    norm_num
  rw [← hTN, ← map_mul, ← map_inv, ← map_mul]
  refine Subgroup.mem_map_of_mem _ (hΓ ?_)
  have hTmem : ModularGroup.T ^ (N : ℤ) ∈ CongruenceSubgroup.Gamma N := by
    simpa using ModularGroup_T_pow_mem_Gamma (N : ℤ) (N : ℤ) dvd_rfl
  exact (Gamma_normal N).conj_mem _ hTmem δ

variable {k : ℤ} {Γ : Subgroup SL(2, ℤ)} {F : Type*} [FunLike F ℍ ℂ] (f : F)

private theorem periodic_slash_comp_ofComplex {N : ℕ}
    [SlashInvariantFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k]
    (hΓ : CongruenceSubgroup.Gamma N ≤ Γ) (δ : SL(2, ℤ)) :
    Periodic (((f : ℍ → ℂ) ∣[k] δ) ∘ ofComplex) (N : ℝ) :=
  SlashInvariantFormClass.periodic_comp_ofComplex
    (SlashInvariantForm.translate f (Matrix.SpecialLinearGroup.mapGL ℝ δ))
    (natCast_mem_strictPeriods_conj hΓ δ)

private theorem SL_slash_eq_self_of_mem [SlashInvariantFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k]
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) : (f : ℍ → ℂ) ∣[k] γ = f :=
  SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)

variable {N : ℕ} [NeZero N] [CuspFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) 2]

set_option maxHeartbeats 550000 in
private theorem exists_equivariantPrimitive (hΓ : CongruenceSubgroup.Gamma N ≤ Γ) :
    ∃ Fprim : ℍ → ℂ,
      (∀ τ : ℍ, HasDerivAt (Fprim ∘ ofComplex) (f τ) ↑τ) ∧
      Tendsto Fprim atImInfty (𝓝 0) ∧
      (∀ γ : Γ, ∃ c : ℂ, ∀ z : ℍ, Fprim ((γ : SL(2, ℤ)) • z) - Fprim z = c) ∧
      ∀ δ : SL(2, ℤ), ∃ L : ℂ, Tendsto (fun w : ℍ => Fprim (δ • w)) atImInfty (𝓝 L) := by
  haveI : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hΓ
  have hN : (0:ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)

  have hmaster : ∀ δ : SL(2, ℤ), ∃ G : ℍ → ℂ,
      (∀ τ : ℍ, HasDerivAt (G ∘ ofComplex) (((f : ℍ → ℂ) ∣[(2:ℤ)] δ) τ) ↑τ) ∧
      Tendsto G atImInfty (𝓝 0) := fun δ =>
    exists_primitive hN (periodic_slash_comp_ofComplex f hΓ δ)
      ((CuspFormClass.holo f).slash 2 _) (CuspFormClass.zero_at_infty_slash f δ)

  obtain ⟨Fprim, hFprim, hFprim0⟩ := hmaster 1
  have hFf : ∀ τ : ℍ, HasDerivAt (Fprim ∘ ofComplex) (f τ) ↑τ := by
    intro τ
    simpa using hFprim τ
  refine ⟨Fprim, hFf, hFprim0, ?_, ?_⟩
  ·
    intro γ

    have hslash : ((f : ℍ → ℂ) ∣[(2:ℤ)] (γ : SL(2, ℤ))) = f := SL_slash_eq_self_of_mem f γ.2
    have hchain : ∀ τ : ℍ, HasDerivAt (fun z : ℂ => Fprim ((γ : SL(2, ℤ)) • ofComplex z))
        (f τ) ↑τ := by
      intro τ
      have := hasDerivAt_comp_smul hFf (γ : SL(2, ℤ)) τ
      rwa [hslash] at this
    obtain ⟨c, hc⟩ := sub_eq_const_of_forall_hasDerivAt hchain hFf
    exact ⟨c, fun z => by simpa using hc z⟩
  ·

    intro δ
    obtain ⟨Gδ, hGδ, hGδ0⟩ := hmaster δ
    have hchain : ∀ τ : ℍ, HasDerivAt (fun z : ℂ => Fprim (δ • ofComplex z))
        (((f : ℍ → ℂ) ∣[(2:ℤ)] δ) τ) ↑τ := fun τ => hasDerivAt_comp_smul hFf δ τ
    obtain ⟨c, hc⟩ := sub_eq_const_of_forall_hasDerivAt hchain hGδ
    refine ⟨c, ?_⟩
    have h1 : (fun w : ℍ => Fprim (δ • w)) = fun w : ℍ => (Gδ ∘ ofComplex) ↑w + c := by
      funext w
      have := hc w
      simp only [ofComplex_apply] at this ⊢
      linear_combination this
    rw [h1]
    have : Tendsto (fun w : ℍ => (Gδ ∘ ofComplex) ↑w) atImInfty (𝓝 0) := by
      simpa [Function.comp_def, ofComplex_apply] using hGδ0
    simpa using this.add_const c

end Assembly

section Gamma0

open CongruenceSubgroup

private theorem Gamma_le_Gamma0 (N : ℕ) : CongruenceSubgroup.Gamma N ≤ Gamma0 N := fun _ hA =>
  Gamma0_mem.mpr (Gamma_mem.mp hA).2.2.1

end Gamma0

variable {Γ : Subgroup SL(2, ℤ)} {F : ℍ → ℂ}

section WeightZero

variable (Γ)

private theorem slash_zero_apply (G : ℍ → ℂ) (δ : SL(2, ℤ)) (τ : ℍ) :
    (G ∣[(0 : ℤ)] δ) τ = G (δ • τ) := by
  rw [ModularForm.SL_slash_def]
  simp

variable [Γ.FiniteIndex]

private def weightZeroModularForm
    (hholo : ∀ τ : ℍ, DifferentiableAt ℂ (F ∘ ofComplex) ↑τ)
    (hinv : ∀ γ ∈ Γ, ∀ z : ℍ, F (γ • z) = F z)
    (hlim : ∀ δ : SL(2, ℤ), ∃ L : ℂ, Tendsto (fun w : ℍ => F (δ • w)) atImInfty (𝓝 L)) :
    ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) 0 where
  toFun := F
  slash_action_eq' := by
    intro g hg
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
    show F ∣[(0 : ℤ)] γ = F
    funext τ
    exact (slash_zero_apply F γ τ).trans (hinv γ hγ τ)
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    intro z hz
    exact (hholo ⟨z, hz⟩).differentiableWithinAt
  bdd_at_cusps' := by
    intro c hc
    have hle : (Γ : Subgroup (GL (Fin 2) ℝ)) ≤ 𝒮ℒ := by
      rintro g ⟨γ, -, rfl⟩
      exact ⟨γ, rfl⟩
    obtain ⟨δ, rfl⟩ := isCusp_SL2Z_iff'.mp (hc.mono hle)
    rw [OnePoint.isBoundedAt_iff (g := Matrix.SpecialLinearGroup.mapGL ℝ δ) rfl]
    obtain ⟨L, hL⟩ := hlim δ
    have hslash : F ∣[(0 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ δ)
        = fun w : ℍ => F (δ • w) := by
      funext τ
      exact slash_zero_apply F δ τ
    rw [hslash]
    exact hL.isBigO_one ℝ

private theorem exists_const_of_invariant_of_tendsto
    (hholo : ∀ τ : ℍ, DifferentiableAt ℂ (F ∘ ofComplex) ↑τ)
    (hinv : ∀ γ ∈ Γ, ∀ z : ℍ, F (γ • z) = F z)
    (hlim : ∀ δ : SL(2, ℤ), ∃ L : ℂ, Tendsto (fun w : ℍ => F (δ • w)) atImInfty (𝓝 L)) :
    ∃ c : ℂ, F = Function.const ℍ c := by
  obtain ⟨c, hc⟩ :=
    ModularForm.eq_const_of_weight_zero (weightZeroModularForm Γ hholo hinv hlim)
  exact ⟨c, hc⟩

end WeightZero

variable {N : ℕ} [NeZero N]

private theorem eq_zero_of_const_of_hasDerivAt {f : ℍ → ℂ} {c : ℂ}
    (hconst : F = Function.const ℍ c)
    (hderiv : ∀ τ : ℍ, HasDerivAt (F ∘ ofComplex) (f τ) ↑τ) (τ : ℍ) : f τ = 0 := by
  have h1 : HasDerivAt (F ∘ ofComplex) (f τ) ↑τ := hderiv τ
  have h2 : HasDerivAt (F ∘ ofComplex) 0 ↑τ := by
    have : F ∘ ofComplex = fun _ : ℂ => c := by
      funext z
      simp [hconst]
    rw [this]
    exact hasDerivAt_const _ _
  exact h1.unique h2


private theorem nonzero {m : ℕ} [NeZero m]
    (f : CuspForm (CongruenceSubgroup.Gamma0 m) 2) (hf : f ≠ 0) :
    ∃ (P : ℍ → ℂ) (u : CongruenceSubgroup.Gamma0 m → ℂ),
      (∀ z : ℍ, HasDerivAt (P ∘ ofComplex) (f z) ↑z) ∧ u ≠ 0 ∧
      (∀ a b, u (a*b) = u a + u b) ∧
      (∀ (a : CongruenceSubgroup.Gamma0 m) (z : ℍ), P ((a : SL(2, ℤ)) • z) - P z = u a) := by
  classical
  obtain ⟨P,hP,_,period,hlim⟩ := exists_equivariantPrimitive f (Gamma_le_Gamma0 m)
  choose u hu using period
  refine ⟨P,u,hP,?_,?_,hu⟩
  · intro h
    have hinv : ∀ a ∈ CongruenceSubgroup.Gamma0 m, ∀ z : ℍ, P (a • z) = P z := by
      intro a ha z
      exact sub_eq_zero.mp ((hu ⟨a,ha⟩ z).trans (congrFun h ⟨a,ha⟩))
    obtain ⟨c,hc⟩ := exists_const_of_invariant_of_tendsto (CongruenceSubgroup.Gamma0 m)
      (fun z => (hP z).differentiableAt) hinv hlim
    apply hf
    ext z
    simpa using eq_zero_of_const_of_hasDerivAt hc hP z
  · intro a b
    let z := UpperHalfPlane.I
    rw [← hu (a*b) z, ← hu a ((b : SL(2, ℤ)) • z), ← hu b z, Subgroup.coe_mul, mul_smul]
    abel

end Periods
end

namespace HeckePrimitive

open UpperHalfPlane

private theorem const (q : ℕ) (hq : q.Prime) (a : ℂ) (F f : ℍ → ℂ)
    (hF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) ↑z)
    (he : ∀ z : ℍ, (q : ℂ) * f (ofComplex ((q : ℂ) * (z : ℂ))) +
      (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex (((z : ℂ) + (j : ℂ)) / (q : ℂ))) =
        a * f z) :
    let α := fun (j : Fin (q + 1)) (z : ℍ) =>
      if j.val = q then ofComplex ((q : ℂ) * (z : ℂ))
      else ofComplex (((z : ℂ) + (j.val : ℂ)) / (q : ℂ))
    ∃ c : ℂ, ∀ z : ℍ, (∑ j, F (α j z)) = a * F z + c := by
  intro α
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have dF {w : ℂ} (hw : 0 < w.im) :
      HasDerivAt (F ∘ ofComplex) (f (ofComplex w)) w := by
    rw [ofComplex_apply_of_im_pos hw]
    exact hF ⟨w, hw⟩
  let D := fun w : ℂ => F (ofComplex ((q : ℂ) * w)) +
    (∑ j ∈ Finset.range q, F (ofComplex ((w + (j : ℂ)) / (q : ℂ)))) - a * F (ofComplex w)
  have dD (w : ℂ) (hw : 0 < w.im) : HasDerivAt D 0 w := by
    have chain (g : ℂ → ℂ) (b : ℂ) (hg : HasDerivAt g b w) (hpos : 0 < (g w).im) :
        HasDerivAt (fun u => F (ofComplex (g u))) (b * f (ofComplex (g w))) w := by
      rw [mul_comm b]
      exact (dF hpos).comp w hg
    have dmul : HasDerivAt (fun u : ℂ => F (ofComplex ((q : ℂ) * u)))
        ((q : ℂ) * f (ofComplex ((q : ℂ) * w))) w := by
      refine chain (fun u => (q : ℂ) * u) q ?_ ?_
      · simpa only [mul_one] using (hasDerivAt_id' w).const_mul (q : ℂ)
      · simpa only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
          add_zero] using mul_pos hqr hw
    have dsum : HasDerivAt
        (fun u : ℂ => ∑ j ∈ Finset.range q, F (ofComplex ((u + (j : ℂ)) / (q : ℂ))))
        ((q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex ((w + (j : ℂ)) / (q : ℂ)))) w := by
      rw [Finset.mul_sum]
      refine HasDerivAt.fun_sum
        (A := fun (j : ℕ) (u : ℂ) => F (ofComplex ((u + (j : ℂ)) / (q : ℂ)))) ?_
      intro j _
      refine chain (fun u => (u + (j : ℂ)) / (q : ℂ)) (q : ℂ)⁻¹ ?_ ?_
      · simpa only [one_div] using ((hasDerivAt_id' w).add_const (j : ℂ)).div_const (q : ℂ)
      · simpa only [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
          using div_pos hw hqr
    have hw' : (q : ℂ) * f (ofComplex ((q : ℂ) * w)) +
        (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex ((w + (j : ℂ)) / (q : ℂ))) =
          a * f (ofComplex w) := by
      rw [ofComplex_apply_of_im_pos hw]
      exact he ⟨w, hw⟩
    have hd := (dmul.add dsum).sub ((dF hw).const_mul a)
    rw [hw', sub_self] at hd
    exact hd
  have hdiff : DifferentiableOn ℂ D upperHalfPlaneSet := by
    intro w hw
    exact (dD w hw).differentiableAt.differentiableWithinAt
  have hzero : Set.EqOn (deriv D) 0 upperHalfPlaneSet := by
    intro w hw
    exact (dD w hw).deriv
  obtain ⟨c, hc⟩ := isOpen_upperHalfPlaneSet.exists_is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hdiff hzero
  refine ⟨c, fun z => ?_⟩
  have hz := hc (z : ℂ) z.im_pos
  dsimp only [D] at hz
  rw [ofComplex_apply, sub_eq_iff_eq_add', Finset.sum_range] at hz
  rw [Fin.sum_univ_castSucc, add_comm, ← hz]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_)
  · simp [α]
  · intro j _
    simp [α, ne_of_lt j.isLt]

end HeckePrimitive

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open IsDedekindDomain NumberField Ideal
open scoped MatrixGroups

namespace CycleBasis

open CongruenceSubgroup ModularGroup
open scoped MatrixGroups nonZeroDivisors

private theorem group_basis (G : Type) [Group G] [Group.FG G] :
    ∃ (n : ℕ) (A : G → Fin n → ℤ) (γ : Fin n → G),
      (∀ a b, A (a * b) = A a + A b) ∧
      (∀ i j, A (γ i) j = if i = j then 1 else 0) ∧
      (∀ u : G → ℂ, (∀ a b, u (a * b) = u a + u b) →
        ∀ a, u a = ∑ j, (A a j : ℂ) * u (γ j)) := by
  have ho : Function.Surjective (Abelianization.of : G →* Abelianization G) :=
    QuotientGroup.mk'_surjective (commutator G)
  haveI : Group.FG (Abelianization G) := Group.fg_of_surjective ho
  let M := Additive (Abelianization G)
  haveI : Module.Finite ℤ M := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let N := Submodule.torsion ℤ M
  let V := M ⧸ N
  let pr : G → V := fun g => N.mkQ (Additive.ofMul (Abelianization.of g))
  have hpr : Function.Surjective pr := by
    intro v
    obtain ⟨a, ha⟩ := N.mkQ_surjective v
    obtain ⟨g, hg⟩ := ho a.toMul
    refine ⟨g, ?_⟩
    dsimp only [pr]
    rw [hg]
    exact ha
  have hmul (g h : G) : pr (g * h) = pr g + pr h :=
    map_add N.mkQ (Additive.ofMul (Abelianization.of g)) (Additive.ofMul (Abelianization.of h))
  obtain ⟨n, b⟩ : Σ n : ℕ, Module.Basis (Fin n) ℤ V := Module.basisOfFiniteTypeTorsionFree'
  choose γ hγ using fun i => hpr (b i)
  refine ⟨n, fun g => b.equivFun (pr g), γ, ?_, ?_, ?_⟩
  · intro g h
    dsimp only
    rw [hmul, map_add]
  · intro i j
    dsimp only
    rw [hγ, b.equivFun_self]
  intro u hu g
  have h1 : u 1 = 0 := by
    have t := hu 1 1
    rw [one_mul] at t
    exact add_left_cancel (t.symm.trans (add_zero _).symm)
  let χ : G →* Multiplicative ℂ :=
    { toFun := fun x => Multiplicative.ofAdd (u x)
      map_one' := congrArg Multiplicative.ofAdd h1
      map_mul' := fun x y => congrArg Multiplicative.ofAdd (hu x y) }
  let f : M →ₗ[ℤ] ℂ := (MonoidHom.toAdditiveLeft (Abelianization.lift χ)).toIntLinearMap
  have hk : N ≤ LinearMap.ker f := by
    intro v hv
    obtain ⟨a, ha⟩ := (show ∃ a : ℤ⁰, a • v = 0 from hv)
    change (a : ℤ) • v = 0 at ha
    have e := congrArg f ha
    rw [map_smul, map_zero, zsmul_eq_mul] at e
    exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp e).resolve_left
      (Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp a.property)))
  let F : V →ₗ[ℤ] ℂ := N.liftQ f hk
  have hF (x : G) : F (pr x) = u x := rfl
  have e := congrArg F (b.sum_equivFun (pr g))
  simp only [map_sum, map_smul, ← hγ, hF, zsmul_eq_mul] at e
  exact e.symm

private theorem basis (m : ℕ) (hm : 0 < m) :
    ∃ (n : ℕ) (A : Gamma0 m → Fin n → ℤ) (γ : Fin n → Gamma0 m),
      (∀ a b, A (a * b) = A a + A b) ∧
      (∀ i j, A (γ i) j = if i = j then 1 else 0) ∧
      (∀ u : Gamma0 m → ℂ, (∀ a b, u (a * b) = u a + u b) →
        ∀ a, u a = ∑ j, (A a j : ℂ) * u (γ j)) := by
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : Group.FG (SL(2, ℤ)) := Group.fg_iff.mpr
    ⟨{S, T}, SpecialLinearGroup.SL2Z_generators, (Set.finite_singleton T).insert S⟩
  exact group_basis (Gamma0 m)

end CycleBasis

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open IsDedekindDomain NumberField Ideal
open scoped MatrixGroups

namespace HeckeCosets

open CongruenceSubgroup UpperHalfPlane Matrix
open scoped MatrixGroups

private abbrev IMat := Matrix (Fin 2) (Fin 2) ℤ

private def repMat (q : ℕ) (j : Fin (q + 1)) : IMat :=
  if j.val = q then !![(q : ℤ), 0; 0, 1] else !![1, (j.val : ℤ); 0, (q : ℤ)]

private theorem det_repMat (q : ℕ) (j : Fin (q + 1)) : (repMat q j).det = q := by
  unfold repMat
  split <;> simp [Matrix.det_fin_two]

private theorem repMat_lower (q : ℕ) (j : Fin (q + 1)) : repMat q j 1 0 = 0 := by
  unfold repMat
  split <;> rfl

-- Modulo q the first column either vanishes or spans both columns.
private theorem factor_prime (q : ℕ) (hq : q.Prime) (A : IMat) (hd : A.det = q) :
    ∃ (j : Fin (q + 1)) (B : IMat), A = B * repMat q j := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  by_cases hz : (A 0 0 : ZMod q) = 0 ∧ (A 1 0 : ZMod q) = 0
  · obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz.1
    obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz.2
    refine ⟨Fin.last q, !![u, A 0 1; v, A 1 1], ?_⟩
    apply Matrix.ext
    intro i k
    fin_cases i <;> fin_cases k <;>
      simp [repMat, Matrix.mul_apply, Fin.sum_univ_two, hu, hv, mul_comm]
  have hd' : (A 0 0 : ZMod q) * A 1 1 = (A 0 1 : ZMod q) * A 1 0 := by
    simpa only [Matrix.det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, sub_eq_zero] using congrArg (fun z : ℤ => (z : ZMod q)) hd
  obtain ⟨t, ht, ht'⟩ : ∃ t : ZMod q, (A 0 1 : ZMod q) = (A 0 0 : ZMod q) * t ∧
      (A 1 1 : ZMod q) = (A 1 0 : ZMod q) * t := by
    by_cases ha : (A 0 0 : ZMod q) = 0
    · have hc : (A 1 0 : ZMod q) ≠ 0 := fun h => hz ⟨ha, h⟩
      refine ⟨(A 1 1 : ZMod q) / A 1 0, ?_, (mul_div_cancel₀ _ hc).symm⟩
      rw [← mul_div_assoc, eq_div_iff hc, hd']
    · refine ⟨(A 0 1 : ZMod q) / A 0 0, (mul_div_cancel₀ _ ha).symm, ?_⟩
      rw [← mul_div_assoc, eq_div_iff ha, mul_comm _ (A 0 0 : ZMod q), hd', mul_comm]
  have liftRow (i : Fin 2) (hi : (A i 1 : ZMod q) = (A i 0 : ZMod q) * t) :
      ∃ u : ℤ, A i 1 = A i 0 * t.val + u * q := by
    have hdiv : (q : ℤ) ∣ A i 1 - A i 0 * t.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [ZMod.natCast_zmod_val, hi]
    obtain ⟨u, hu⟩ := hdiv
    exact ⟨u, by rw [mul_comm u, add_comm]; exact sub_eq_iff_eq_add.mp hu⟩
  obtain ⟨u, hu⟩ := liftRow 0 ht
  obtain ⟨v, hv⟩ := liftRow 1 ht'
  refine ⟨⟨t.val, Nat.lt_succ_of_lt t.val_lt⟩, !![A 0 0, u; A 1 0, v], ?_⟩
  apply Matrix.ext
  intro i k
  fin_cases i <;> fin_cases k <;>
    simp [repMat, ne_of_lt t.val_lt, Matrix.mul_apply, Fin.sum_univ_two, hu, hv]

private theorem unique_repMat (q : ℕ) (hq : q.Prime) (i j : Fin (q + 1)) (B : IMat)
    (hb : repMat q i = B * repMat q j) : i = j := by
  letI : Fact q.Prime := ⟨hq⟩
  have entry (r s : Fin 2) := congrArg (fun A : IMat => (A r s : ZMod q)) hb
  by_cases hi : i.val = q
  · by_cases hj : j.val = q
    · exact Fin.ext (hi.trans hj.symm)
    have hc : (B 1 0 : ZMod q) = 0 := by
      simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two] using (entry 1 0).symm
    have he : (1 : ZMod q) = 0 := by
      simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two, hc, ZMod.natCast_self]
        using entry 1 1
    exact (one_ne_zero he).elim
  by_cases hj : j.val = q
  · have he : (1 : ZMod q) = 0 := by
      simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two, ZMod.natCast_self]
        using entry 0 0
    exact (one_ne_zero he).elim
  have ha : (B 0 0 : ZMod q) = 1 := by
    simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two] using (entry 0 0).symm
  have he : (i.val : ZMod q) = (j.val : ZMod q) := by
    simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two, ha, ZMod.natCast_self]
      using entry 0 1
  have hi' : i.val < q := by omega
  have hj' : j.val < q := by omega
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using congrArg ZMod.val he

private theorem translate_repMat (m q : ℕ) (hq : q.Prime) (h : ¬ q ∣ m) (a : Gamma0 m)
    (j : Fin (q + 1)) :
    ∃ (k : Fin (q + 1)) (b : Gamma0 m), repMat q j * a.val.val = b.val.val * repMat q k := by
  have hd : (repMat q j * a.val.val).det = q := by
    rw [Matrix.det_mul, det_repMat, a.val.property, mul_one]
  obtain ⟨k, B, hb⟩ := factor_prime q hq _ hd
  have hB : B.det = 1 := by
    rw [hb, Matrix.det_mul, det_repMat] at hd
    exact mul_right_cancel₀ (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0)
      (hd.trans (one_mul _).symm)
  have ha : (a.val.val 1 0 : ZMod m) = 0 := Gamma0_mem.mp a.property
  have hz : (B 1 0 : ZMod m) * (repMat q k 0 0 : ZMod m) = 0 := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, repMat_lower, Int.cast_add,
      Int.cast_mul, Int.cast_zero, ha, mul_zero, zero_mul, add_zero] using
      congrArg (fun M : IMat => (M 1 0 : ZMod m)) hb.symm
  have hu : IsUnit (repMat q k 0 0 : ZMod m) := by
    by_cases hk : k.val = q
    · simpa [repMat, hk] using ZMod.isUnit_prime_of_not_dvd hq h
    · simp [repMat, hk]
  refine ⟨k, ⟨⟨B, hB⟩, Gamma0_mem.mpr ?_⟩, hb⟩
  exact hu.mul_left_eq_zero.mp hz

private theorem perm (m q : ℕ) (hm : 0 < m) (hq : q.Prime) (h : ¬ q ∣ m) (a : Gamma0 m) :
    let α := fun (j : Fin (q + 1)) (z : ℍ) =>
      if j.val = q then ofComplex ((q : ℂ) * (z : ℂ))
      else ofComplex (((z : ℂ) + (j.val : ℂ)) / (q : ℂ))
    ∃ (σ : Equiv.Perm (Fin (q + 1))) (δ : Fin (q + 1) → Gamma0 m), ∀ j z,
      α j ((a : SL(2, ℤ)) • z) = ((δ j : SL(2, ℤ)) • α (σ j) z) := by
  intro α
  choose f δ hδ using translate_repMat m q hq h a
  have hinj : Function.Injective f := by
    intro i j hij
    let B : IMat := (δ i).val.val * ((δ j).val⁻¹).val
    have hd : B * (δ j).val.val = (δ i).val.val := by
      change ((δ i).val * (δ j).val⁻¹ * (δ j).val).val = _
      rw [inv_mul_cancel_right]
    have ha : a.val.val * (a.val⁻¹).val = (1 : IMat) := by
      change (a.val * a.val⁻¹).val = _
      rw [mul_inv_cancel]
      rfl
    have he : repMat q i * a.val.val = B * (repMat q j * a.val.val) := by
      rw [hδ i, hδ j, hij, ← mul_assoc, hd]
    apply unique_repMat q hq i j B
    calc
      repMat q i = repMat q i * a.val.val * (a.val⁻¹).val := by rw [mul_assoc, ha, mul_one]
      _ = B * repMat q j := by rw [he, mul_assoc B, mul_assoc (repMat q _), ha, mul_one]
  let φ : IMat →+* Matrix (Fin 2) (Fin 2) ℝ := (algebraMap ℤ ℝ).mapMatrix
  have hpos (i : Fin (q + 1)) : 0 < (φ (repMat q i)).det := by
    unfold φ
    rw [← RingHom.map_det, det_repMat, map_natCast]
    exact Nat.cast_pos.mpr hq.pos
  let G (i : Fin (q + 1)) : GL (Fin 2) ℝ :=
    GeneralLinearGroup.mkOfDetNeZero (φ (repMat q i)) (hpos i).ne'
  have act (i : Fin (q + 1)) (z : ℍ) : α i z = G i • z := by
    have hp : 0 < (G i).det.val := hpos i
    have coeff (r s : Fin 2) : G i r s = (repMat q i r s : ℝ) := rfl
    rw [← ofComplex_apply (G i • z), coe_smul_of_det_pos hp]
    by_cases hi : i.val = q <;> simp [α, num, denom, coeff, repMat, hi]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), δ, ?_⟩
  intro j z
  have hg : G j * SpecialLinearGroup.mapGL ℝ a.val =
      SpecialLinearGroup.mapGL ℝ (δ j).val * G (f j) := by
    apply Units.ext
    have he := congrArg φ (hδ j)
    rw [map_mul, map_mul] at he
    exact he
  rw [act, act]
  change G j • (SpecialLinearGroup.mapGL ℝ a.val • z) =
    SpecialLinearGroup.mapGL ℝ (δ j).val • (G (f j) • z)
  rw [← mul_smul, ← mul_smul, hg]

end HeckeCosets

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open IsDedekindDomain NumberField Ideal
open scoped MatrixGroups

/-!
# Simultaneous reduction of integral eigenvalue equations

Reduce all integral linear relations on a complex vector modulo a prime.
If they filled the whole space, lifting the standard basis would give an
integral matrix that kills the vector but reduces to the identity. A
linear functional annihilating the reduced relations therefore supplies
a nonzero solution to all of them at once.
-/

namespace SimultaneousKer

private lemma reduce_relations (n : ℕ) (v : Fin n → ℂ) (hv : v ≠ 0)
    (l : ℕ) [Fact l.Prime] :
    ∃ x : Fin n → ZMod l, x ≠ 0 ∧ ∀ r : Fin n → ℤ,
      (∑ i, (r i : ℂ) * v i) = 0 → (∑ i, (r i : ZMod l) * x i) = 0 := by
  let W : Submodule (ZMod l) (Fin n → ZMod l) :=
    { carrier := {y | ∃ r : Fin n → ℤ, (∀ i, (r i : ZMod l) = y i) ∧
          (∑ i, (r i : ℂ) * v i) = 0}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := by
        rintro y z ⟨r, hr, er⟩ ⟨s, hs, es⟩
        refine ⟨r + s, ?_, ?_⟩
        · intro i
          simp only [Pi.add_apply, Int.cast_add, hr, hs]
        · simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
            er, es, add_zero]
      smul_mem' := by
        rintro c y ⟨r, hr, er⟩
        refine ⟨fun i => (c.val : ℤ) * r i, ?_, ?_⟩
        · intro i
          simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, hr,
            Pi.smul_apply, smul_eq_mul]
        · simp only [Int.cast_mul, mul_assoc, ← Finset.mul_sum, er, mul_zero] }
  have hW : W ≠ ⊤ := by
    intro ht
    have liftRow (i : Fin n) : ∃ r : Fin n → ℤ,
        (∀ j, (r j : ZMod l) = (1 : Matrix (Fin n) (Fin n) (ZMod l)) i j) ∧
        (∑ j, (r j : ℂ) * v j) = 0 := by
      change (fun j => (1 : Matrix (Fin n) (Fin n) (ZMod l)) i j) ∈ W
      rw [ht]
      exact Submodule.mem_top
    choose r hr using liftRow
    let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of r
    have hm : (Int.castRingHom (ZMod l)).mapMatrix B = 1 := by
      ext i j
      exact (hr i).1 j
    have hc : ((Int.castRingHom ℂ).mapMatrix B).mulVec v = 0 := by
      funext i
      exact (hr i).2
    have hd : B.det = 0 := by
      by_contra hn
      apply hv
      refine Matrix.eq_zero_of_mulVec_eq_zero ?_ hc
      rw [← RingHom.map_det]
      exact Int.cast_ne_zero.mpr hn
    have h := (Int.castRingHom (ZMod l)).map_det B
    rw [hd, map_zero, hm, Matrix.det_one] at h
    exact zero_ne_one h
  obtain ⟨φ, hφ, hk⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hW)
  let b := Pi.basisFun (ZMod l) (Fin n)
  let x : Fin n → ZMod l := fun i => φ (b i)
  have repr (y : Fin n → ZMod l) : (∑ i, y i * x i) = φ y := by
    simpa only [b, x, map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul]
      using congrArg φ (b.sum_repr y)
  have hx : x ≠ 0 := by
    intro hz
    apply hφ
    apply LinearMap.ext
    intro y
    rw [← repr y, hz]
    simp
  refine ⟨x, hx, ?_⟩
  intro r hr
  have hmem : (fun i => (r i : ZMod l)) ∈ W := ⟨r, fun _ => rfl, hr⟩
  exact (repr (fun i => (r i : ZMod l))).trans (LinearMap.mem_ker.mp (hk hmem))

private def shifted {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (a : ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => M i j - if i = j then a else 0

private lemma shifted_iff {n : ℕ} {K : Type} [Field K]
    (M : Matrix (Fin n) (Fin n) ℤ) (a : ℤ) (x : Fin n → K) :
    ((shifted M a).map (Int.castRingHom K)).mulVec x = 0 ↔
      (M.map (Int.castRingHom K)).mulVec x = (a : K) • x := by
  have h : (shifted M a).map (Int.castRingHom K) =
      M.map (Int.castRingHom K) - (a : K) • (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    by_cases he : i = j <;> simp [shifted, Matrix.one_apply, he]
  rw [h, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]

theorem transfer (n : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) ℤ) (a : ℕ → ℤ)
    (S : Set ℕ) (v : Fin n → ℂ) (hv : v ≠ 0)
    (he : ∀ q ∈ S, ((T q).map (Int.castRingHom ℂ)).mulVec v = (a q : ℂ) • v)
    (l : ℕ) [Fact l.Prime] :
    ∃ x : Fin n → ZMod l, x ≠ 0 ∧ ∀ q ∈ S,
      ((T q).map (Int.castRingHom (ZMod l))).mulVec x = (a q : ZMod l) • x := by
  obtain ⟨x, hx, hrel⟩ := reduce_relations n v hv l
  refine ⟨x, hx, ?_⟩
  intro q hq
  apply (shifted_iff (T q) (a q) x).mp
  have hqv := (shifted_iff (T q) (a q) v).mpr (he q hq)
  funext i
  exact hrel (fun j => shifted (T q) (a q) i j) (congrFun hqv i)

end SimultaneousKer

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open IsDedekindDomain NumberField Ideal
open scoped MatrixGroups

set_option maxHeartbeats 1700000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  classical
  intro m hm
  obtain ⟨n,A,γ,hA⟩ := CycleBasis.basis m hm
  let α := fun (q : ℕ) => fun (j : Fin (q+1)) (z : ℍ) => if j.val = q then
        ofComplex ((q : ℂ) * (z : ℂ)) else ofComplex (((z : ℂ) + (j.val : ℂ)) / (q : ℂ))
  have hu (q : ℕ) (h : q.Prime ∧ ¬ q ∣ m) (i : Fin n) :
      ∃ (σ : Equiv.Perm (Fin (q+1))) (δ : Fin (q+1) → Gamma0 m),
        ∀ j z, α q j ((γ i : SL(2, ℤ)) • z) = (δ j : SL(2, ℤ)) • α q (σ j) z :=
    HeckeCosets.perm m q hm h.1 h.2 (γ i)
  choose σ δ hδ using hu
  let T : ℕ → Matrix (Fin n) (Fin n) ℤ := fun q =>
    if h : q.Prime ∧ ¬ q ∣ m then Matrix.of (fun i k => ∑ j, A (δ q h i j) k) else 0
  refine ⟨n,A,γ,T,hA,?_,?_⟩
  · intro q hq hqm i
    have h := And.intro hq hqm
    exact ⟨σ q h i,δ q h i,hδ q h i,fun k => by simp only [T, dif_pos h, Matrix.of_apply]⟩
  · intro S _ hmS a f hf he l _
    haveI : NeZero m := ⟨hm.ne'⟩
    obtain ⟨F,u,hF,hu₀,hadd,hd⟩ := Periods.nonzero f hf
    let x := fun i => u (γ i)
    have hx : x ≠ 0 := by
      intro heq
      apply hu₀
      funext b
      rw [hA.2.2 u hadd b]
      change ∑ j, (A b j : ℂ) * x j = 0
      simp [heq]
    let U := {q : ℕ | q.Prime ∧ ¬ q ∣ S}
    suffices hxT : ∀ q ∈ U, ((T q).map (Int.castRingHom ℂ)).mulVec x = (a q : ℂ) • x by
      obtain ⟨y,hy,hyT⟩ := SimultaneousKer.transfer n T a U x hx hxT l
      exact ⟨y,hy,fun q hq hS => hyT q ⟨hq,hS⟩⟩
    rintro q ⟨hq,hS⟩
    have h : q.Prime ∧ ¬ q ∣ m := ⟨hq,fun hd => hS (dvd_trans hd hmS)⟩
    obtain ⟨c,hc⟩ := HeckePrimitive.const q hq (a q) F f hF (he q hq hS)
    change ∀ z : ℍ, (∑ j, F (α q j z)) = (a q : ℂ) * F z + c at hc
    funext i
    let z := UpperHalfPlane.I
    have hm₁ (k : Fin n) : T q i k = ∑ j, A (δ q h i j) k := by
      simp only [T, dif_pos h, Matrix.of_apply]
    calc
      _ = ∑ j, u (δ q h i j) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
          hm₁, Int.cast_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (hA.2.2 u hadd (δ q h i j)).symm
      _ = ∑ j, (F (α q j ((γ i : SL(2, ℤ)) • z)) - F (α q (σ q h i j) z)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hδ q h i j, hd]
      _ = (a q : ℂ) * u (γ i) := by
        rw [Finset.sum_sub_distrib, Equiv.sum_comp (σ q h i) (fun j => F (α q j z)),
          hc, hc, ← hd (γ i) z]
        ring
      _ = _ := rfl
