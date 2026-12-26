import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1
import Mathlib

/-!
Separable factors with Property Gamma satisfy the distance-to-commutant bound with constant `3`.
1. `good_double`: a halving projection `p`, almost central on finite data, and its partial isometry
   give `2 x 2` matrix units. After an average of the operator over the matrix units, the form of
   the commutator on size `2 n` splits into two forms of size `n`, with no loss in the constant.
2. `amp_of_gamma`: the averaged operator `S` satisfies `‖T - S‖ ≤ s`, so all matrix amplifications
   have the bound `3 s`.
3. `dist_of_amp`: the amplified bound controls the distance to the commutant.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H3

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

noncomputable section

section SecB

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def diagOp (n : ℕ) (T : H →L[ℂ] H) :
    PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => T.comp (PiLp.proj 2 (fun _ : Fin n => H) i))

private lemma diagOp_apply (n : ℕ) (T : H →L[ℂ] H) (w : PiLp 2 (fun _ : Fin n => H)) (i : Fin n) :
    diagOp n T w i = T (w i) := rfl

private lemma diagOp_adjoint (n : ℕ) (X : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (diagOp n X) = diagOp n (ContinuousLinearMap.adjoint X) := by
  apply ContinuousLinearMap.ext
  intro w₁
  apply ext_inner_right ℂ
  intro w₂
  rw [adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (adjoint_inner_left X (w₂ i) (w₁ i)).symm

private lemma diagOp_mul (n : ℕ) (X Y : H →L[ℂ] H) :
    diagOp n (X * Y) = diagOp n X * diagOp n Y := by
  ext w i; rfl

private lemma diagOp_one (n : ℕ) :
    diagOp n (1 : H →L[ℂ] H) = 1 := by
  ext w i; rfl

private lemma isSelfAdjoint_starProjection_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (L : Submodule ℂ E) [L.HasOrthogonalProjection] :
    IsSelfAdjoint L.starProjection := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  exact Submodule.inner_starProjection_left_eq_right L x y

private lemma isStarProjection_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (L : Submodule ℂ E) [L.HasOrthogonalProjection] :
    IsStarProjection L.starProjection :=
  ⟨Submodule.isIdempotentElem_starProjection L, isSelfAdjoint_starProjection_sub L⟩

private lemma starProjection_norm_apply_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P : E →L[ℂ] E} (hP : IsStarProjection P) (x : E) :
    ‖P x‖ ≤ ‖x‖ := by
  have hsa : ContinuousLinearMap.adjoint P = P := hP.isSelfAdjoint
  have hsq : ‖P x‖ ^ 2 ≤ ‖P x‖ * ‖x‖ := by
    have h1 : (‖P x‖ : ℝ) ^ 2 = RCLike.re ⟪P x, P x⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      change ‖P x‖ ^ 2 = (((‖P x‖ : ℝ) : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : ⟪P x, P x⟫_ℂ = ⟪P x, x⟫_ℂ := by
      calc ⟪P x, P x⟫_ℂ = ⟪ContinuousLinearMap.adjoint P (P x), x⟫_ℂ := by
            rw [← adjoint_inner_left]
        _ = ⟪(P * P) x, x⟫_ℂ := by rw [hsa]; rfl
        _ = ⟪P x, x⟫_ℂ := by rw [hP.isIdempotentElem.eq]
    rw [h1, h2]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hx : ‖P x‖ = 0
  · rw [hx]; exact norm_nonneg x
  · have hpos : 0 < ‖P x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    nlinarith

private lemma isClosed_centralizer_wot (M : Set (H →L[ℂ] H)) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' Set.centralizer M : Set (H →WOT[ℂ] H)) := by
  have heq : (ContinuousLinearMapWOT.ofCLM '' Set.centralizer M : Set (H →WOT[ℂ] H)) =
      ⋂ Y ∈ M, ⋂ a : H, ⋂ b : H,
        {A : H →WOT[ℂ] H |
          (innerSL ℂ b) (A (Y a)) = (innerSL ℂ (ContinuousLinearMap.adjoint Y b)) (A a)} := by
    ext A
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨X, hX, rfl⟩ Y hY a b
      have hYX : Y * X = X * Y := hX Y hY
      change ⟪b, X (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, X a⟫_ℂ
      rw [adjoint_inner_left]
      exact congrArg (fun f : H →L[ℂ] H => ⟪b, f a⟫_ℂ) hYX.symm
    · intro h
      refine ⟨A.toCLM, ?_, rfl⟩
      intro Y hY
      ext a
      apply ext_inner_left ℂ
      intro b
      have hab := h Y hY a b
      change ⟪b, A.toCLM (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, A.toCLM a⟫_ℂ at hab
      rw [adjoint_inner_left] at hab
      exact hab.symm
  rw [heq]
  apply isClosed_biInter
  intro Y _
  apply isClosed_iInter
  intro a
  apply isClosed_iInter
  intro b
  exact isClosed_eq
    (ContinuousLinearMapWOT.continuous_dual_apply (Y a) (innerSL ℂ b))
    (ContinuousLinearMapWOT.continuous_dual_apply a (innerSL ℂ (ContinuousLinearMap.adjoint Y b)))

private lemma isCompact_closedBall_wot (T : H →L[ℂ] H) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (H →WOT[ℂ] H)) := by
  have hshift : (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (H →WOT[ℂ] H)) =
      (fun A : H →WOT[ℂ] H => ContinuousLinearMapWOT.ofCLM T + A) ''
        (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r) := by
    ext A
    simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨ContinuousLinearMapWOT.ofCLM (X - T), ⟨X - T, hX, rfl⟩, ?_⟩
      apply ContinuousLinearMapWOT.toCLM_injective
      change T + (X - T) = X
      abel
    · rintro ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
      refine ⟨T + Z, ?_, ?_⟩
      · simpa using hZ
      · rfl
  rw [hshift]
  apply IsCompact.image _ (continuous_const.add continuous_id)
  set K : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r
  set ind := ContinuousLinearMapWOT.inducingFn (RingHom.id ℂ) H H
  rw [(ContinuousLinearMapWOT.isInducing_inducingFn (σ := RingHom.id ℂ) (E := H) (F := H)).isCompact_iff]
  set B : Set ((H × StrongDual ℂ H) → ℂ) :=
    Set.univ.pi (fun p => Metric.closedBall (0 : ℂ) (r * ‖p.1‖ * ‖p.2‖))
  have hB_cpct : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hsub : ind '' K ⊆ B := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩ p _
    simp only [Metric.mem_closedBall, dist_zero_right] at hA ⊢
    change ‖p.2 (A p.1)‖ ≤ r * ‖p.1‖ * ‖p.2‖
    calc ‖p.2 (A p.1)‖ ≤ ‖p.2‖ * ‖A p.1‖ := p.2.le_opNorm _
      _ ≤ ‖p.2‖ * (‖A‖ * ‖p.1‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖p.2‖ * (r * ‖p.1‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _)
      _ = r * ‖p.1‖ * ‖p.2‖ := by ring
  have hclosed : IsClosed (ind '' K) := by
    rw [← closure_subset_iff_isClosed]
    intro φ hφ
    have hpt : ∀ (F : ((H × StrongDual ℂ H) → ℂ) → ℂ), Continuous F →
        (∀ A : H →L[ℂ] H, ‖A‖ ≤ r → F (ind (ContinuousLinearMapWOT.ofCLM A)) = 0) →
        F φ = 0 := by
      intro F hF hzero
      have hmem : φ ∈ closure (F ⁻¹' {0}) := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        simp only [Metric.mem_closedBall, dist_zero_right] at hA
        exact hzero A hA
      have hcl : IsClosed (F ⁻¹' {0}) := isClosed_singleton.preimage hF
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hbound : ∀ x y, ‖φ (x, y)‖ ≤ r * ‖x‖ * ‖y‖ := by
      intro x y
      have hcl : IsClosed {ψ : (H × StrongDual ℂ H) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} :=
        isClosed_le (continuous_norm.comp (continuous_apply (x, y))) continuous_const
      have hmem : φ ∈ closure {ψ : (H × StrongDual ℂ H) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        have hb := hsub ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, hA, rfl⟩, rfl⟩ (x, y) trivial
        simpa [Metric.mem_closedBall, dist_zero_right] using hb
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hadd_x : ∀ x₁ x₂ y, φ (x₁ + x₂, y) = φ (x₁, y) + φ (x₂, y) := fun x₁ x₂ y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x₁ + x₂, y) - (ψ (x₁, y) + ψ (x₂, y)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_add])
    have hsmul_x : ∀ (c : ℂ) x y, φ (c • x, y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (c • x, y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_smul])
    have hadd_y : ∀ x y₁ y₂, φ (x, y₁ + y₂) = φ (x, y₁) + φ (x, y₂) := fun x y₁ y₂ =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, y₁ + y₂) - (ψ (x, y₁) + ψ (x, y₂)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    have hsmul_y : ∀ (c : ℂ) x y, φ (x, c • y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, c • y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    let lfun : H → StrongDual ℂ H := fun x =>
      LinearMap.mkContinuous
        { toFun := fun z => star (φ (x, innerSL ℂ z))
          map_add' := fun z₁ z₂ => by simp [map_add, hadd_y]
          map_smul' := fun c z => by
            simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, hsmul_y, star_mul',
              star_star, smul_eq_mul] }
        (r * ‖x‖)
        (fun z => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_star]
          have := hbound x (innerSL ℂ z)
          rwa [innerSL_apply_norm] at this)
    let Af : H → H := fun x => (InnerProductSpace.toDual ℂ H).symm (lfun x)
    have hAf_inner : ∀ x z : H, ⟪z, Af x⟫_ℂ = φ (x, innerSL ℂ z) := by
      intro x z
      have h1 : ⟪Af x, z⟫_ℂ = lfun x z := InnerProductSpace.toDual_symm_apply
      have h2 : ⟪z, Af x⟫_ℂ = star (⟪Af x, z⟫_ℂ) := (inner_conj_symm z (Af x)).symm
      rw [h2, h1]
      change star (star (φ (x, innerSL ℂ z))) = φ (x, innerSL ℂ z)
      exact star_star _
    let A : H →L[ℂ] H := LinearMap.mkContinuous
      { toFun := Af
        map_add' := fun x₁ x₂ => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_add_right, hAf_inner, hAf_inner, hAf_inner, hadd_x]
        map_smul' := fun c x => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_smul_right, hAf_inner, hAf_inner, hsmul_x]; rfl }
      r
      (fun x => by
        change ‖Af x‖ ≤ r * ‖x‖
        have h1 : ‖Af x‖ = ‖lfun x‖ := (InnerProductSpace.toDual ℂ H).symm.norm_map _
        rw [h1]
        exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hr (norm_nonneg x)) _)
    have hAn : ‖A‖ ≤ r := LinearMap.mkContinuous_norm_le _ hr _
    refine ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, by simpa [Metric.mem_closedBall] using hAn, rfl⟩, ?_⟩
    funext ⟨x, y⟩
    set z : H := (InnerProductSpace.toDual ℂ H).symm y
    have hy_eq : y = innerSL ℂ z := by
      ext w
      change y w = ⟪z, w⟫_ℂ
      exact (InnerProductSpace.toDual_symm_apply).symm
    rw [hy_eq]
    exact hAf_inner x z
  exact hB_cpct.of_isClosed_subset hclosed hsub

private lemma wot_functional_eq_fin_sum (f : StrongDual ℂ (H →WOT[ℂ] H)) :
    ∃ (m : ℕ) (x y : Fin m → H), ∀ A : H →L[ℂ] H,
      f (ContinuousLinearMapWOT.ofCLM A) = ∑ i : Fin m, ⟪y i, A (x i)⟫_ℂ := by
  classical
  have hmem : f ⁻¹' Metric.ball (0 : ℂ) 1 ∈ nhds (0 : H →WOT[ℂ] H) :=
    f.continuous.continuousAt.preimage_mem_nhds (by simp [Metric.ball_mem_nhds])
  rw [(ContinuousLinearMapWOT.hasBasis_seminorms (σ := RingHom.id ℂ) (E := H) (F := H)).mem_iff] at hmem
  rcases hmem with ⟨U, hU, hsub⟩
  rw [SeminormFamily.basisSets_iff] at hU
  rcases hU with ⟨s, r, hr, rfl⟩
  let Φ : (H →WOT[ℂ] H) →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun A p => p.1.2 (A p.1.1)
      map_add' := fun A B => by ext p; simp
      map_smul' := fun c A => by ext p; simp }
  have hker : LinearMap.ker Φ ≤ LinearMap.ker f.toLinearMap := by
    intro A hA
    rw [LinearMap.mem_ker] at hA ⊢
    by_contra hfA
    have hfpos : 0 < ‖f A‖ := norm_pos_iff.mpr hfA
    set c : ℂ := ((‖f A‖⁻¹ * 2 : ℝ) : ℂ)
    have hcA : c • A ∈ (s.sup (ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H)).ball 0 r := by
      rw [Seminorm.mem_ball_zero]
      have hsup0 : (s.sup (ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H)) (c • A) = 0 := by
        apply le_antisymm _ (apply_nonneg _ _)
        rw [Seminorm.finset_sup_apply]
        have hle_nn : (s.sup (fun p => (⟨ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H p (c • A),
            apply_nonneg _ _⟩ : NNReal))) ≤ (0 : NNReal) := by
          apply Finset.sup_le
          intro p hp
          change ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H p (c • A) ≤ 0
          have hp0 : p.2 (A p.1) = 0 := congrFun hA ⟨p, hp⟩
          change ‖p.2 ((c • A) p.1)‖ ≤ 0
          have : p.2 ((c • A) p.1) = c * p.2 (A p.1) := by simp
          rw [this, hp0, mul_zero, norm_zero]
        exact_mod_cast hle_nn
      rw [hsup0]
      exact hr
    have hball := hsub hcA
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_smul, norm_smul] at hball
    have hc_norm : ‖c‖ = ‖f A‖⁻¹ * 2 := by
      simp [c, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hfpos.le) (by norm_num : (0 : ℝ) ≤ 2))]
    rw [hc_norm, mul_assoc, mul_comm 2, ← mul_assoc, inv_mul_cancel₀ hfpos.ne', one_mul] at hball
    linarith
  let fQ : ((H →WOT[ℂ] H) ⧸ LinearMap.ker Φ) →ₗ[ℂ] ℂ :=
    Submodule.liftQ (LinearMap.ker Φ) f.toLinearMap hker
  let eRange : ((H →WOT[ℂ] H) ⧸ LinearMap.ker Φ) ≃ₗ[ℂ] LinearMap.range Φ := Φ.quotKerEquivRange
  let fR : LinearMap.range Φ →ₗ[ℂ] ℂ := fQ.comp eRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := LinearMap.exists_extend fR
  let eFin : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  refine ⟨Fintype.card s, fun i => (eFin.symm i).1.1,
    fun i => star (g (Pi.single (M := fun _ : s => ℂ) (eFin.symm i) (1 : ℂ))) •
      (InnerProductSpace.toDual ℂ H).symm (eFin.symm i).1.2, ?_⟩
  intro A
  have hf_eq : f (ContinuousLinearMapWOT.ofCLM A) = g (Φ (ContinuousLinearMapWOT.ofCLM A)) := by
    have h1 : f (ContinuousLinearMapWOT.ofCLM A) =
        fR (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)) := by
      change f.toLinearMap (ContinuousLinearMapWOT.ofCLM A) =
        fQ (eRange.symm (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)))
      have h2 : eRange.symm (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)) =
          Submodule.Quotient.mk (ContinuousLinearMapWOT.ofCLM A) := by
        apply eRange.injective
        rw [LinearEquiv.apply_symm_apply]
        rfl
      rw [h2]
      rfl
    rw [h1]
    exact (LinearMap.congr_fun hg (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A))).symm
  rw [hf_eq]
  have hpi : Φ (ContinuousLinearMapWOT.ofCLM A) =
      ∑ p : s, (Φ (ContinuousLinearMapWOT.ofCLM A) p) • Pi.single (M := fun _ : s => ℂ) p (1 : ℂ) := by
    ext q
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hpi, map_sum]
  rw [← eFin.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul, smul_eq_mul, inner_smul_left, star_star, Φ, LinearMap.coe_mk, AddHom.coe_mk]
  have hdual : ⟪(InnerProductSpace.toDual ℂ H).symm (eFin.symm i).1.2, A (eFin.symm i).1.1⟫_ℂ =
      (eFin.symm i).1.2 (A (eFin.symm i).1.1) := InnerProductSpace.toDual_symm_apply
  rw [hdual, mul_comm, ← Complex.star_def, star_star]
  rfl

private lemma finite_rank_svd_normalize {m : ℕ} (x y : Fin m → H) (T : H →L[ℂ] H)
    {S : Set (H →L[ℂ] H)} {r' δ : ℝ} (hr'0 : 0 < r') (hδ : 0 < δ)
    (hann : ∀ X ∈ S, ∑ i : Fin m, ⟪y i, X (x i)⟫_ℂ = 0)
    (hsep : ∀ Z : H →L[ℂ] H, ‖Z‖ ≤ 1 →
      r' * ‖∑ i : Fin m, ⟪y i, Z (x i)⟫_ℂ‖ ≤ ‖∑ i : Fin m, ⟪y i, T (x i)⟫_ℂ‖ - δ) :
    ∃ (n : ℕ) (u v : Fin n → H),
      (∑ j, ‖u j‖ ^ 2 ≤ 1) ∧ (∑ j, ‖v j‖ ^ 2 ≤ 1) ∧
      (∀ X ∈ S, ∑ j, ⟪X (u j), v j⟫_ℂ = 0) ∧
      r' < ‖∑ j, ⟪T (u j), v j⟫_ℂ‖ := by
  let φ : (H →L[ℂ] H) → ℂ := fun A => ∑ i : Fin m, ⟪y i, A (x i)⟫_ℂ
  let F : H →L[ℂ] H := ∑ i : Fin m, (innerSL ℂ (y i)).smulRight (x i)
  have hF_apply : ∀ w : H, F w = ∑ i : Fin m, ⟪y i, w⟫_ℂ • x i := by
    intro w; simp [F]
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range y)
  haveI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range y)
  have hFadj_mem : ∀ z : H, ContinuousLinearMap.adjoint F z ∈ W := by
    intro z
    have hFadj : ContinuousLinearMap.adjoint F z = ∑ i : Fin m, ⟪x i, z⟫_ℂ • y i := by
      apply ext_inner_right ℂ
      intro w
      rw [adjoint_inner_left, hF_apply, inner_sum, sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      simp only [inner_smul_right, inner_smul_left, inner_conj_symm]
      ring
    rw [hFadj]
    exact Submodule.sum_mem W fun i _ => Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩)
  let G : W →ₗ[ℂ] W :=
    { toFun := fun w => ⟨ContinuousLinearMap.adjoint F (F w.1), hFadj_mem _⟩
      map_add' := fun w₁ w₂ => by ext; simp [map_add]
      map_smul' := fun c w => by ext; simp [map_smul] }
  have hG_sym : G.IsSymmetric := by
    intro w₁ w₂
    change ⟪ContinuousLinearMap.adjoint F (F w₁.1), w₂.1⟫_ℂ =
      ⟪w₁.1, ContinuousLinearMap.adjoint F (F w₂.1)⟫_ℂ
    rw [adjoint_inner_left, adjoint_inner_right]
  set d : ℕ := Module.finrank ℂ W
  let b : OrthonormalBasis (Fin d) ℂ W := hG_sym.eigenvectorBasis rfl
  let ev : Fin d → ℝ := hG_sym.eigenvalues rfl
  have hGb : ∀ j : Fin d, G (b j) = (ev j : ℂ) • b j := fun j => by
    apply b.repr.injective
    ext k
    rw [hG_sym.eigenvectorBasis_apply_self_apply rfl (b j) k, map_smul, PiLp.smul_apply]
    simp only [smul_eq_mul]
    rw [b.repr_self]
    by_cases hkj : k = j
    · subst hkj; simp [ev]
    · simp [EuclideanSpace.single_apply, hkj]
  have hFF : ∀ j k : Fin d, ⟪F (b j).1, F (b k).1⟫_ℂ = if j = k then (ev j : ℂ) else 0 := by
    intro j k
    have h1 : ⟪F (b j).1, F (b k).1⟫_ℂ = ⟪(G (b j)).1, (b k).1⟫_ℂ := by
      rw [← adjoint_inner_left]; rfl
    rw [h1, hGb j]
    change ⟪(ev j : ℂ) • (b j), b k⟫_ℂ = _
    rw [inner_smul_left, Complex.conj_ofReal, orthonormal_iff_ite.mp b.orthonormal j k]
    split_ifs <;> simp
  have hev_nn : ∀ j : Fin d, 0 ≤ ev j := by
    intro j
    have h1 := hFF j j
    simp only [↓reduceIte] at h1
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at hre
    change (((‖F (b j).1‖ : ℝ) : ℂ) ^ 2).re = ev j at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hre]
    exact sq_nonneg _
  let σ : Fin d → ℝ := fun j => Real.sqrt (ev j)
  have hσ_sq : ∀ j : Fin d, σ j ^ 2 = ev j := fun j => Real.sq_sqrt (hev_nn j)
  have hσ_nn : ∀ j : Fin d, 0 ≤ σ j := fun j => Real.sqrt_nonneg _
  have hF_norm : ∀ j : Fin d, ‖F (b j).1‖ = σ j := by
    intro j
    have h1 := hFF j j
    simp only [↓reduceIte] at h1
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at hre
    change (((‖F (b j).1‖ : ℝ) : ℂ) ^ 2).re = ev j at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hσ_sq j] at hre
    nlinarith [norm_nonneg (F (b j).1), hσ_nn j]
  let gvec : Fin d → H := fun j => if σ j = 0 then 0 else ((σ j : ℂ)⁻¹) • F (b j).1
  have hg_inner : ∀ j k : Fin d, ⟪gvec j, gvec k⟫_ℂ = if j = k ∧ σ j ≠ 0 then 1 else 0 := by
    intro j k
    by_cases hj : σ j = 0
    · simp [gvec, hj]
    by_cases hk : σ k = 0
    · by_cases hjk : j = k
      · subst hjk; exact absurd hk hj
      · simp [gvec, hj, hk, hjk]
    simp only [gvec, hj, hk, ↓reduceIte, inner_smul_left, inner_smul_right, hFF j k]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, hj, ne_eq, not_false_eq_true, and_self, map_inv₀, Complex.conj_ofReal]
      rw [← hσ_sq j]
      have hσc : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
      push_cast
      field_simp [hσc]
    · simp [hjk]
  have hg_norm_le : ∀ j : Fin d, ‖gvec j‖ ≤ 1 := by
    intro j
    by_cases hj : σ j = 0
    · simp [gvec, hj]
    · simp only [gvec, hj, ↓reduceIte, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (hσ_nn j), hF_norm j, inv_mul_cancel₀ hj, le_refl]
  have hφ_svd : ∀ A : H →L[ℂ] H, φ A = ∑ j : Fin d, (σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ := by
    intro A
    have hstep1 : ∑ j : Fin d, (σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ =
        ∑ j : Fin d, ⟪(b j).1, A (F (b j).1)⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : σ j = 0
      · have hFj0 : F (b j).1 = 0 := norm_eq_zero.mp (by rw [hF_norm j, hj])
        simp [gvec, hj, hFj0]
      · simp only [gvec, hj, ↓reduceIte, map_smul, inner_smul_right]
        have hσc : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
        rw [← mul_assoc, mul_inv_cancel₀ hσc, one_mul]
    rw [hstep1]
    simp_rw [hF_apply, map_sum, map_smul, inner_sum, inner_smul_right]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hyi_mem : y i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hyi_rep : (⟨y i, hyi_mem⟩ : W) = ∑ j : Fin d, ⟪b j, ⟨y i, hyi_mem⟩⟫_ℂ • b j :=
      (b.sum_repr' ⟨y i, hyi_mem⟩).symm
    have hyi_eq : y i = ∑ j : Fin d, ⟪(b j).1, y i⟫_ℂ • (b j).1 := by
      have := congrArg Subtype.val hyi_rep
      simpa using this
    conv_lhs => rw [hyi_eq]
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_left, inner_conj_symm]
  let Z : H →L[ℂ] H := ∑ j : Fin d, (innerSL ℂ (gvec j)).smulRight (b j).1
  have hZ_norm : ‖Z‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    have hZw : Z w = ∑ j : Fin d, ⟪gvec j, w⟫_ℂ • (b j).1 := by simp [Z]
    have hZw_sq : ‖Z w‖ ^ 2 = ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 := by
      have h1 : ‖(∑ j : Fin d, ⟪gvec j, w⟫_ℂ • b j : W)‖ ^ 2 = ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 := by
        have h2 := b.repr.norm_map (∑ j : Fin d, ⟪gvec j, w⟫_ℂ • b j)
        rw [← h2, PiLp.norm_sq_eq_of_L2]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
        have hsum : ∑ k : Fin d, (b.repr (⟪gvec k, w⟫_ℂ • b k)) j = ⟪gvec j, w⟫_ℂ := by
          rw [Finset.sum_eq_single j]
          · simp [b.repr_self]
          · intro k _ hkj
            simp [map_smul, b.repr_self, EuclideanSpace.single_apply, Ne.symm hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        exact congrArg (fun z => ‖z‖ ^ 2) hsum
      simpa [hZw] using h1
    have hbessel : ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      let J : Set (Fin d) := {j | σ j ≠ 0}
      have horth : Orthonormal ℂ (fun j : J => gvec j.1) := by
        rw [orthonormal_iff_ite]
        intro j k
        rw [hg_inner j.1 k.1]
        by_cases hjk : j = k
        · subst hjk
          have hj2 : σ j.1 ≠ 0 := j.2
          simp [hj2]
        · have hne : j.1 ≠ k.1 := fun h => hjk (Subtype.ext h)
          simp [hjk, hne]
      have hsum_eq : ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 =
          ∑ j : J, ‖⟪gvec j.1, w⟫_ℂ‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => σ j ≠ 0)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ σ j ≠ 0), ‖⟪gvec j, w⟫_ℂ‖ ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hσ0 : σ j = 0 := by simpa using (Finset.mem_filter.mp hj).2
          simp [gvec, hσ0]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun (j : Fin d) (hj : j ∈ Finset.univ.filter (fun j => σ j ≠ 0)) =>
            (⟨j, (Finset.mem_filter.mp hj).2⟩ : J)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro j _; exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
        · intro _ _; rfl
      rw [hsum_eq]
      exact horth.sum_inner_products_le w
    have hle_sq : ‖Z w‖ ^ 2 ≤ ‖w‖ ^ 2 := hZw_sq.le.trans hbessel
    nlinarith [norm_nonneg (Z w), norm_nonneg w]
  set C : ℝ := ∑ j : Fin d, σ j
  have hφZ : φ Z = (C : ℂ) := by
    rw [hφ_svd Z]
    simp only [C, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : σ j = 0
    · simp [hj]
    · have hZg : Z (gvec j) = (b j).1 := by
        simp only [Z, ContinuousLinearMap.sum_apply, smulRight_apply, innerSL_apply_apply]
        rw [Finset.sum_eq_single j]
        · rw [hg_inner j j]; simp [hj]
        · intro k _ hkj
          rw [hg_inner k j]; simp [hkj]
        · intro hmj; exact absurd (Finset.mem_univ j) hmj
      rw [hZg]
      have hb1 : ⟪(b j).1, (b j).1⟫_ℂ = 1 := by
        have h1 : ‖(b j).1‖ = 1 := b.orthonormal.1 j
        rw [inner_self_eq_norm_sq_to_K, h1]
        simp
      rw [hb1, mul_one]
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ => hσ_nn j
  have hsepZ := hsep Z hZ_norm
  have hφZ_norm : ‖φ Z‖ = C := by
    rw [hφZ, Complex.norm_real, Real.norm_of_nonneg hC_nn]
  rw [hφZ_norm] at hsepZ
  have hφT_pos : 0 < ‖φ T‖ := by
    have : 0 ≤ r' * C := mul_nonneg hr'0.le hC_nn
    linarith
  have hC_pos : 0 < C := by
    by_contra hC0
    have hCeq0 : C = 0 := le_antisymm (not_lt.mp hC0) hC_nn
    have hσ0 : ∀ j : Fin d, σ j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hσ_nn k)).mp hCeq0 j (Finset.mem_univ j)
    have hφT0 : φ T = 0 := by rw [hφ_svd T]; simp [hσ0]
    rw [hφT0, norm_zero] at hφT_pos
    exact lt_irrefl 0 hφT_pos
  let u : Fin d → H := fun j => ((Real.sqrt (σ j / C) : ℝ) : ℂ) • gvec j
  let v : Fin d → H := fun j => ((Real.sqrt (σ j / C) : ℝ) : ℂ) • (b j).1
  refine ⟨d, u, v, ?_, ?_, ?_, ?_⟩
  · calc ∑ j : Fin d, ‖u j‖ ^ 2
        = ∑ j : Fin d, (Real.sqrt (σ j / C) * ‖gvec j‖) ^ 2 := by
            apply Finset.sum_congr rfl; intro j _
            simp [u, norm_smul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ ∑ j : Fin d, (σ j / C) := by
            apply Finset.sum_le_sum; intro j _
            rw [mul_pow, Real.sq_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
            have hg2 : ‖gvec j‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (gvec j), hg_norm_le j]
            nlinarith [div_nonneg (hσ_nn j) hC_pos.le]
      _ = 1 := by rw [← Finset.sum_div, div_self hC_pos.ne']
  · apply le_of_eq
    calc ∑ j : Fin d, ‖v j‖ ^ 2
        = ∑ j : Fin d, (σ j / C) := by
            apply Finset.sum_congr rfl; intro j _
            have hb1 : ‖(b j).1‖ = 1 := b.orthonormal.1 j
            have hvj : ‖v j‖ = Real.sqrt (σ j / C) := by
              dsimp only [v]
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hb1, mul_one]
            rw [hvj]
            exact Real.sq_sqrt (div_nonneg (hσ_nn j) hC_pos.le)
      _ = 1 := by rw [← Finset.sum_div, div_self hC_pos.ne']
  · have hsum_uv : ∀ A : H →L[ℂ] H, ∑ j : Fin d, ⟪v j, A (u j)⟫_ℂ = ((C⁻¹ : ℝ) : ℂ) * φ A := by
      intro A
      rw [hφ_svd A, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [u, v, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ) =
          ((σ j / C : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
      calc ((Real.sqrt (σ j / C) : ℝ) : ℂ) * (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ)
          = (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ)) * ⟪(b j).1, A (gvec j)⟫_ℂ := by ring
        _ = ((σ j / C : ℝ) : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ := by rw [hsq]
        _ = ((C⁻¹ : ℝ) : ℂ) * ((σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ) := by push_cast; ring
    intro X hX
    have h1 : ∑ j : Fin d, ⟪v j, X (u j)⟫_ℂ = 0 := by
      rw [hsum_uv X]
      have hφX : φ X = 0 := hann X hX
      rw [hφX, mul_zero]
    have h2 : ∑ j : Fin d, ⟪X (u j), v j⟫_ℂ = star (∑ j : Fin d, ⟪v j, X (u j)⟫_ℂ) := by
      rw [star_sum]; apply Finset.sum_congr rfl; intro j _; exact (inner_conj_symm _ _).symm
    rw [h2, h1, star_zero]
  · have hsum_uv : ∑ j : Fin d, ⟪v j, T (u j)⟫_ℂ = ((C⁻¹ : ℝ) : ℂ) * φ T := by
      rw [hφ_svd T, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [u, v, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ) =
          ((σ j / C : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
      calc ((Real.sqrt (σ j / C) : ℝ) : ℂ) * (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ)
          = (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ)) * ⟪(b j).1, T (gvec j)⟫_ℂ := by ring
        _ = ((σ j / C : ℝ) : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ := by rw [hsq]
        _ = ((C⁻¹ : ℝ) : ℂ) * ((σ j : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ) := by push_cast; ring
    have h2 : ∑ j : Fin d, ⟪T (u j), v j⟫_ℂ = star (∑ j : Fin d, ⟪v j, T (u j)⟫_ℂ) := by
      rw [star_sum]; apply Finset.sum_congr rfl; intro j _; exact (inner_conj_symm _ _).symm
    rw [h2, norm_star, hsum_uv, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hC_pos.le)]
    rw [lt_inv_mul_iff₀' hC_pos]
    linarith

private def centralizerStarSubalgebra (M : StarSubalgebra ℂ (H →L[ℂ] H)) :
    StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := Set.centralizer (M : Set (H →L[ℂ] H))
  mul_mem' := fun {a b} ha hb X hX => by
    rw [← mul_assoc, ha X hX, mul_assoc, hb X hX, ← mul_assoc]
  one_mem' := fun X _ => by simp
  add_mem' := fun {a b} ha hb X hX => by rw [mul_add, add_mul, ha X hX, hb X hX]
  zero_mem' := fun X _ => by simp
  algebraMap_mem' := fun c X _ => by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  star_mem' := fun {a} ha X hX => by
    have h := congrArg star (ha (star X) (star_mem hX))
    simpa [star_mul] using h.symm

private lemma exists_finite_rank_annihilator
    (M : StarSubalgebra ℂ (H →L[ℂ] H))
    (T : H →L[ℂ] H) {r' : ℝ} (hr'0 : 0 < r')
    (hr' : r' < sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (H →L[ℂ] H)))) :
    ∃ (n : ℕ) (u v : Fin n → H),
      (∑ i, ‖u i‖ ^ 2 ≤ 1) ∧ (∑ i, ‖v i‖ ^ 2 ≤ 1) ∧
      (∀ Z ∈ Set.centralizer (M : Set (H →L[ℂ] H)), ∑ i, ⟪Z (u i), v i⟫_ℂ = 0) ∧
      r' < ‖∑ i, ⟪T (u i), v i⟫_ℂ‖ := by
  let S : StarSubalgebra ℂ (H →L[ℂ] H) := centralizerStarSubalgebra M
  set sW : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' (S : Set (H →L[ℂ] H))
  set tW : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r'
  have hs_conv : Convex ℝ sW := by
    intro a ha b hb u v hu hv huv
    rcases ha with ⟨X, hX, rfl⟩
    rcases hb with ⟨Y, hY, rfl⟩
    refine ⟨(u : ℂ) • X + (v : ℂ) • Y, S.add_mem (S.smul_mem hX _) (S.smul_mem hY _), ?_⟩
    apply ContinuousLinearMapWOT.toCLM_injective
    ext z; simp [Complex.real_smul]
  have hs_closed : IsClosed sW := isClosed_centralizer_wot (M : Set (H →L[ℂ] H))
  have ht_conv : Convex ℝ tW := by
    intro a ha b hb u v hu hv huv
    rcases ha with ⟨X, hX, rfl⟩
    rcases hb with ⟨Y, hY, rfl⟩
    refine ⟨u • X + v • Y, (convex_closedBall T r') hX hY hu hv huv, ?_⟩
    rfl
  have ht_cpct : IsCompact tW := isCompact_closedBall_wot T hr'0.le
  have hdisj : Disjoint sW tW := by
    rw [Set.disjoint_left]
    rintro _ ⟨X, hX, rfl⟩ ⟨Y, hY, hXY⟩
    have heq : X = Y := ContinuousLinearMapWOT.ofCLM_injective hXY.symm
    subst heq
    have hdist : ‖T - X‖ ≤ r' := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hY
      exact hY
    have hinf_le : sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (H →L[ℂ] H))) ≤ ‖T - X‖ :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨X, hX, rfl⟩
    linarith
  obtain ⟨f, a, b, hfa, hab, hfb⟩ :=
    RCLike.geometric_hahn_banach_closed_compact (𝕜 := ℂ) hs_conv hs_closed ht_conv ht_cpct hdisj
  have hfS : ∀ X ∈ S, f (ContinuousLinearMapWOT.ofCLM X) = 0 := by
    intro X hX
    by_contra hne
    set c : ℂ := ((a + 1 : ℝ) : ℂ) * (f (ContinuousLinearMapWOT.ofCLM X))⁻¹
    have hcX : c • X ∈ S := S.smul_mem hX c
    have h1 := hfa (ContinuousLinearMapWOT.ofCLM (c • X)) ⟨c • X, hcX, rfl⟩
    have h2 : f (ContinuousLinearMapWOT.ofCLM (c • X)) = ((a + 1 : ℝ) : ℂ) := by
      change f (c • ContinuousLinearMapWOT.ofCLM X) = _
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    rw [h2, RCLike.re_to_complex, Complex.ofReal_re] at h1
    linarith
  have ha_pos : 0 < a := by
    have h0 := hfa (ContinuousLinearMapWOT.ofCLM 0) ⟨0, S.zero_mem, rfl⟩
    rw [hfS 0 S.zero_mem, map_zero] at h0
    exact h0
  have hb_pos : 0 < b := lt_trans ha_pos hab
  obtain ⟨m, x, y, hf_rep⟩ := wot_functional_eq_fin_sum f
  apply finite_rank_svd_normalize x y T hr'0 hb_pos
  · intro X hX
    rw [← hf_rep X, hfS X hX]
  · intro Z hZ
    rw [← hf_rep Z, ← hf_rep T]
    by_cases hfZ : f (ContinuousLinearMapWOT.ofCLM Z) = 0
    · rw [hfZ, norm_zero, mul_zero]
      have hT := hfb (ContinuousLinearMapWOT.ofCLM T) ⟨T, Metric.mem_closedBall_self hr'0.le, rfl⟩
      have hle : RCLike.re (f (ContinuousLinearMapWOT.ofCLM T)) ≤ ‖f (ContinuousLinearMapWOT.ofCLM T)‖ :=
        Complex.re_le_norm (f (ContinuousLinearMapWOT.ofCLM T))
      linarith
    have hfZ_pos : 0 < ‖f (ContinuousLinearMapWOT.ofCLM Z)‖ := norm_pos_iff.mpr hfZ
    set phase : ℂ := star (f (ContinuousLinearMapWOT.ofCLM Z)) / (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ)
    have hphase_norm : ‖phase‖ = 1 := by
      simp [phase, norm_div, norm_star, Real.norm_of_nonneg hfZ_pos.le, div_self hfZ_pos.ne']
    set W_op : H →L[ℂ] H := T - ((r' : ℂ) * phase) • Z
    have hW_ball : W_op ∈ Metric.closedBall T r' := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have : W_op - T = -(((r' : ℂ) * phase) • Z) := by simp [W_op]
      rw [this, norm_neg, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'0.le,
        hphase_norm, mul_one]
      calc r' * ‖Z‖ ≤ r' * 1 := mul_le_mul_of_nonneg_left hZ hr'0.le
        _ = r' := mul_one r'
    have hW_gt := hfb (ContinuousLinearMapWOT.ofCLM W_op) ⟨W_op, hW_ball, rfl⟩
    have hfW : f (ContinuousLinearMapWOT.ofCLM W_op) =
        f (ContinuousLinearMapWOT.ofCLM T) - ((r' * ‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℝ) : ℂ) := by
      have hW_eq : ContinuousLinearMapWOT.ofCLM W_op =
          ContinuousLinearMapWOT.ofCLM T - ((r' : ℂ) * phase) • ContinuousLinearMapWOT.ofCLM Z := rfl
      rw [hW_eq, map_sub, map_smul, smul_eq_mul]
      congr 1
      have hmul : phase * f (ContinuousLinearMapWOT.ofCLM Z) = (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ) := by
        simp only [phase]
        have h1 : star (f (ContinuousLinearMapWOT.ofCLM Z)) * f (ContinuousLinearMapWOT.ofCLM Z) =
            ((‖f (ContinuousLinearMapWOT.ofCLM Z)‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [div_mul_eq_mul_div, h1]
        have hne : (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfZ_pos.ne'
        push_cast
        field_simp [hne]
      rw [mul_assoc, hmul, Complex.ofReal_mul]
    rw [hfW, map_sub] at hW_gt
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at hW_gt
    have hle : (f (ContinuousLinearMapWOT.ofCLM T)).re ≤ ‖f (ContinuousLinearMapWOT.ofCLM T)‖ :=
      Complex.re_le_norm (f (ContinuousLinearMapWOT.ofCLM T))
    linarith

private lemma exists_block_commutant_proj
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (n : ℕ) (u v : Fin n → H)
    (hann : ∀ X ∈ S, ∑ i, ⟪X (u i), v i⟫_ℂ = 0) :
    ∃ (Q_big : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H))
      (Q : Matrix (Fin n) (Fin n) (H →L[ℂ] H)),
      ‖Q_big‖ ≤ 1 ∧
      (∀ i j, Q i j ∈ Set.centralizer (S : Set (H →L[ℂ] H))) ∧
      (∀ w i, Q_big w i = ∑ j : Fin n, Q i j (w j)) ∧
      (∀ T : H →L[ℂ] H, ∑ i, ⟪T (u i), v i⟫_ℂ =
        ⟪(diagOp n T * Q_big - Q_big * diagOp n T) (WithLp.toLp 2 u), WithLp.toLp 2 v⟫_ℂ) := by
  set u_vec : PiLp 2 (fun _ : Fin n => H) := WithLp.toLp 2 u
  set v_vec : PiLp 2 (fun _ : Fin n => H) := WithLp.toLp 2 v
  let L_gen : Set (PiLp 2 (fun _ : Fin n => H)) := {w | ∃ X ∈ S, w = diagOp n X u_vec}
  let L_sub : Submodule ℂ (PiLp 2 (fun _ : Fin n => H)) := (Submodule.span ℂ L_gen).topologicalClosure
  haveI : CompleteSpace L_sub := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI : L_sub.HasOrthogonalProjection := inferInstance
  let Q_big : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) := L_sub.starProjection
  have hQ_proj : IsStarProjection Q_big := isStarProjection_sub L_sub
  have hQ_norm : ‖Q_big‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w; rw [one_mul]; exact starProjection_norm_apply_le hQ_proj w
  have hu_mem : u_vec ∈ L_sub :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, S.one_mem, by simp [diagOp_one]⟩)
  have hQu : Q_big u_vec = u_vec := Submodule.starProjection_eq_self_iff.mpr hu_mem
  have hv_orth : v_vec ∈ L_subᗮ := by
    intro w hw
    have hcl : IsClosed {z : PiLp 2 (fun _ : Fin n => H) | ⟪z, v_vec⟫_ℂ = 0} :=
      isClosed_singleton.preimage (continuous_id.inner continuous_const)
    have hspan : (Submodule.span ℂ L_gen : Set (PiLp 2 (fun _ : Fin n => H))) ⊆
        {z | ⟪z, v_vec⟫_ℂ = 0} := by
      intro z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by
          change ⟪a, v_vec⟫_ℂ = 0 at ha; change ⟪b, v_vec⟫_ℂ = 0 at hb
          change ⟪a + b, v_vec⟫_ℂ = 0; rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha => by
          change ⟪a, v_vec⟫_ℂ = 0 at ha
          change ⟪c • a, v_vec⟫_ℂ = 0; rw [inner_smul_left, ha, mul_zero]) hz
      rintro _ ⟨X, hX, rfl⟩
      show ⟪diagOp n X u_vec, v_vec⟫_ℂ = 0
      rw [PiLp.inner_apply]
      exact hann X hX
    have := closure_mono hspan hw
    rwa [hcl.closure_eq] at this
  have hQv : Q_big v_vec = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr hv_orth
  have hL_inv : ∀ X ∈ S, ∀ z ∈ L_sub, diagOp n X z ∈ L_sub := by
    intro X hX z hz
    have hpre : (Submodule.span ℂ L_gen : Set _) ⊆ (diagOp n X) ⁻¹' (L_sub : Set _) := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by simp only [Set.mem_preimage, map_add]; exact L_sub.add_mem ha hb)
        (fun c a _ ha => by simp only [Set.mem_preimage, map_smul]; exact L_sub.smul_mem c ha) hw
      rintro _ ⟨Y, hY, rfl⟩
      show diagOp n X (diagOp n Y u_vec) ∈ L_sub
      have hmul : diagOp n X (diagOp n Y u_vec) = diagOp n (X * Y) u_vec := by
        rw [diagOp_mul]; rfl
      rw [hmul]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨X * Y, S.mul_mem hX hY, rfl⟩)
    have hcl : IsClosed ((diagOp n X) ⁻¹' (L_sub : Set _)) :=
      (Submodule.isClosed_topologicalClosure _).preimage (diagOp n X).continuous
    have := closure_mono hpre hz
    rwa [hcl.closure_eq] at this
  have hQ_comm : ∀ X ∈ S, Commute Q_big (diagOp n X) := by
    intro X hX
    have hL_orth_inv : ∀ z ∈ L_subᗮ, diagOp n X z ∈ L_subᗮ := by
      intro z hz w hw
      have hXw : diagOp n (star X) w ∈ L_sub := hL_inv (star X) (star_mem hX) w hw
      have hadj : ContinuousLinearMap.adjoint (diagOp n X) w = diagOp n (star X) w := by
        rw [diagOp_adjoint]; rfl
      calc ⟪w, diagOp n X z⟫_ℂ = ⟪ContinuousLinearMap.adjoint (diagOp n X) w, z⟫_ℂ :=
            (adjoint_inner_left _ _ _).symm
        _ = ⟪diagOp n (star X) w, z⟫_ℂ := by rw [hadj]
        _ = 0 := hz _ hXw
    apply ContinuousLinearMap.ext
    intro w
    set p := Q_big w
    set q := w - p
    have hp : p ∈ L_sub := Submodule.starProjection_apply_mem L_sub w
    have hq : q ∈ L_subᗮ := Submodule.sub_starProjection_mem_orthogonal w
    have hw : w = p + q := (add_sub_cancel p w).symm
    have hXq0 : Q_big (diagOp n X q) = 0 :=
      L_sub.starProjection_apply_eq_zero_iff.mpr (hL_orth_inv q hq)
    have hQq0 : Q_big q = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr hq
    have hQp : Q_big p = p := Submodule.starProjection_eq_self_iff.mpr hp
    have hQXp : Q_big (diagOp n X p) = diagOp n X p :=
      Submodule.starProjection_eq_self_iff.mpr (hL_inv X hX p hp)
    change Q_big (diagOp n X w) = diagOp n X (Q_big w)
    rw [hw, map_add, map_add, map_add, hQXp, hXq0, add_zero, hQp, hQq0, add_zero]
  let incl : Fin n → (H →L[ℂ] PiLp 2 (fun _ : Fin n => H)) := fun j =>
    LinearMap.mkContinuous
      { toFun := fun x => WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)
        map_add' := fun x y => by
          ext i; simp only [PiLp.add_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
        map_smul' := fun c x => by
          ext i; simp only [PiLp.smul_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp }
      1
      (fun x => by
        rw [one_mul]
        have hsq : ‖WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hnn1 : 0 ≤ ‖WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖x‖ := norm_nonneg x
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        nlinarith)
  let proj : Fin n → (PiLp 2 (fun _ : Fin n => H) →L[ℂ] H) := fun i =>
    LinearMap.mkContinuous
      { toFun := fun w => w i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun w => by
        rw [one_mul]
        have hsq : ‖w i‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.single_le_sum (f := fun k => ‖w k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        have hnn1 : 0 ≤ ‖w i‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖w‖ := norm_nonneg w
        change ‖w i‖ ≤ ‖w‖
        nlinarith)
  let Q : Matrix (Fin n) (Fin n) (H →L[ℂ] H) := fun i j => (proj i).comp (Q_big.comp (incl j))
  refine ⟨Q_big, Q, hQ_norm, ?_, ?_, ?_⟩
  · intro i j X hX
    ext x
    have h1 : diagOp n X (incl j x) = incl j (X x) := by
      ext k; simp only [diagOp_apply, incl, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
    have h2 : proj i (diagOp n X (Q_big (incl j x))) = X (proj i (Q_big (incl j x))) := rfl
    have hcomm := congrArg (fun f : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) =>
      f (incl j x)) (hQ_comm X hX).eq
    change X (proj i (Q_big (incl j x))) = proj i (Q_big (incl j (X x)))
    rw [← h2, ← h1]
    exact congrArg (proj i) hcomm.symm
  · intro w i
    have hw_sum : w = ∑ j : Fin n, incl j (w j) := by
      ext k
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp [incl]
      · intro j _ hjk
        change (WithLp.toLp 2 (Pi.single (M := fun _ => H) j (w j))).ofLp k = 0
        simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    conv_lhs => rw [hw_sum, map_sum]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  · intro T
    have h1 : ⟪(diagOp n T * Q_big - Q_big * diagOp n T) u_vec, v_vec⟫_ℂ =
        ⟪diagOp n T u_vec, v_vec⟫_ℂ := by
      change ⟪diagOp n T (Q_big u_vec) - Q_big (diagOp n T u_vec), v_vec⟫_ℂ =
        ⟪diagOp n T u_vec, v_vec⟫_ℂ
      rw [hQu, inner_sub_left]
      have h2 : ⟪Q_big (diagOp n T u_vec), v_vec⟫_ℂ = 0 := by
        have hsa : ContinuousLinearMap.adjoint Q_big = Q_big := hQ_proj.isSelfAdjoint
        rw [← adjoint_inner_right, hsa, hQv, inner_zero_right]
      rw [h2, sub_zero]
    rw [h1, PiLp.inner_apply]
    rfl


end SecB

section SecC

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def commSeminorm (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) : ℝ :=
  sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

omit [CompleteSpace K] in
private lemma commSeminorm_nonneg (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    0 ≤ commSeminorm M T := by
  apply Real.sSup_nonneg
  rintro r ⟨_, _, _, rfl⟩
  exact norm_nonneg _

omit [CompleteSpace K] in
private lemma commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    BddAbove {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖} := by
  refine ⟨2 * ‖T‖, ?_⟩
  rintro r ⟨Y, -, hY, rfl⟩
  calc ‖T * Y - Y * T‖ ≤ ‖T * Y‖ + ‖Y * T‖ := norm_sub_le _ _
    _ ≤ ‖T‖ * ‖Y‖ + ‖Y‖ * ‖T‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖T‖ * ‖Y‖ := by ring
    _ ≤ 2 * ‖T‖ * 1 := mul_le_mul_of_nonneg_left hY (mul_nonneg (by norm_num) (norm_nonneg T))
    _ = 2 * ‖T‖ := mul_one _

private lemma norm_comm_le_commSeminorm {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T Y : K →L[ℂ] K}
    (hY : Y ∈ M) (hYn : ‖Y‖ ≤ 1) :
    ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T :=
  le_csSup (commSeminorm_bddAbove _ _) ⟨Y, hY, hYn, rfl⟩

private lemma norm_comm_le_commSeminorm_mul {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T Y : K →L[ℂ] K}
    (hY : Y ∈ M) :
    ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T * ‖Y‖ := by
  by_cases h0 : Y = 0
  · simp [h0]
  have hpos : 0 < ‖Y‖ := norm_pos_iff.mpr h0
  set Y1 : K →L[ℂ] K := ((‖Y‖⁻¹ : ℝ) : ℂ) • Y
  have hY1M : Y1 ∈ M := M.smul_mem hY _
  have hY1n : ‖Y1‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  have hb := norm_comm_le_commSeminorm (T := T) hY1M hY1n
  have hrew : T * Y1 - Y1 * T = ((‖Y‖⁻¹ : ℝ) : ℂ) • (T * Y - Y * T) := by
    simp only [Y1, mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [hrew, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hb
  rwa [inv_mul_le_iff₀ hpos, mul_comm] at hb

end SecC

section Gam

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Quadratic form of an operator matrix. -/
private def QF {ι : Type} [Fintype ι] (x : ι → ι → K →L[ℂ] K) (ξ η : ι → K) : ℂ :=
  ∑ i, ∑ j, ⟪x i j (ξ j), η i⟫_ℂ

private def Nm {ι : Type} [Fintype ι] (ξ : ι → K) : ℝ := ∑ i, ‖ξ i‖ ^ 2

private def BddM (c : ℝ) {ι : Type} [Fintype ι] (x : ι → ι → K →L[ℂ] K) : Prop :=
  ∀ ξ η : ι → K, ‖QF x ξ η‖ ≤ c * (Nm ξ + Nm η) / 2

private def Good (M : StarSubalgebra ℂ (K →L[ℂ] K)) (T : K →L[ℂ] K) (s : ℝ)
    (ι : Type) [Fintype ι] : Prop :=
  ∀ (J : Type) [Fintype J] (c : ℝ) (x : J → ι → ι → K →L[ℂ] K) (ξ η : J → ι → K) (ε : ℝ),
    0 ≤ c → 0 < ε → (∀ a i j, x a i j ∈ M) → (∀ a, BddM c (x a)) →
    ∃ S : K →L[ℂ] K, ‖S‖ ≤ ‖T‖ ∧
      (∀ U ∈ M, star U * U = 1 → U * star U = 1 → ‖star U * T * U - S‖ ≤ s) ∧
      ∀ a, ‖QF (fun i j => S * x a i j - x a i j * S) (ξ a) (η a)‖ ≤
        s * c * (Nm (ξ a) + Nm (η a)) / 2 + ε

omit [CompleteSpace K] in
private lemma op_le_of_amgm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w z : E, ‖⟪A w, z⟫_ℂ‖ ≤ c * (‖w‖ ^ 2 + ‖z‖ ^ 2) / 2) : ‖A‖ ≤ c := by
  refine A.opNorm_le_bound hc fun w => ?_
  by_cases hw : w = 0
  · simp [hw]
  by_cases hA : A w = 0
  · rw [hA, norm_zero]; positivity
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hA' : 0 < ‖A w‖ := norm_pos_iff.mpr hA
  have h1 := h w (((‖w‖ / ‖A w‖ : ℝ) : ℂ) • A w)
  have hn : ‖((‖w‖ / ‖A w‖ : ℝ) : ℂ) • A w‖ = ‖w‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  rw [hn, inner_smul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖((‖A w‖ : ℂ)) ^ 2‖ = ‖A w‖ ^ 2 := by
    rw [norm_pow, Complex.norm_real, norm_norm]
  have h3 : ‖w‖ / ‖A w‖ * ‖A w‖ ^ 2 = ‖w‖ * ‖A w‖ := by field_simp
  have h4 : ‖w‖ * ‖A w‖ ≤ ‖w‖ * (c * ‖w‖) := by
    calc ‖w‖ * ‖A w‖ = ‖w‖ / ‖A w‖ * ‖((‖A w‖ : ℂ)) ^ 2‖ := by rw [h2, h3]
      _ ≤ c * (‖w‖ ^ 2 + ‖w‖ ^ 2) / 2 := h1
      _ = ‖w‖ * (c * ‖w‖) := by ring
  exact le_of_mul_le_mul_left h4 hw'

private lemma isometry_of_star_mul {U : K →L[ℂ] K} (h : star U * U = 1) (x : K) :
    ‖U x‖ = ‖x‖ := by
  have h1 : ⟪U x, U x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.mul_apply, h, ContinuousLinearMap.one_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h1
  nlinarith [norm_nonneg (U x), norm_nonneg x, sq_nonneg (‖U x‖ - ‖x‖)]

private lemma norm_le_one_of_star_mul {U : K →L[ℂ] K} (h : star U * U = 1) : ‖U‖ ≤ 1 :=
  U.opNorm_le_bound zero_le_one fun x => by rw [isometry_of_star_mul h, one_mul]

private lemma inner_star_left (A : K →L[ℂ] K) (x y : K) : ⟪(star A) x, y⟫_ℂ = ⟪x, A y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

omit [CompleteSpace K] in
private lemma inner_self_c (x : K) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

private lemma good_base (M : StarSubalgebra ℂ (K →L[ℂ] K)) (T : K →L[ℂ] K) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ Y ∈ M, ‖T * Y - Y * T‖ ≤ s * ‖Y‖) : Good M T s (Fin 1) := by
  intro J _ c x ξ η ε hc hε hx hb
  refine ⟨T, le_rfl, ?_, ?_⟩
  · intro U hU h1 h2
    have h3 : star U * T * U - T = star U * (T * U - U * T) := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, h1, one_mul]
    have hU1 : ‖U‖ ≤ 1 := norm_le_one_of_star_mul h1
    rw [h3]
    calc _ ≤ ‖star U‖ * ‖T * U - U * T‖ := norm_mul_le _ _
      _ ≤ 1 * (s * 1) := by
          apply mul_le_mul (by rwa [norm_star]) _ (norm_nonneg _) zero_le_one
          exact (hs U hU).trans (mul_le_mul_of_nonneg_left hU1 hs0)
      _ = s := by ring
  · intro a
    have hxn : ‖x a 0 0‖ ≤ c := by
      apply op_le_of_amgm _ hc
      intro w z
      have := hb a (fun _ => w) (fun _ => z)
      simpa [QF, Nm] using this
    have h1 := (hs _ (hx a 0 0)).trans (mul_le_mul_of_nonneg_left hxn hs0)
    simp only [QF, Nm, Fin.sum_univ_one, Fin.isValue]
    have h2 : ‖⟪(T * x a 0 0 - x a 0 0 * T) (ξ a 0), η a 0⟫_ℂ‖ ≤ s * c * ‖ξ a 0‖ * ‖η a 0‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))) (norm_nonneg _))
    have h3 : 0 ≤ s * c := mul_nonneg hs0 hc
    nlinarith [mul_nonneg h3 (sq_nonneg (‖ξ a 0‖ - ‖η a 0‖))]

private lemma good_equiv {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T : K →L[ℂ] K} {s : ℝ}
    {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (h : Good M T s ι) : Good M T s κ := by
  have hN : ∀ ξ : κ → K, Nm (fun i => ξ (e i)) = Nm ξ := fun ξ =>
    Equiv.sum_comp e (fun i => ‖ξ i‖ ^ 2)
  have hQ : ∀ (x : κ → κ → K →L[ℂ] K) (ξ η : κ → K),
      QF (fun i j => x (e i) (e j)) (fun i => ξ (e i)) (fun i => η (e i)) = QF x ξ η := by
    intro x ξ η
    unfold QF
    rw [← Equiv.sum_comp e (fun i => ∑ j, ⟪x i j (ξ j), η i⟫_ℂ)]
    exact Finset.sum_congr rfl fun i _ =>
      Equiv.sum_comp e (fun j => ⟪x (e i) j (ξ j), η (e i)⟫_ℂ)
  intro J _ c x ξ η ε hc hε hx hb
  obtain ⟨S, h1, h2, h3⟩ := h J c (fun a i j => x a (e i) (e j)) (fun a i => ξ a (e i))
    (fun a i => η a (e i)) ε hc hε (fun a i j => hx a _ _) (by
      intro a ξ' η'
      have := hb a (fun i => ξ' (e.symm i)) (fun i => η' (e.symm i))
      rw [← hQ, ← hN, ← hN (fun i => η' (e.symm i))] at this
      simpa using this)
  refine ⟨S, h1, h2, fun a => ?_⟩
  have := h3 a
  rw [hN, hN] at this
  rw [← hQ]
  exact this

private lemma good_sum {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T : K →L[ℂ] K} {s : ℝ}
    {ι κ : Type} [Fintype ι] [Fintype κ] (h : Good M T s (ι ⊕ κ)) : Good M T s ι := by
  intro J _ c x ξ η ε hc hε hx hb
  obtain ⟨S, h1, h2, h3⟩ := h J c
    (fun a => Sum.elim (fun i => Sum.elim (x a i) (fun _ => 0)) (fun _ _ => 0))
    (fun a => Sum.elim (ξ a) (fun _ => 0)) (fun a => Sum.elim (η a) (fun _ => 0)) ε hc hε
    (by
      rintro a (i | i) (j | j)
      · exact hx a i j
      all_goals exact M.zero_mem)
    (by
      intro a ξ' η'
      have h4 := hb a (fun i => ξ' (Sum.inl i)) (fun i => η' (Sum.inl i))
      have h5 : ∀ ζ : ι ⊕ κ → K, Nm (fun i => ζ (Sum.inl i)) ≤ Nm ζ := by
        intro ζ
        unfold Nm
        rw [Fintype.sum_sum_type]
        have : 0 ≤ ∑ i : κ, ‖ζ (Sum.inr i)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      have h6 : QF (Sum.elim (fun i => Sum.elim (x a i) (fun _ : κ => 0)) (fun _ _ => 0)) ξ' η' =
          QF (x a) (fun i => ξ' (Sum.inl i)) (fun i => η' (Sum.inl i)) := by
        simp [QF, Fintype.sum_sum_type]
      rw [h6]
      refine h4.trans ?_
      have := mul_le_mul_of_nonneg_left (add_le_add (h5 ξ') (h5 η')) hc
      linarith)
  refine ⟨S, h1, h2, fun a => ?_⟩
  have h7 := h3 a
  simpa [QF, Nm, Fintype.sum_sum_type] using h7

/-- `2 x 2` matrix units. -/
private structure MU (e : Fin 2 → Fin 2 → K →L[ℂ] K) : Prop where
  mul_same : ∀ a b d, e a b * e b d = e a d
  mul_ne : ∀ a b c d, b ≠ c → e a b * e c d = 0
  st : ∀ a b, star (e a b) = e b a
  one : e 0 0 + e 1 1 = 1

private lemma MU.app_same {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e) (a b d : Fin 2) (z : K) :
    e a b (e b d z) = e a d z := by
  rw [← ContinuousLinearMap.mul_apply, h.mul_same]

private lemma MU.app_ne {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e) {a b c d : Fin 2} (hbc : b ≠ c)
    (z : K) : e a b (e c d z) = 0 := by
  rw [← ContinuousLinearMap.mul_apply, h.mul_ne a b c d hbc, ContinuousLinearMap.zero_apply]

private lemma MU.inner_left {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e) (a b : Fin 2) (y z : K) :
    ⟪e a b y, z⟫_ℂ = ⟪y, e b a z⟫_ℂ := by
  rw [← h.st b a, inner_star_left]

private lemma MU.apply_sum {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e)
    (A : Fin 2 → Fin 2 → K →L[ℂ] K) (k : Fin 2) (z : Fin 2 → K) :
    (∑ a, ∑ b, e a k * A a b * e k b) (∑ b, e b k (z b)) =
      ∑ a, e a k (∑ b, A a b (e k k (z b))) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [Fin.sum_univ_two, ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply,
    map_add, h.app_same, h.app_ne h01, h.app_ne h01.symm, map_zero, add_zero, zero_add]
  abel

private lemma MU.inner_sum {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e) (k : Fin 2)
    (y z : Fin 2 → K) :
    ⟪∑ a, e a k (y a), ∑ a, e a k (z a)⟫_ℂ = ∑ a, ⟪e k k (y a), z a⟫_ℂ := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [Fin.sum_univ_two, inner_add_left, inner_add_right, h.inner_left, h.app_same,
    h.app_ne h01, h.app_ne h01.symm, inner_zero_right, add_zero, zero_add]

private lemma MU.norm_sum {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e) (k : Fin 2) (z : Fin 2 → K) :
    ‖∑ a, e a k (z a)‖ ^ 2 = ∑ a, ‖e k k (z a)‖ ^ 2 := by
  have h1 := h.inner_sum k z z
  have h2 : ∀ a, ⟪e k k (z a), z a⟫_ℂ = ((‖e k k (z a)‖ ^ 2 : ℝ) : ℂ) := by
    intro a
    have : ⟪e k k (z a), e k k (z a)⟫_ℂ = ⟪e k k (z a), z a⟫_ℂ := by
      rw [← h.inner_left, h.app_same]
    rw [← this, inner_self_c]
  simp only [h2] at h1
  rw [inner_self_c, ← Complex.ofReal_sum] at h1
  exact Complex.ofReal_injective h1

private lemma MU.norm_col {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e) (k : Fin 2) (z : K) :
    ∑ b, ‖e k b z‖ ^ 2 = ‖z‖ ^ 2 := by
  have h2 : ∀ b, ((‖e k b z‖ ^ 2 : ℝ) : ℂ) = ⟪z, e b b z⟫_ℂ := by
    intro b
    have : ⟪e k b z, e k b z⟫_ℂ = ⟪z, e b b z⟫_ℂ := by rw [h.inner_left, h.app_same]
    rw [← this, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have h3 : ((∑ b, ‖e k b z‖ ^ 2 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [h2, Fin.sum_univ_two]
    rw [← inner_add_right, ← ContinuousLinearMap.add_apply, h.one, ContinuousLinearMap.one_apply,
      inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  exact_mod_cast h3

private lemma MU.norm_diag {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e) (z : K) :
    ∑ k, ‖e k k z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [← h.norm_col 0 z]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ⟪e k k z, e k k z⟫_ℂ = ⟪e 0 k z, e 0 k z⟫_ℂ := by
    rw [h.inner_left, h.inner_left, h.app_same, h.app_same]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  exact_mod_cast h1

/-- compressed matrix -/
private def cmp {ι : Type} (e : Fin 2 → Fin 2 → K →L[ℂ] K)
    (x : Fin 2 × ι → Fin 2 × ι → K →L[ℂ] K) (k : Fin 2) (i j : ι) : K →L[ℂ] K :=
  ∑ a, ∑ b, e a k * x (a, i) (b, j) * e k b

private def cv {ι : Type} (e : Fin 2 → Fin 2 → K →L[ℂ] K) (ξ : Fin 2 × ι → K) (k : Fin 2)
    (j : ι) : K := ∑ b, e b k (ξ (b, j))

private lemma sum4 {ι : Type} [Fintype ι] (f : Fin 2 → ι → Fin 2 → ι → ℂ) :
    ∑ i, ∑ j, ∑ a, ∑ b, f a i b j = ∑ p : Fin 2 × ι, ∑ q : Fin 2 × ι, f p.1 p.2 q.1 q.2 := by
  simp only [Fintype.sum_prod_type]
  calc _ = ∑ i, ∑ a, ∑ j, ∑ b, f a i b j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, f a i b j := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm

private lemma cmp_bdd {ι : Type} [Fintype ι] {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e) {c : ℝ}
    {x : Fin 2 × ι → Fin 2 × ι → K →L[ℂ] K} (hx : BddM c x) (k : Fin 2) : BddM c (cmp e x k) := by
  intro ζ θ
  have h1 : QF (cmp e x k) ζ θ = QF x (fun q => e k q.1 (ζ q.2)) (fun q => e k q.1 (θ q.2)) := by
    unfold QF cmp
    rw [← sum4 (fun a i b j => ⟪x (a, i) (b, j) (e k b (ζ j)), e k a (θ i)⟫_ℂ)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply, sum_inner,
      h.inner_left]
  have h2 : ∀ ζ : ι → K, Nm (fun q : Fin 2 × ι => e k q.1 (ζ q.2)) = Nm ζ := by
    intro ζ
    unfold Nm
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => h.norm_col k (ζ i)
  rw [h1, ← h2 ζ, ← h2 θ]
  exact hx _ _

private lemma cmp_comm {ι : Type} [Fintype ι] {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e)
    (x : Fin 2 × ι → Fin 2 × ι → K →L[ℂ] K) (k : Fin 2) (S : K →L[ℂ] K)
    (hS : ∀ a b, S * e a b = e a b * S) (ξ η : Fin 2 × ι → K) :
    QF (fun i j => S * cmp e x k i j - cmp e x k i j * S) (cv e ξ k) (cv e η k) =
      QF (fun p q => e k k * (S * x p q - x p q * S) * e k k) ξ η := by
  unfold QF
  rw [← sum4 (fun a i b j => ⟪(e k k * (S * x (a, i) (b, j) - x (a, i) (b, j) * S) * e k k)
    (ξ (b, j)), η (a, i)⟫_ℂ)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 : S * cmp e x k i j - cmp e x k i j * S =
      ∑ a, ∑ b, e a k * (S * x (a, i) (b, j) - x (a, i) (b, j) * S) * e k b := by
    unfold cmp
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_sub, sub_mul, mul_assoc (e a k * x (a, i) (b, j)), ← hS k b, ← mul_assoc S,
      ← mul_assoc S, hS a k]
    simp only [mul_assoc]
  beta_reduce
  rw [h1]
  unfold cv
  rw [h.apply_sum (fun a b => S * x (a, i) (b, j) - x (a, i) (b, j) * S) k (fun b => ξ (b, j)),
    h.inner_sum k]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, sum_inner]
  rfl

private lemma cv_norm {ι : Type} [Fintype ι] {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e)
    (ξ : Fin 2 × ι → K) : ∑ k, Nm (cv e ξ k) = Nm ξ := by
  unfold Nm cv
  simp only [h.norm_sum]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))
    (t := (Finset.univ : Finset ι))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => h.norm_diag _

/-- cross terms -/
private lemma cross_le {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e) (S x : K →L[ℂ] K)
    (hS : S * e 0 0 = e 0 0 * S) (ξ η : K) :
    ‖⟪(S * x - x * S) ξ, η⟫_ℂ - ∑ k, ⟪(e k k * (S * x - x * S) * e k k) ξ, η⟫_ℂ‖ ≤
      ‖S‖ * (‖(x * e 0 0 - e 0 0 * x) ξ‖ * ‖η‖ + ‖ξ‖ * ‖(star x * e 0 0 - e 0 0 * star x) η‖) := by
  set p := e 0 0
  have hq : e 1 1 = 1 - p := by rw [← h.one]; simp [p]
  have hpp : p * p = p := h.mul_same 0 0 0
  have hps : star p = p := h.st 0 0
  set z : K →L[ℂ] K := 1 - 2 • p
  have hzs : star z = z := by simp only [z, two_smul, star_sub, star_add, star_one, hps]
  have hzz : star z * z = 1 := by
    rw [hzs]; simp only [z, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hpp]
    abel
  have hzn : ∀ w, ‖z w‖ = ‖w‖ := isometry_of_star_mul hzz
  have hid : (S * x - x * S) - (p * (S * x - x * S) * p + (1 - p) * (S * x - x * S) * (1 - p)) =
      S * (z * (x * p - p * x)) + (x * p - p * x) * (z * S) := by
    have e1 : p * (S * x) = S * (p * x) := by rw [← mul_assoc, ← hS, mul_assoc]
    have e2 : ∀ a, p * (S * a) = S * (p * a) := fun a => by rw [← mul_assoc, ← hS, mul_assoc]
    have e3 : ∀ a, p * (p * a) = p * a := fun a => by rw [← mul_assoc, hpp]
    simp only [z, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, e2, e3, hpp, hS, two_smul,
      add_mul, mul_add]
    abel
  have hsum : ⟪(S * x - x * S) ξ, η⟫_ℂ - ∑ k, ⟪(e k k * (S * x - x * S) * e k k) ξ, η⟫_ℂ =
      ⟪(S * (z * (x * p - p * x)) + (x * p - p * x) * (z * S)) ξ, η⟫_ℂ := by
    rw [← hid, Fin.sum_univ_two, hq, ← inner_add_left, ← inner_sub_left]
    rfl
  rw [hsum, ContinuousLinearMap.add_apply, inner_add_left]
  have hst : star (x * p - p * x) = -(star x * p - p * star x) := by
    rw [star_sub, star_mul, star_mul, hps]; abel
  have hB : ⟪((x * p - p * x) * (z * S)) ξ, η⟫_ℂ =
      ⟪z (S ξ), (-(star x * p - p * star x)) η⟫_ℂ := by
    rw [← hst, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]; rfl
  have hA' : ‖⟪(S * (z * (x * p - p * x))) ξ, η⟫_ℂ‖ ≤ ‖S‖ * ‖(x * p - p * x) ξ‖ * ‖η‖ := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (S.le_opNorm _).trans (le_of_eq ?_)
    change ‖S‖ * ‖z ((x * p - p * x) ξ)‖ = _
    rw [hzn]
  have hB' : ‖⟪((x * p - p * x) * (z * S)) ξ, η⟫_ℂ‖ ≤
      ‖S‖ * ‖ξ‖ * ‖(star x * p - p * star x) η‖ := by
    rw [hB]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hzn, ContinuousLinearMap.neg_apply, norm_neg]
    exact mul_le_mul_of_nonneg_right (S.le_opNorm _) (norm_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add hA' hB').trans (le_of_eq (by ring)))

private lemma avg_comm {R : Type*} [Ring R] (S z f : R) (hz : z * z = 1) (hf : f * f = 1)
    (hfz : f * z = -(z * f)) :
    z * (S + z * S * z + f * S * f + f * z * S * (z * f)) =
      (S + z * S * z + f * S * f + f * z * S * (z * f)) * z ∧
    f * (S + z * S * z + f * S * f + f * z * S * (z * f)) =
      (S + z * S * z + f * S * f + f * z * S * (z * f)) * f := by
  have hz' : ∀ a, z * (z * a) = a := fun a => by rw [← mul_assoc, hz, one_mul]
  have hf' : ∀ a, f * (f * a) = a := fun a => by rw [← mul_assoc, hf, one_mul]
  have hfz' : ∀ a, f * (z * a) = -(z * (f * a)) := fun a => by
    rw [← mul_assoc, hfz, neg_mul, mul_assoc]
  constructor <;>
  · simp only [mul_add, add_mul, mul_assoc, hz, hz', hf, hf', hfz, hfz', mul_neg, neg_mul, neg_neg,
      mul_one]
    abel

/-- matrix units and the four averaging unitaries from a halving projection -/
private lemma exists_mu (M : StarSubalgebra ℂ (K →L[ℂ] K)) {p v : K →L[ℂ] K} (hp : p ∈ M)
    (hv : v ∈ M) (hP : IsStarProjection p) (h1 : star v * v = p) (h2 : v * star v = 1 - p) :
    ∃ (e : Fin 2 → Fin 2 → K →L[ℂ] K) (U : Fin 4 → K →L[ℂ] K), MU e ∧ e 0 0 = p ∧
      (∀ a b, e a b ∈ M) ∧ (∀ g, U g ∈ M) ∧ (∀ g, star (U g) * U g = 1) ∧
      (∀ g, U g * star (U g) = 1) ∧
      ∀ S a b, (∑ g, star (U g) * S * U g) * e a b = e a b * ∑ g, star (U g) * S * U g := by
  have hpp : p * p = p := hP.isIdempotentElem
  have hps : star p = p := hP.isSelfAdjoint
  have hvp : v * p = v := by
    have : star (v - v * p) * (v - v * p) = 0 := by
      have e1 : star v * (v * p) = p := by rw [← mul_assoc, h1, hpp]
      rw [star_sub, star_mul, hps, sub_mul, mul_sub, mul_sub, mul_assoc, mul_assoc, e1, h1, hpp]
      simp
    have := (CStarRing.star_mul_self_eq_zero_iff _).mp this
    exact (sub_eq_zero.mp this).symm
  have hpv : p * v = 0 := by
    have : star (star v * p) * (star v * p) = 0 := by
      rw [star_mul, star_star, hps, mul_assoc, ← mul_assoc v, h2, sub_mul, hpp, one_mul, sub_self,
        mul_zero]
    have h3 := (CStarRing.star_mul_self_eq_zero_iff _).mp this
    have h4 := congrArg star h3
    simpa [star_mul, hps] using h4
  have hpw : p * star v = star v := by
    have := congrArg star hvp; simpa [star_mul, hps] using this
  have hwp : star v * p = 0 := by
    have := congrArg star hpv; simpa [star_mul, hps] using this
  have hvv : v * v = 0 := by
    calc v * v = v * p * v := by rw [hvp]
      _ = 0 := by rw [mul_assoc, hpv, mul_zero]
  have hww : star v * star v = 0 := by
    have := congrArg star hvv; simpa [star_mul] using this
  set e : Fin 2 → Fin 2 → K →L[ℂ] K := ![![p, star v], ![v, 1 - p]] with he
  set z : K →L[ℂ] K := p - (1 - p) with hzdef
  set f : K →L[ℂ] K := v + star v with hfdef
  have hzs : star z = z := by simp [z, hps]
  have hfs : star f = f := by simp [f, add_comm]
  have hz : z * z = 1 := by
    simp only [z, sub_mul, mul_sub, one_mul, mul_one, hpp]; abel
  have hf : f * f = 1 := by
    simp only [f, add_mul, mul_add, hvv, hww, h1, h2]; abel
  have hfz : f * z = -(z * f) := by
    simp only [f, z, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, hvp, hpv, hpw, hwp]
    abel
  have hzf : (f * z) * (z * f) = 1 := by
    rw [mul_assoc, ← mul_assoc z, hz, one_mul, hf]
  have hzf' : (z * f) * (f * z) = 1 := by
    rw [mul_assoc, ← mul_assoc f, hf, one_mul, hz]
  have hszf : star (z * f) = f * z := by rw [star_mul, hzs, hfs]
  have hzM : z ∈ M := sub_mem hp (sub_mem (one_mem M) hp)
  have hfM : f ∈ M := add_mem hv (star_mem hv)
  refine ⟨e, ![1, z, f, z * f], ⟨?_, ?_, ?_, ?_⟩, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b d
    fin_cases a <;> fin_cases b <;> fin_cases d <;>
      simp [e, hpp, hvp, hpv, hpw, hwp, h1, h2, sub_mul, mul_sub]
  · intro a b c d hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first
        | exact absurd rfl hbc
        | simp [e, hpp, hvp, hpv, hpw, hwp, hvv, hww, sub_mul, mul_sub]
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [e, hps]
  · simp [e]
  · intro a b
    fin_cases a <;> fin_cases b
    · exact hp
    · exact star_mem hv
    · exact hv
    · exact sub_mem (one_mem M) hp
  · intro g
    fin_cases g
    · exact (one_mem M)
    · exact hzM
    · exact hfM
    · exact mul_mem hzM hfM
  · intro g
    fin_cases g
    · simp
    · change star z * z = 1; rw [hzs, hz]
    · change star f * f = 1; rw [hfs, hf]
    · change star (z * f) * (z * f) = 1; rw [hszf, hzf]
  · intro g
    fin_cases g
    · simp
    · change z * star z = 1; rw [hzs, hz]
    · change f * star f = 1; rw [hfs, hf]
    · change (z * f) * star (z * f) = 1; rw [hszf, hzf']
  · intro S a b
    have hsum : (∑ g, star ((![1, z, f, z * f] : Fin 4 → K →L[ℂ] K) g) * S *
        (![1, z, f, z * f] : Fin 4 → K →L[ℂ] K) g) =
        S + z * S * z + f * S * f + f * z * S * (z * f) := by
      rw [Fin.sum_univ_four]
      change star 1 * S * 1 + star z * S * z + star f * S * f + star (z * f) * S * (z * f) = _
      rw [hszf, hzs, hfs, star_one, one_mul, mul_one]
    rw [hsum]
    obtain ⟨c1, c2⟩ := avg_comm S z f hz hf hfz
    set A := S + z * S * z + f * S * f + f * z * S * (z * f)
    clear_value A
    have hpA : p * A = A * p := by
      have hzp : p = (2 : ℂ)⁻¹ • (1 + z) := by
        rw [eq_inv_smul_iff₀ two_ne_zero, two_smul]; simp only [z]; abel
      rw [hzp, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, c1, one_mul,
        mul_one]
    have hvf : v = f * p := by simp only [f, add_mul, hvp, hwp, add_zero]
    have hwf : star v = p * f := by simp only [f, mul_add, hpv, hpw, zero_add]
    have hvA : v * A = A * v := by
      rw [hvf, mul_assoc, hpA, ← mul_assoc, c2, mul_assoc]
    have hwA : star v * A = A * star v := by
      rw [hwf, mul_assoc, c2, ← mul_assoc, hpA, mul_assoc]
    fin_cases a <;> fin_cases b
    · exact hpA.symm
    · exact hwA.symm
    · exact hvA.symm
    · change A * (1 - p) = (1 - p) * A
      rw [mul_sub, sub_mul, hpA, one_mul, mul_one]

private lemma good_double {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T : K →L[ℂ] K} {s : ℝ}
    (hG : ∀ (F : Finset (K →L[ℂ] K)), (∀ x ∈ F, x ∈ M) → ∀ (V : Finset K) (ε : ℝ), 0 < ε →
        ∃ p v : K →L[ℂ] K, p ∈ M ∧ v ∈ M ∧ IsStarProjection p ∧
          star v * v = p ∧ v * star v = 1 - p ∧
          ∀ x ∈ F, ∀ ξ ∈ V, ‖(x * p - p * x) ξ‖ < ε)
    {ι : Type} [Fintype ι] (h : Good M T s ι) : Good M T s (Fin 2 × ι) := by
  classical
  intro J _ c x ξ η ε hc hε hx hb
  set W : ℝ := ∑ a, ∑ i, ∑ j, ‖T‖ * (‖η a i‖ + ‖ξ a j‖) with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by positivity
  set ε1 : ℝ := ε / (2 * (W + 1)) with hε1
  have hε1pos : 0 < ε1 := by positivity
  have hWε : W * ε1 ≤ ε / 2 := by
    have : W * ε1 = (ε / 2) * (W / (W + 1)) := by rw [hε1]; field_simp
    rw [this]
    have h2 : W / (W + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  let F : Finset (K →L[ℂ] K) :=
    (Finset.univ.image fun q : J × (Fin 2 × ι) × (Fin 2 × ι) => x q.1 q.2.1 q.2.2) ∪
    (Finset.univ.image fun q : J × (Fin 2 × ι) × (Fin 2 × ι) => star (x q.1 q.2.1 q.2.2))
  let V : Finset K := (Finset.univ.image fun q : J × (Fin 2 × ι) => ξ q.1 q.2) ∪
    (Finset.univ.image fun q : J × (Fin 2 × ι) => η q.1 q.2)
  obtain ⟨p, v, hp, hv, hP, h1, h2, h3⟩ := hG F (by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hy
      exact hx _ _ _
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hy
      exact star_mem (hx _ _ _)) V ε1 hε1pos
  obtain ⟨e, U, he, he0, heM, hUM, hU1, hU2, hUc⟩ := exists_mu M hp hv hP h1 h2
  obtain ⟨S, hS1, hS2, hS3⟩ := h (J × Fin 2 × Fin 4) c
    (fun q i j => U q.2.2 * cmp e (x q.1) q.2.1 i j * star (U q.2.2))
    (fun q j => U q.2.2 (cv e (ξ q.1) q.2.1 j)) (fun q j => U q.2.2 (cv e (η q.1) q.2.1 j))
    (ε / 4) hc (by positivity)
    (by
      intro q i j
      refine mul_mem (mul_mem (hUM _) ?_) (star_mem (hUM _))
      exact sum_mem fun a _ => sum_mem fun b _ =>
        mul_mem (mul_mem (heM _ _) (hx _ _ _)) (heM _ _))
    (by
      intro q ζ θ
      have h4 := cmp_bdd he (hb q.1) q.2.1 (fun i => star (U q.2.2) (ζ i))
        (fun i => star (U q.2.2) (θ i))
      have h5 : ∀ w, ‖star (U q.2.2) w‖ = ‖w‖ :=
        isometry_of_star_mul (by rw [star_star]; exact hU2 _)
      have h6 : ∀ ζ : ι → K, Nm (fun i => star (U q.2.2) (ζ i)) = Nm ζ := by
        intro ζ; unfold Nm; simp only [h5]
      rw [h6, h6] at h4
      refine le_trans (le_of_eq ?_) h4
      congr 1
      unfold QF
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      rfl)
  set S' : K →L[ℂ] K := (4 : ℂ)⁻¹ • ∑ g, star (U g) * S * U g with hS'
  have hn4 : ‖(4 : ℂ)⁻¹‖ = (4 : ℝ)⁻¹ := by norm_num
  have hUn : ∀ g, ‖U g‖ ≤ 1 := fun g => norm_le_one_of_star_mul (hU1 g)
  have hUn' : ∀ g, ‖star (U g)‖ ≤ 1 := fun g => by rw [norm_star]; exact hUn g
  have hconj : ∀ (A : K →L[ℂ] K) g, ‖star (U g) * A * U g‖ ≤ ‖A‖ := by
    intro A g
    calc _ ≤ ‖star (U g)‖ * ‖A‖ * ‖U g‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖A‖ * 1 := by
          apply mul_le_mul _ (hUn g) (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (hUn' g) (norm_nonneg _)
      _ = ‖A‖ := by ring
  have hS'n : ‖S'‖ ≤ ‖T‖ := by
    rw [hS', norm_smul, hn4]
    have : ‖∑ g, star (U g) * S * U g‖ ≤ ∑ _g : Fin 4, ‖T‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => (hconj S g).trans hS1)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    linarith
  have hS'c : ∀ a b, S' * e a b = e a b * S' := by
    intro a b
    rw [hS', smul_mul_assoc, mul_smul_comm, hUc]
  refine ⟨S', hS'n, ?_, ?_⟩
  · intro R hR hR1 hR2
    have h4 : star R * T * R - S' = (4 : ℂ)⁻¹ • ∑ g, star (U g) *
        (star (R * star (U g)) * T * (R * star (U g)) - S) * U g := by
      have h5 : ∀ g, star (U g) * (star (R * star (U g)) * T * (R * star (U g)) - S) * U g =
          star R * T * R - star (U g) * S * U g := by
        intro g
        rw [star_mul, star_star, mul_sub, sub_mul]
        congr 1
        have : star (U g) * (U g * star R * T * (R * star (U g))) * U g =
            (star (U g) * U g) * (star R * T * R) * (star (U g) * U g) := by
          simp only [mul_assoc]
        rw [this, hU1, one_mul, mul_one]
      simp only [h5, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      rw [smul_sub, hS', ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      norm_num
    rw [h4, norm_smul, hn4]
    have h6 : ‖∑ g, star (U g) * (star (R * star (U g)) * T * (R * star (U g)) - S) * U g‖ ≤
        ∑ _g : Fin 4, s := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => (hconj _ g).trans ?_)
      apply hS2 _ (mul_mem hR (star_mem (hUM g)))
      · rw [star_mul, star_star, mul_assoc, ← mul_assoc (star R), hR1, one_mul, hU2]
      · rw [star_mul, star_star, mul_assoc, ← mul_assoc (star (U g)), hU1, one_mul, hR2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
    push_cast at h6
    linarith
  · intro a
    -- estimate for each corner
    have hk : ∀ k, ‖QF (fun q r => e k k * (S' * x a q r - x a q r * S') * e k k) (ξ a) (η a)‖ ≤
        s * c * (Nm (cv e (ξ a) k) + Nm (cv e (η a) k)) / 2 + ε / 4 := by
      intro k
      rw [← cmp_comm he (x a) k S' hS'c]
      have h4 : QF (fun i j => S' * cmp e (x a) k i j - cmp e (x a) k i j * S')
          (cv e (ξ a) k) (cv e (η a) k) = (4 : ℂ)⁻¹ * ∑ g,
          QF (fun i j => S * (U g * cmp e (x a) k i j * star (U g)) -
            (U g * cmp e (x a) k i j * star (U g)) * S)
            (fun j => U g (cv e (ξ a) k j)) (fun j => U g (cv e (η a) k j)) := by
        have h44 : (starRingEnd ℂ) (4 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by rw [map_inv₀, map_ofNat]
        unfold QF
        rw [Finset.mul_sum]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4)))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4)))]
        refine Finset.sum_congr rfl fun j _ => ?_
        generalize cmp e (x a) k i j = X
        have h5 : ∀ g, ⟪(S * (U g * X * star (U g)) - U g * X * star (U g) * S)
            (U g (cv e (ξ a) k j)), U g (cv e (η a) k i)⟫_ℂ =
            ⟪(star (U g) * S * U g * X - X * (star (U g) * S * U g)) (cv e (ξ a) k j),
              cv e (η a) k i⟫_ℂ := by
          intro g
          rw [← inner_star_left, ← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply]
          congr 2
          have e1 : star (U g) * (S * (U g * X * star (U g)) - U g * X * star (U g) * S) * U g =
              star (U g) * S * U g * X * (star (U g) * U g) -
                (star (U g) * U g) * X * (star (U g) * S * U g) := by
            simp only [sub_mul, mul_sub, mul_assoc]
          rw [e1, hU1, mul_one, one_mul]
        simp only [h5]
        rw [← Finset.mul_sum, ← sum_inner, ← ContinuousLinearMap.sum_apply,
          Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hS', smul_mul_assoc,
          mul_smul_comm, ← smul_sub, ContinuousLinearMap.smul_apply, inner_smul_left, h44]
      rw [h4, norm_mul, hn4]
      have hnU : ∀ g (ζ : ι → K), Nm (fun j => U g (ζ j)) = Nm ζ := by
        intro g ζ; unfold Nm; simp only [isometry_of_star_mul (hU1 g)]
      have h6 : ∀ g, ‖QF (fun i j => S * (U g * cmp e (x a) k i j * star (U g)) -
            (U g * cmp e (x a) k i j * star (U g)) * S)
            (fun j => U g (cv e (ξ a) k j)) (fun j => U g (cv e (η a) k j))‖ ≤
          s * c * (Nm (cv e (ξ a) k) + Nm (cv e (η a) k)) / 2 + ε / 4 := by
        intro g
        have := hS3 (a, k, g)
        simp only [] at this
        rw [hnU g, hnU g] at this
        exact this
      have h7 := (norm_sum_le Finset.univ (fun g => QF (fun i j =>
            S * (U g * cmp e (x a) k i j * star (U g)) -
            (U g * cmp e (x a) k i j * star (U g)) * S)
            (fun j => U g (cv e (ξ a) k j)) (fun j => U g (cv e (η a) k j)))).trans
              (Finset.sum_le_sum fun g _ => h6 g)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
      push_cast at h7
      linarith
    -- cross terms
    have hcross : ‖QF (fun q r => S' * x a q r - x a q r * S') (ξ a) (η a) -
        ∑ k, QF (fun q r => e k k * (S' * x a q r - x a q r * S') * e k k) (ξ a) (η a)‖ ≤
        ε / 2 := by
      have h4 : QF (fun q r => S' * x a q r - x a q r * S') (ξ a) (η a) -
          ∑ k, QF (fun q r => e k k * (S' * x a q r - x a q r * S') * e k k) (ξ a) (η a) =
          ∑ q, ∑ r, (⟪(S' * x a q r - x a q r * S') (ξ a r), η a q⟫_ℂ -
            ∑ k, ⟪(e k k * (S' * x a q r - x a q r * S') * e k k) (ξ a r), η a q⟫_ℂ) := by
        unfold QF
        simp only [Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
      rw [h4]
      have h5 : ∀ q r, ‖⟪(S' * x a q r - x a q r * S') (ξ a r), η a q⟫_ℂ -
            ∑ k, ⟪(e k k * (S' * x a q r - x a q r * S') * e k k) (ξ a r), η a q⟫_ℂ‖ ≤
          ‖T‖ * (‖η a q‖ + ‖ξ a r‖) * ε1 := by
        intro q r
        refine (cross_le he S' (x a q r) (hS'c 0 0) (ξ a r) (η a q)).trans ?_
        rw [he0]
        have h6 := (h3 (x a q r) (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(a, q, r), Finset.mem_univ _, rfl⟩)) (ξ a r)
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a, r), Finset.mem_univ _, rfl⟩))).le
        have h7 := (h3 (star (x a q r)) (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(a, q, r), Finset.mem_univ _, rfl⟩)) (η a q)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, q), Finset.mem_univ _, rfl⟩))).le
        calc _ ≤ ‖T‖ * (ε1 * ‖η a q‖ + ‖ξ a r‖ * ε1) := by
              apply mul_le_mul hS'n _ (by positivity) (norm_nonneg _)
              exact add_le_add (mul_le_mul_of_nonneg_right h6 (norm_nonneg _))
                (mul_le_mul_of_nonneg_left h7 (norm_nonneg _))
          _ = _ := by ring
      calc _ ≤ ∑ q, ∑ r, ‖T‖ * (‖η a q‖ + ‖ξ a r‖) * ε1 :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => h5 q r))
        _ = (∑ q, ∑ r, ‖T‖ * (‖η a q‖ + ‖ξ a r‖)) * ε1 := by simp only [Finset.sum_mul]
        _ ≤ W * ε1 := by
            apply mul_le_mul_of_nonneg_right _ hε1pos.le
            exact Finset.single_le_sum (f := fun a => ∑ q, ∑ r, ‖T‖ * (‖η a q‖ + ‖ξ a r‖))
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
              (Finset.mem_univ a)
        _ ≤ ε / 2 := hWε
    have h8 := norm_add_le (QF (fun q r => S' * x a q r - x a q r * S') (ξ a) (η a) -
        ∑ k, QF (fun q r => e k k * (S' * x a q r - x a q r * S') * e k k) (ξ a) (η a))
        (∑ k, QF (fun q r => e k k * (S' * x a q r - x a q r * S') * e k k) (ξ a) (η a))
    rw [sub_add_cancel] at h8
    have h9 := (norm_sum_le Finset.univ (fun k =>
      QF (fun q r => e k k * (S' * x a q r - x a q r * S') * e k k) (ξ a) (η a))).trans
        ((Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq (Fin.sum_univ_two _)))
    have hNξ := cv_norm he (ξ a)
    have hNη := cv_norm he (η a)
    rw [Fin.sum_univ_two] at hNξ hNη
    rw [← hNξ, ← hNη]
    refine h8.trans ((add_le_add hcross h9).trans (le_of_eq (by ring)))

private lemma good_fin {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T : K →L[ℂ] K} {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ Y ∈ M, ‖T * Y - Y * T‖ ≤ s * ‖Y‖)
    (hG : ∀ (F : Finset (K →L[ℂ] K)), (∀ x ∈ F, x ∈ M) → ∀ (V : Finset K) (ε : ℝ), 0 < ε →
        ∃ p v : K →L[ℂ] K, p ∈ M ∧ v ∈ M ∧ IsStarProjection p ∧
          star v * v = p ∧ v * star v = 1 - p ∧
          ∀ x ∈ F, ∀ ξ ∈ V, ‖(x * p - p * x) ξ‖ < ε) (n : ℕ) : Good M T s (Fin n) := by
  have key : ∀ n : ℕ, Good M T s (Fin (n + 1)) := by
    intro n
    induction n with
    | zero => exact good_base M T hs0 hs
    | succ n ih =>
      have h1 := good_double hG ih
      have e : Fin 2 × Fin (n + 1) ≃ Fin (n + 1 + 1) ⊕ Fin n :=
        Fintype.equivOfCardEq (by simp; ring)
      exact good_sum (good_equiv e h1)
  have e : Fin (n + 1) ≃ Fin n ⊕ Fin 1 := finSumFinEquiv.symm
  exact good_sum (good_equiv e (key n))

omit [CompleteSpace K] in
private lemma QF_scale {ι : Type} [Fintype ι] {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    {x : ι → ι → K →L[ℂ] K} (hx : BddM c x) (ξ ξ' η : ι → K) (h : ∀ i, ‖ξ' i‖ ≤ s * ‖ξ i‖) :
    ‖QF x ξ' η‖ ≤ s * c * (Nm ξ + Nm η) / 2 := by
  rcases hs.eq_or_lt with h0 | hpos
  · subst h0
    have : ∀ i, ξ' i = 0 := fun i => norm_le_zero_iff.mp (by simpa using h i)
    simp [QF, this]
  · have h1 := hx (fun i => ((s⁻¹ : ℝ) : ℂ) • ξ' i) η
    have h2 : QF x (fun i => ((s⁻¹ : ℝ) : ℂ) • ξ' i) η = ((s⁻¹ : ℝ) : ℂ) * QF x ξ' η := by
      simp only [QF, map_smul, inner_smul_left, Complex.conj_ofReal, Finset.mul_sum]
    have h3 : Nm (fun i => ((s⁻¹ : ℝ) : ℂ) • ξ' i) ≤ Nm ξ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have : s⁻¹ * ‖ξ' i‖ ≤ ‖ξ i‖ := by rw [inv_mul_le_iff₀ hpos]; exact h i
      exact pow_le_pow_left₀ (by positivity) this 2
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hpos] at h1
    refine h1.trans ?_
    have h4 := mul_le_mul_of_nonneg_left (add_le_add_left h3 (Nm η)) (mul_nonneg hs hc)
    linarith

omit [CompleteSpace K] in
private lemma QF_scale' {ι : Type} [Fintype ι] {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    {x : ι → ι → K →L[ℂ] K} (hx : BddM c x) (ξ η η' : ι → K) (h : ∀ i, ‖η' i‖ ≤ s * ‖η i‖) :
    ‖QF x ξ η'‖ ≤ s * c * (Nm ξ + Nm η) / 2 := by
  rcases hs.eq_or_lt with h0 | hpos
  · subst h0
    have : ∀ i, η' i = 0 := fun i => norm_le_zero_iff.mp (by simpa using h i)
    simp [QF, this]
  · have h1 := hx ξ (fun i => ((s⁻¹ : ℝ) : ℂ) • η' i)
    have h2 : QF x ξ (fun i => ((s⁻¹ : ℝ) : ℂ) • η' i) = ((s⁻¹ : ℝ) : ℂ) * QF x ξ η' := by
      simp only [QF, inner_smul_right, Finset.mul_sum]
    have h3 : Nm (fun i => ((s⁻¹ : ℝ) : ℂ) • η' i) ≤ Nm η := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have : s⁻¹ * ‖η' i‖ ≤ ‖η i‖ := by rw [inv_mul_le_iff₀ hpos]; exact h i
      exact pow_le_pow_left₀ (by positivity) this 2
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hpos] at h1
    refine h1.trans ?_
    have h4 := mul_le_mul_of_nonneg_left (add_le_add_right h3 (Nm ξ)) (mul_nonneg hs hc)
    linarith

private lemma amp_of_gamma {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T : K →L[ℂ] K} {s : ℝ}
    (hs0 : 0 ≤ s) (hs : ∀ Y ∈ M, ‖T * Y - Y * T‖ ≤ s * ‖Y‖)
    (hG : ∀ (F : Finset (K →L[ℂ] K)), (∀ x ∈ F, x ∈ M) → ∀ (V : Finset K) (ε : ℝ), 0 < ε →
        ∃ p v : K →L[ℂ] K, p ∈ M ∧ v ∈ M ∧ IsStarProjection p ∧
          star v * v = p ∧ v * star v = 1 - p ∧
          ∀ x ∈ F, ∀ ξ ∈ V, ‖(x * p - p * x) ξ‖ < ε)
    (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
    (D Q : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K))
    (hX : ∀ i j, X i j ∈ M) (hD : ∀ w i, D w i = T (w i))
    (hQ : ∀ w i, Q w i = ∑ j, X i j (w j)) :
    ‖D * Q - Q * D‖ ≤ 3 * s * ‖Q‖ := by
  have hNw : ∀ w : PiLp 2 (fun _ : Fin n => K), Nm (fun i => w i) = ‖w‖ ^ 2 := fun w =>
    (PiLp.norm_sq_eq_of_L2 _ w).symm
  have hQQ : ∀ w z : PiLp 2 (fun _ : Fin n => K),
      QF (fun i j => X i j) (fun i => w i) (fun i => z i) = ⟪Q w, z⟫_ℂ := by
    intro w z
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hQ, sum_inner]
  have hb : BddM ‖Q‖ (fun i j => X i j) := by
    intro ξ η
    have h1 := hQQ (WithLp.toLp 2 ξ) (WithLp.toLp 2 η)
    have h2 := hNw (WithLp.toLp 2 ξ)
    have h3 := hNw (WithLp.toLp 2 η)
    change QF (fun i j => X i j) ξ η = _ at h1
    change Nm ξ = _ at h2
    change Nm η = _ at h3
    rw [h1, h2, h3]
    have h4 : ‖⟪Q (WithLp.toLp 2 ξ), WithLp.toLp 2 η⟫_ℂ‖ ≤
        ‖Q‖ * ‖WithLp.toLp 2 ξ‖ * ‖WithLp.toLp 2 η‖ :=
      (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (Q.le_opNorm _) (norm_nonneg _))
    nlinarith [mul_nonneg (norm_nonneg Q)
      (sq_nonneg (‖WithLp.toLp 2 ξ‖ - ‖WithLp.toLp 2 η‖))]
  apply op_le_of_amgm _ (by positivity)
  intro w z
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨S, -, hS2, hS3⟩ := good_fin hs0 hs hG n Unit ‖Q‖ (fun _ i j => X i j)
    (fun _ i => w i) (fun _ i => z i) ε (norm_nonneg _) hε (fun _ i j => hX i j) (fun _ => hb)
  have hR : ‖T - S‖ ≤ s := by
    have := hS2 1 (one_mem M) (by simp) (by simp)
    simpa using this
  have h1 := hS3 ()
  have h2 := QF_scale' (norm_nonneg _) hs0 hb (fun i => w i) (fun i => z i)
    (fun i => star (T - S) (z i)) (fun i => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (by rwa [norm_star]) (norm_nonneg _)))
  have h3 := QF_scale (norm_nonneg _) hs0 hb (fun i => w i) (fun i => (T - S) (w i))
    (fun i => z i) (fun i => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hR (norm_nonneg _)))
  have h4 : ⟪(D * Q - Q * D) w, z⟫_ℂ =
      QF (fun i j => S * X i j - X i j * S) (fun i => w i) (fun i => z i) +
      (QF (fun i j => X i j) (fun i => w i) (fun i => star (T - S) (z i)) -
       QF (fun i j => X i j) (fun i => (T - S) (w i)) (fun i => z i)) := by
    rw [PiLp.inner_apply]
    unfold QF
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h5 : (D * Q - Q * D) w i = ∑ j, (T * X i j - X i j * T) (w j) := by
      change D (Q w) i - Q (D w) i = _
      rw [hD, hQ, hQ, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hD]; rfl
    rw [h5, sum_inner, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← inner_sub_left, ← inner_add_left]
    congr 1
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, map_sub]
    abel
  rw [h4]
  rw [hNw, hNw] at h1 h2 h3
  refine (norm_add_le _ _).trans ((add_le_add h1 ((norm_sub_le _ _).trans
    (add_le_add h2 h3))).trans (le_of_eq (by ring)))

end Gam

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H3

open scoped InnerProductSpace in
private theorem OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.dist_of_amp (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (M : StarSubalgebra ℂ (K →L[ℂ] K))
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    (T : K →L[ℂ] K) (B : ℝ) (hB : 0 ≤ B)
    (hamp : ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
        (D Q : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K)),
        (∀ i j, X i j ∈ M) → (∀ w i, D w i = T (w i)) →
        (∀ w i, Q w i = ∑ j, X i j (w j)) →
        ‖D * Q - Q * D‖ ≤ B * ‖Q‖) :
    sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K))) ≤ B := by
  by_contra hlt
  push Not at hlt
  set d := sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K)))
  set r' := (B + d) / 2
  have hr'_pos : 0 < r' := by dsimp only [r']; linarith
  have hr'_gt : B < r' := by dsimp only [r']; linarith
  have hr'_lt : r' < d := by dsimp only [r']; linarith
  obtain ⟨n, u, v, hu, hv, hann, hT_gt⟩ :=
    OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.exists_finite_rank_annihilator M T hr'_pos hr'_lt
  let S : StarSubalgebra ℂ (K →L[ℂ] K) :=
    OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.centralizerStarSubalgebra M
  obtain ⟨Q_big, Q, hQ_norm, hQ_cent, hQ_entry, hT_comm⟩ :=
    OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.exists_block_commutant_proj S n u v hann
  have hQ_M : ∀ i j, Q i j ∈ M := by
    intro i j
    change Q i j ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    exact hQ_cent i j
  have hcomm_le :
      ‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T * Q_big -
        Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T‖ ≤ B := by
    calc ‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T * Q_big -
            Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T‖
        ≤ B * ‖Q_big‖ :=
          hamp n Q (OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T) Q_big hQ_M
            (OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp_apply n T) hQ_entry
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hQ_norm hB
      _ = B := mul_one B
  have hu_norm : ‖WithLp.toLp 2 u‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ 1 := by rw [PiLp.norm_sq_eq_of_L2]; exact hu
    nlinarith [norm_nonneg (WithLp.toLp 2 u)]
  have hv_norm : ‖WithLp.toLp 2 v‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ 1 := by rw [PiLp.norm_sq_eq_of_L2]; exact hv
    nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  have hval_le : ‖∑ i, ⟪T (u i), v i⟫_ℂ‖ ≤
      ‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T * Q_big -
        Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T‖ := by
    rw [hT_comm T]
    calc ‖⟪(OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T * Q_big -
              Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T)
            (WithLp.toLp 2 u), WithLp.toLp 2 v⟫_ℂ‖
        ≤ ‖(OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T * Q_big -
              Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T)
            (WithLp.toLp 2 u)‖ * ‖WithLp.toLp 2 v‖ := norm_inner_le_norm _ _
      _ ≤ (‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T * Q_big -
              Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T‖ *
            ‖WithLp.toLp 2 u‖) * ‖WithLp.toLp 2 v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T * Q_big -
              Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T‖ * 1) * 1 := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
          · exact hv_norm
          · exact norm_nonneg _
          · exact mul_nonneg (norm_nonneg _) zero_le_one
      _ = ‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T * Q_big -
            Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T‖ := by ring
  linarith

theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1.H3 := by
  refine ⟨3, by norm_num, ?_⟩
  intro K _ _ _ _ M hVNA _hFac _hDiffuse _hFin hGamma T _hT_sa
  have h0 := OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.commSeminorm_nonneg (M : Set (K →L[ℂ] K)) T
  apply OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.dist_of_amp K M hVNA T (3 * OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.commSeminorm (M : Set (K →L[ℂ] K)) T)
    (mul_nonneg (by norm_num) h0)
  intro n X D Q hX hD hQ
  exact OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.amp_of_gamma h0 (fun Y hY => OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.norm_comm_le_commSeminorm_mul hY) hGamma n X D Q hX hD hQ
