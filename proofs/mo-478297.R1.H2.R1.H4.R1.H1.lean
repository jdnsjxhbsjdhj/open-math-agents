import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H1

open OMA.R_mo_478297_R1_H2_R1_H4_R1
open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap MeasureTheory

noncomputable section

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
  rintro r ⟨Y, _, hYn, rfl⟩
  have h1 : ‖T * Y‖ ≤ ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le T Y).trans (by nlinarith [norm_nonneg T])
  have h2 : ‖Y * T‖ ≤ ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le Y T).trans (by nlinarith [norm_nonneg T])
  calc ‖T * Y - Y * T‖ ≤ ‖T * Y‖ + ‖Y * T‖ := norm_sub_le _ _
    _ ≤ ‖T‖ + ‖T‖ := add_le_add h1 h2
    _ = 2 * ‖T‖ := by ring

omit [CompleteSpace K] in
private lemma norm_one_le_one : ‖(1 : K →L[ℂ] K)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)

private lemma norm_le_one_of_star_mul_eq_one {u : K →L[ℂ] K} (hu : star u * u = 1) :
    ‖u‖ ≤ 1 := by
  have hsq : ‖u‖ * ‖u‖ ≤ 1 := by
    calc ‖u‖ * ‖u‖ = ‖star u * u‖ := (CStarRing.norm_star_mul_self (x := u)).symm
      _ = ‖(1 : K →L[ℂ] K)‖ := by rw [hu]
      _ ≤ 1 := norm_one_le_one
  nlinarith [norm_nonneg u]

private lemma isClosed_centralizer_wot (S : Set (K →L[ℂ] K)) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' Set.centralizer S : Set (K →WOT[ℂ] K)) := by
  have heq : (ContinuousLinearMapWOT.ofCLM '' Set.centralizer S : Set (K →WOT[ℂ] K)) =
      ⋂ Y ∈ S, ⋂ a : K, ⋂ b : K,
        {A : K →WOT[ℂ] K |
          (innerSL ℂ b) (A (Y a)) = (innerSL ℂ (ContinuousLinearMap.adjoint Y b)) (A a)} := by
    ext A
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨X, hX, rfl⟩ Y hY a b
      have hYX : Y * X = X * Y := hX Y hY
      change ⟪b, X (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, X a⟫_ℂ
      rw [adjoint_inner_left]
      exact congrArg (fun f : K →L[ℂ] K => ⟪b, f a⟫_ℂ) hYX.symm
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

private lemma isCompact_closedBall_wot (T : K →L[ℂ] K) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (K →WOT[ℂ] K)) := by
  have hshift : (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (K →WOT[ℂ] K)) =
      (fun A : K →WOT[ℂ] K => ContinuousLinearMapWOT.ofCLM T + A) ''
        (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : K →L[ℂ] K) r) := by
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
  set K0 : Set (K →WOT[ℂ] K) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : K →L[ℂ] K) r
  set ind := ContinuousLinearMapWOT.inducingFn (RingHom.id ℂ) K K
  rw [(ContinuousLinearMapWOT.isInducing_inducingFn (σ := RingHom.id ℂ) (E := K) (F := K)).isCompact_iff]
  set B : Set ((K × StrongDual ℂ K) → ℂ) :=
    Set.univ.pi (fun p => Metric.closedBall (0 : ℂ) (r * ‖p.1‖ * ‖p.2‖))
  have hB_cpct : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hsub : ind '' K0 ⊆ B := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩ p _
    simp only [Metric.mem_closedBall, dist_zero_right] at hA ⊢
    change ‖p.2 (A p.1)‖ ≤ r * ‖p.1‖ * ‖p.2‖
    calc ‖p.2 (A p.1)‖ ≤ ‖p.2‖ * ‖A p.1‖ := p.2.le_opNorm _
      _ ≤ ‖p.2‖ * (‖A‖ * ‖p.1‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖p.2‖ * (r * ‖p.1‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _)
      _ = r * ‖p.1‖ * ‖p.2‖ := by ring
  have hclosed : IsClosed (ind '' K0) := by
    rw [← closure_subset_iff_isClosed]
    intro φ hφ
    have hpt : ∀ (F : ((K × StrongDual ℂ K) → ℂ) → ℂ), Continuous F →
        (∀ A : K →L[ℂ] K, ‖A‖ ≤ r → F (ind (ContinuousLinearMapWOT.ofCLM A)) = 0) →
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
      have hcl : IsClosed {ψ : (K × StrongDual ℂ K) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} :=
        isClosed_le (continuous_norm.comp (continuous_apply (x, y))) continuous_const
      have hmem : φ ∈ closure {ψ : (K × StrongDual ℂ K) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} := by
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
    let lfun : K → StrongDual ℂ K := fun x =>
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
    let Af : K → K := fun x => (InnerProductSpace.toDual ℂ K).symm (lfun x)
    have hAf_inner : ∀ x z : K, ⟪z, Af x⟫_ℂ = φ (x, innerSL ℂ z) := by
      intro x z
      have h1 : ⟪Af x, z⟫_ℂ = lfun x z := InnerProductSpace.toDual_symm_apply
      have h2 : ⟪z, Af x⟫_ℂ = star (⟪Af x, z⟫_ℂ) := (inner_conj_symm z (Af x)).symm
      rw [h2, h1]
      change star (star (φ (x, innerSL ℂ z))) = φ (x, innerSL ℂ z)
      exact star_star _
    let A : K →L[ℂ] K := LinearMap.mkContinuous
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
        have h1 : ‖Af x‖ = ‖lfun x‖ := (InnerProductSpace.toDual ℂ K).symm.norm_map _
        rw [h1]
        exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hr (norm_nonneg x)) _)
    have hAn : ‖A‖ ≤ r := LinearMap.mkContinuous_norm_le _ hr _
    refine ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, by simpa [Metric.mem_closedBall] using hAn, rfl⟩, ?_⟩
    funext ⟨x, y⟩
    set z : K := (InnerProductSpace.toDual ℂ K).symm y
    have hy_eq : y = innerSL ℂ z := by
      ext w
      change y w = ⟪z, w⟫_ℂ
      exact (InnerProductSpace.toDual_symm_apply).symm
    rw [hy_eq]
    exact hAf_inner x z
  exact hB_cpct.of_isClosed_subset hclosed hsub

private lemma cayley_commutes_sa (F : StarSubalgebra ℂ (K →L[ℂ] K)) [FiniteDimensional ℂ F]
    (X : K →L[ℂ] K)
    (hX : ∀ u : unitary F, X * (u.1 : K →L[ℂ] K) = (u.1 : K →L[ℂ] K) * X)
    {a : F} (ha : star a = a) :
    (a : K →L[ℂ] K) * X = X * (a : K →L[ℂ] K) := by
  let e1 : F := 1 - Complex.I • a
  let e2 : F := 1 + Complex.I • a
  have ha_sa : ContinuousLinearMap.adjoint (a : K →L[ℂ] K) = (a : K →L[ℂ] K) := by
    exact congrArg Subtype.val ha
  have hinj : Function.Injective (LinearMap.mulLeft ℂ e1) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    ext ξ
    have hpt : (e1 : K →L[ℂ] K) ((b : K →L[ℂ] K) ξ) = 0 :=
      congrArg (fun f : F => (f : K →L[ℂ] K) ξ) hb
    have heq : (b : K →L[ℂ] K) ξ = Complex.I • (a : K →L[ℂ] K) ((b : K →L[ℂ] K) ξ) := by
      have : (b : K →L[ℂ] K) ξ - Complex.I • (a : K →L[ℂ] K) ((b : K →L[ℂ] K) ξ) = 0 := by
        simpa [e1] using hpt
      exact sub_eq_zero.mp this
    set y : K := (b : K →L[ℂ] K) ξ
    have hreal : (⟪y, (a : K →L[ℂ] K) y⟫_ℂ).im = 0 := by
      have hconj : star ⟪y, (a : K →L[ℂ] K) y⟫_ℂ = ⟪y, (a : K →L[ℂ] K) y⟫_ℂ := by
        calc star ⟪y, (a : K →L[ℂ] K) y⟫_ℂ = ⟪(a : K →L[ℂ] K) y, y⟫_ℂ := inner_conj_symm _ _
          _ = ⟪y, ContinuousLinearMap.adjoint (a : K →L[ℂ] K) y⟫_ℂ :=
              (adjoint_inner_right (a : K →L[ℂ] K) y y).symm
          _ = ⟪y, (a : K →L[ℂ] K) y⟫_ℂ := by rw [ha_sa]
      have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have hinner : ⟪y, y⟫_ℂ = Complex.I * ⟪y, (a : K →L[ℂ] K) y⟫_ℂ := by
      calc ⟪y, y⟫_ℂ = ⟪y, Complex.I • (a : K →L[ℂ] K) y⟫_ℂ :=
            congrArg (fun v => ⟪y, v⟫_ℂ) heq
        _ = Complex.I * ⟪y, (a : K →L[ℂ] K) y⟫_ℂ := inner_smul_right _ _ _
    have hre := congrArg Complex.re hinner
    have hre_lhs : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      change (((‖y‖ : ℝ) : ℂ) ^ 2).re = ‖y‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hre_rhs : (Complex.I * ⟪y, (a : K →L[ℂ] K) y⟫_ℂ).re = 0 := by
      simp [hreal]
    rw [hre_lhs, hre_rhs] at hre
    have hy0 : ‖y‖ = 0 := sq_eq_zero_iff.mp hre
    exact norm_eq_zero.mp hy0
  have hsurj : Function.Surjective (LinearMap.mulLeft ℂ e1) :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨c, hc⟩ := hsurj 1
  have he1c : e1 * c = 1 := hc
  have hce1 : c * e1 = 1 := by
    have hmul : e1 * (c * e1 - 1) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, he1c, one_mul, sub_self]
    exact sub_eq_zero.mp (hinj (by simpa [LinearMap.mulLeft_apply] using hmul))
  have hstar_e1 : star e1 = e2 := by
    simp [e1, e2, ha, star_smul]
  have hstar_e2 : star e2 = e1 := by
    simp only [e1, e2, star_add, star_one, star_smul, ha, Complex.star_def, Complex.conj_I, neg_smul]
    abel
  have hce2_star : star c * e2 = 1 := by
    have h := congrArg star he1c
    simpa [star_mul, hstar_e1] using h
  have he2_star_c : e2 * star c = 1 := by
    have h := congrArg star hce1
    simpa [star_mul, hstar_e1] using h
  have he12 : e1 * e2 = e2 * e1 := by
    dsimp only [e1, e2]
    simp only [sub_mul, add_mul, mul_add, mul_sub, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
    abel
  have hce2 : e2 * c = c * e2 := by
    have h1 : e1 * (e2 * c) = e2 := by
      rw [← mul_assoc, he12, mul_assoc, he1c, mul_one]
    have h2 : e1 * (c * e2) = e2 := by
      rw [← mul_assoc, he1c, one_mul]
    exact hinj (by simpa [LinearMap.mulLeft_apply] using h1.trans h2.symm)
  have hc_star_c : c * star c = star c * c := by
    have h1 : e2 * (c * star c) = c := by
      rw [← mul_assoc, hce2, mul_assoc, he2_star_c, mul_one]
    have h2 : e2 * (star c * c) = c := by
      rw [← mul_assoc, he2_star_c, one_mul]
    calc c * star c = (star c * e2) * (c * star c) := by rw [hce2_star, one_mul]
      _ = star c * (e2 * (c * star c)) := by rw [mul_assoc]
      _ = star c * (e2 * (star c * c)) := by rw [h1, h2]
      _ = (star c * e2) * (star c * c) := by rw [mul_assoc]
      _ = star c * c := by rw [hce2_star, one_mul]
  let u : F := e2 * c
  have hu_mem : u ∈ unitary F := by
    rw [Unitary.mem_iff]
    constructor
    · calc star u * u = (star c * star e2) * (e2 * c) := by simp [u, star_mul]
        _ = star c * (e1 * e2) * c := by rw [hstar_e2]; simp only [mul_assoc]
        _ = star c * (e2 * e1) * c := by rw [he12]
        _ = (star c * e2) * (e1 * c) := by simp only [mul_assoc]
        _ = 1 := by rw [hce2_star, he1c, mul_one]
    · calc u * star u = (e2 * c) * (star c * e1) := by simp [u, star_mul, hstar_e2]
        _ = e2 * (c * star c) * e1 := by simp only [mul_assoc]
        _ = e2 * (star c * c) * e1 := by rw [hc_star_c]
        _ = (e2 * star c) * (c * e1) := by simp only [mul_assoc]
        _ = 1 := by rw [he2_star_c, hce1, mul_one]
  have hu_comm : X * (u : K →L[ℂ] K) = (u : K →L[ℂ] K) * X := hX ⟨u, hu_mem⟩
  have hu_add : u + 1 = (2 : ℂ) • c := by
    have hsum : e2 + e1 = (2 : ℂ) • (1 : F) := by
      dsimp only [e1, e2]
      rw [two_smul]
      abel
    calc u + 1 = e2 * c + e1 * c := by rw [he1c]
      _ = (e2 + e1) * c := (add_mul e2 e1 c).symm
      _ = ((2 : ℂ) • (1 : F)) * c := by rw [hsum]
      _ = (2 : ℂ) • c := by rw [smul_mul_assoc, one_mul]
  have hc_comm : X * (c : K →L[ℂ] K) = (c : K →L[ℂ] K) * X := by
    have h2c : (2 : ℂ) • (X * (c : K →L[ℂ] K)) = (2 : ℂ) • ((c : K →L[ℂ] K) * X) := by
      have hu_add_val : (u : K →L[ℂ] K) + 1 = (2 : ℂ) • (c : K →L[ℂ] K) :=
        congrArg Subtype.val hu_add
      calc (2 : ℂ) • (X * (c : K →L[ℂ] K))
          = X * ((2 : ℂ) • (c : K →L[ℂ] K)) := (mul_smul_comm _ _ _).symm
        _ = X * ((u : K →L[ℂ] K) + 1) := by rw [← hu_add_val]
        _ = X * (u : K →L[ℂ] K) + X := by rw [mul_add, mul_one]
        _ = (u : K →L[ℂ] K) * X + X := by rw [hu_comm]
        _ = ((u : K →L[ℂ] K) + 1) * X := by rw [add_mul, one_mul]
        _ = ((2 : ℂ) • (c : K →L[ℂ] K)) * X := by rw [hu_add_val]
        _ = (2 : ℂ) • ((c : K →L[ℂ] K) * X) := smul_mul_assoc _ _ _
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    exact smul_right_injective (K →L[ℂ] K) h2ne h2c
  have he1_comm : (e1 : K →L[ℂ] K) * X = X * (e1 : K →L[ℂ] K) := by
    have h1 : (e1 : K →L[ℂ] K) * (c : K →L[ℂ] K) = 1 := congrArg Subtype.val he1c
    have h2 : (c : K →L[ℂ] K) * (e1 : K →L[ℂ] K) = 1 := congrArg Subtype.val hce1
    calc (e1 : K →L[ℂ] K) * X
        = (e1 : K →L[ℂ] K) * X * ((c : K →L[ℂ] K) * (e1 : K →L[ℂ] K)) := by rw [h2, mul_one]
      _ = (e1 : K →L[ℂ] K) * (X * (c : K →L[ℂ] K)) * (e1 : K →L[ℂ] K) := by
          simp only [mul_assoc]
      _ = (e1 : K →L[ℂ] K) * ((c : K →L[ℂ] K) * X) * (e1 : K →L[ℂ] K) := by rw [hc_comm]
      _ = ((e1 : K →L[ℂ] K) * (c : K →L[ℂ] K)) * X * (e1 : K →L[ℂ] K) := by
          simp only [mul_assoc]
      _ = X * (e1 : K →L[ℂ] K) := by rw [h1, one_mul]
  have hI_comm : Complex.I • ((a : K →L[ℂ] K) * X) = Complex.I • (X * (a : K →L[ℂ] K)) := by
    have hsub : X - Complex.I • ((a : K →L[ℂ] K) * X) =
        X - Complex.I • (X * (a : K →L[ℂ] K)) := by
      have h := he1_comm
      change (1 - Complex.I • (a : K →L[ℂ] K)) * X = X * (1 - Complex.I • (a : K →L[ℂ] K)) at h
      rw [sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm] at h
      exact h
    exact neg_injective (add_left_cancel (a := X) (by simpa [sub_eq_add_neg] using hsub))
  exact smul_right_injective (K →L[ℂ] K) Complex.I_ne_zero hI_comm

private lemma cayley_commutes_of_commutes_unitary (F : StarSubalgebra ℂ (K →L[ℂ] K))
    [FiniteDimensional ℂ F] (X : K →L[ℂ] K)
    (hX : ∀ u : unitary F, X * (u.1 : K →L[ℂ] K) = (u.1 : K →L[ℂ] K) * X) :
    X ∈ Set.centralizer (F : Set (K →L[ℂ] K)) := by
  intro y hy
  let yf : F := ⟨y, hy⟩
  let a : F := ((2 : ℂ)⁻¹) • (yf + star yf)
  let b : F := (-Complex.I * (2 : ℂ)⁻¹) • (yf - star yf)
  have ha : star a = a := by
    simp only [a, star_smul, star_add, star_star]
    have h2 : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp
    rw [h2, add_comm]
  have hb : star b = b := by
    simp only [b, star_smul, star_sub, star_star]
    have hcoeff : star (-Complex.I * (2 : ℂ)⁻¹) = Complex.I * (2 : ℂ)⁻¹ := by
      simp
    rw [hcoeff]
    have hneg : star yf - yf = -(yf - star yf) := by abel
    rw [hneg, smul_neg, ← neg_smul, neg_mul]
  have hy_eq : yf = a + Complex.I • b := by
    dsimp only [a, b]
    rw [smul_smul]
    have hI : Complex.I * (-Complex.I * (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      calc Complex.I * (-Complex.I * (2 : ℂ)⁻¹)
          = -(Complex.I * Complex.I) * (2 : ℂ)⁻¹ := by ring
        _ = -(-1) * (2 : ℂ)⁻¹ := by rw [Complex.I_mul_I]
        _ = (2 : ℂ)⁻¹ := by ring
    rw [hI, ← smul_add]
    have hsum : (yf + star yf) + (yf - star yf) = (2 : ℂ) • yf := by
      rw [two_smul]; abel
    rw [hsum, smul_smul]
    norm_num
  have h1 : (a : K →L[ℂ] K) * X = X * (a : K →L[ℂ] K) := cayley_commutes_sa F X hX ha
  have h2 : (b : K →L[ℂ] K) * X = X * (b : K →L[ℂ] K) := cayley_commutes_sa F X hX hb
  have hy_val : y = (a : K →L[ℂ] K) + Complex.I • (b : K →L[ℂ] K) := congrArg Subtype.val hy_eq
  rw [hy_val, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, h2]

private def conjCLM (v : K →L[ℂ] K) : (K →L[ℂ] K) →L[ℂ] (K →L[ℂ] K) :=
  LinearMap.mkContinuous
    { toFun := fun A => v * A * star v
      map_add' := fun A B => by rw [mul_add, add_mul]
      map_smul' := fun c A => by
        simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }
    (‖v‖ * ‖star v‖)
    (fun A => by
      change ‖v * A * star v‖ ≤ ‖v‖ * ‖star v‖ * ‖A‖
      calc ‖v * A * star v‖
          ≤ ‖v * A‖ * ‖star v‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖v‖ * ‖A‖) * ‖star v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ = ‖v‖ * ‖star v‖ * ‖A‖ := by ring)

private lemma exists_commutant_approx_fd (F : StarSubalgebra ℂ (K →L[ℂ] K))
    [FiniteDimensional ℂ F] (M : StarSubalgebra ℂ (K →L[ℂ] K))
    (hFM : (F : Set (K →L[ℂ] K)) ⊆ M) (T : K →L[ℂ] K) :
    ∃ X ∈ Set.centralizer (F : Set (K →L[ℂ] K)),
      ‖T - X‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T := by
  have : ProperSpace F := ProperSpace.of_locallyCompactSpace ℂ
  have hU_closed : IsClosed (unitary F : Set F) := by
    have heq : (unitary F : Set F) =
        {u : F | star u * u = 1} ∩ {u : F | u * star u = 1} := by
      ext u; exact Unitary.mem_iff
    rw [heq]
    exact (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  have hU_sub : (unitary F : Set F) ⊆ Metric.closedBall (0 : F) 1 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsu : star (u : K →L[ℂ] K) * (u : K →L[ℂ] K) = 1 :=
      congrArg Subtype.val (Unitary.mem_iff.mp hu).1
    exact norm_le_one_of_star_mul_eq_one hsu
  have hU_compact : IsCompact (unitary F : Set F) :=
    (isCompact_closedBall (0 : F) 1).of_isClosed_subset hU_closed hU_sub
  have : CompactSpace (unitary F) := isCompact_iff_compactSpace.mp hU_compact
  have : IsTopologicalGroup (unitary F) :=
    { continuous_mul := continuous_induced_rng.mpr
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd))
      continuous_inv := continuous_induced_rng.mpr
        (continuous_star.comp continuous_subtype_val) }
  let : MeasurableSpace (unitary F) := borel (unitary F)
  have : BorelSpace (unitary F) := ⟨rfl⟩
  let K0 : TopologicalSpace.PositiveCompacts (unitary F) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ : Measure (unitary F) := Measure.haarMeasure K0
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let f : unitary F → (K →L[ℂ] K) := fun u => (u.1 : K →L[ℂ] K) * T * star (u.1 : K →L[ℂ] K)
  have hval_cont : Continuous (fun u : unitary F => (u.1 : K →L[ℂ] K)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hf_cont : Continuous f :=
    (hval_cont.mul continuous_const).mul (continuous_star.comp hval_cont)
  have hf_int : Integrable f μ :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let X : K →L[ℂ] K := ∫ u, f u ∂μ
  have hX_unitary : ∀ v : unitary F, X * (v.1 : K →L[ℂ] K) = (v.1 : K →L[ℂ] K) * X := by
    intro v
    have hconj : (v.1 : K →L[ℂ] K) * X * star (v.1 : K →L[ℂ] K) = X := by
      calc (v.1 : K →L[ℂ] K) * X * star (v.1 : K →L[ℂ] K)
          = conjCLM (v.1 : K →L[ℂ] K) (∫ u, f u ∂μ) := rfl
        _ = ∫ u, conjCLM (v.1 : K →L[ℂ] K) (f u) ∂μ :=
            ((conjCLM (v.1 : K →L[ℂ] K)).integral_comp_comm hf_int).symm
        _ = ∫ u, f (v * u) ∂μ := by
            congr 1
            funext u
            change (v.1 : K →L[ℂ] K) * ((u.1 : K →L[ℂ] K) * T * star (u.1 : K →L[ℂ] K)) *
                star (v.1 : K →L[ℂ] K) =
              ((v.1 : K →L[ℂ] K) * (u.1 : K →L[ℂ] K)) * T *
                star ((v.1 : K →L[ℂ] K) * (u.1 : K →L[ℂ] K))
            rw [star_mul]
            simp only [mul_assoc]
        _ = ∫ u, f u ∂μ := MeasureTheory.integral_mul_left_eq_self f v
        _ = X := rfl
    have hv_star : star (v.1 : K →L[ℂ] K) * (v.1 : K →L[ℂ] K) = 1 :=
      congrArg Subtype.val (Unitary.mem_iff.mp v.2).1
    calc X * (v.1 : K →L[ℂ] K)
        = ((v.1 : K →L[ℂ] K) * X * star (v.1 : K →L[ℂ] K)) * (v.1 : K →L[ℂ] K) := by rw [hconj]
      _ = (v.1 : K →L[ℂ] K) * X * (star (v.1 : K →L[ℂ] K) * (v.1 : K →L[ℂ] K)) := by
          simp only [mul_assoc]
      _ = (v.1 : K →L[ℂ] K) * X := by rw [hv_star, mul_one]
  have hX_cent : X ∈ Set.centralizer (F : Set (K →L[ℂ] K)) :=
    cayley_commutes_of_commutes_unitary F X hX_unitary
  refine ⟨X, hX_cent, ?_⟩
  have hT_int : ∫ _ : unitary F, T ∂μ = T := by
    rw [MeasureTheory.integral_const]
    simp
  have hdiff_eq : T - X = ∫ u, (T - f u) ∂μ := by
    rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const T) hf_int, hT_int]
  have hnorm_le : ‖T - X‖ ≤ ∫ u, ‖T - f u‖ ∂μ := by
    rw [hdiff_eq]
    exact MeasureTheory.norm_integral_le_integral_norm _
  have hpt_le : ∀ u : unitary F, ‖T - f u‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T := by
    intro u
    have hu_left : (u.1 : K →L[ℂ] K) * star (u.1 : K →L[ℂ] K) = 1 :=
      congrArg Subtype.val (Unitary.mem_iff.mp u.2).2
    have hu_right : star (u.1 : K →L[ℂ] K) * (u.1 : K →L[ℂ] K) = 1 :=
      congrArg Subtype.val (Unitary.mem_iff.mp u.2).1
    have hrew : T - f u = (T * (u.1 : K →L[ℂ] K) - (u.1 : K →L[ℂ] K) * T) *
        star (u.1 : K →L[ℂ] K) := by
      dsimp only [f]
      rw [sub_mul, mul_assoc T, hu_left, mul_one]
    have hu_norm : ‖(u.1 : K →L[ℂ] K)‖ ≤ 1 := norm_le_one_of_star_mul_eq_one hu_right
    have hsu_norm : ‖star (u.1 : K →L[ℂ] K)‖ ≤ 1 := by simpa [norm_star] using hu_norm
    have hu_M : (u.1 : K →L[ℂ] K) ∈ (M : Set (K →L[ℂ] K)) := hFM u.1.2
    have hcomm_le : ‖T * (u.1 : K →L[ℂ] K) - (u.1 : K →L[ℂ] K) * T‖ ≤
        commSeminorm (M : Set (K →L[ℂ] K)) T :=
      le_csSup (commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) T) ⟨(u.1 : K →L[ℂ] K), hu_M, hu_norm, rfl⟩
    rw [hrew]
    calc ‖(T * (u.1 : K →L[ℂ] K) - (u.1 : K →L[ℂ] K) * T) * star (u.1 : K →L[ℂ] K)‖
        ≤ ‖T * (u.1 : K →L[ℂ] K) - (u.1 : K →L[ℂ] K) * T‖ * ‖star (u.1 : K →L[ℂ] K)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T * 1 :=
          mul_le_mul hcomm_le hsu_norm (norm_nonneg _) (commSeminorm_nonneg _ _)
      _ = commSeminorm (M : Set (K →L[ℂ] K)) T := mul_one _
  have hint_norm : Integrable (fun u : unitary F => ‖T - f u‖) μ :=
    ((continuous_const.sub hf_cont).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_le : ∫ u, ‖T - f u‖ ∂μ ≤ ∫ _ : unitary F, commSeminorm (M : Set (K →L[ℂ] K)) T ∂μ :=
    MeasureTheory.integral_mono hint_norm (MeasureTheory.integrable_const _) hpt_le
  have hconst_int : ∫ _ : unitary F, commSeminorm (M : Set (K →L[ℂ] K)) T ∂μ =
      commSeminorm (M : Set (K →L[ℂ] K)) T := by
    rw [MeasureTheory.integral_const]
    simp
  linarith

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1.H1 := by
  intro K _ _ _ _ M _ _ _ _ hAFD T _
  rcases hAFD with ⟨F, hFD, hMono, hSub, hCent⟩
  set r : ℝ := sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}
  have hr_nn : 0 ≤ r := OMA.P_mo_478297_R1_H2_R1_H4_R1_H1.commSeminorm_nonneg _ _
  have happrox : ∀ m : ℕ, ∃ X ∈ Set.centralizer (F m : Set (K →L[ℂ] K)), ‖T - X‖ ≤ r := fun m => by
    have := hFD m
    exact OMA.P_mo_478297_R1_H2_R1_H4_R1_H1.exists_commutant_approx_fd (F m) M (hSub m) T
  choose X hX_cent hX_norm using happrox
  let seq : ℕ → (K →WOT[ℂ] K) := fun m => ContinuousLinearMapWOT.ofCLM (X m)
  set Sball : Set (K →WOT[ℂ] K) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r
  have hSball_cpct : IsCompact Sball :=
    OMA.P_mo_478297_R1_H2_R1_H4_R1_H1.isCompact_closedBall_wot T hr_nn
  have hseq_mem : Filter.map seq Filter.atTop ≤ Filter.principal Sball := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    filter_upwards with m
    refine ⟨X m, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hX_norm m
  obtain ⟨A, hA_mem, hA_clust⟩ := hSball_cpct.exists_mapClusterPt hseq_mem
  rcases hA_mem with ⟨Xlim, hXlim_ball, rfl⟩
  have hF_le : ∀ {k m : ℕ}, k ≤ m → F k ≤ F m := by
    intro k m hkm
    induction hkm with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hMono _)
  have hXlim_cent_k : ∀ k : ℕ, Xlim ∈ Set.centralizer (F k : Set (K →L[ℂ] K)) := by
    intro k
    set Ck : Set (K →WOT[ℂ] K) :=
      ContinuousLinearMapWOT.ofCLM '' Set.centralizer (F k : Set (K →L[ℂ] K))
    have hCk_closed : IsClosed Ck :=
      OMA.P_mo_478297_R1_H2_R1_H4_R1_H1.isClosed_centralizer_wot (F k : Set (K →L[ℂ] K))
    have hmem_cl : ContinuousLinearMapWOT.ofCLM Xlim ∈ closure Ck := by
      rw [mem_closure_iff_clusterPt]
      have hev_Ck : Ck ∈ Filter.map seq Filter.atTop := by
        rw [Filter.mem_map]
        filter_upwards [Filter.eventually_ge_atTop k] with m hm
        refine ⟨X m, ?_, rfl⟩
        intro Y hY
        exact hX_cent m Y (hF_le hm hY)
      exact ClusterPt.mono hA_clust (Filter.le_principal_iff.mpr hev_Ck)
    rw [hCk_closed.closure_eq] at hmem_cl
    rcases hmem_cl with ⟨Z, hZ, hZeq⟩
    have hZX : Z = Xlim := congrArg ContinuousLinearMapWOT.toCLM hZeq
    rwa [← hZX]
  have hXlim_cent_M : Xlim ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := by
    rw [← hCent]
    intro Y hY
    rcases Set.mem_iUnion.mp hY with ⟨k, hYk⟩
    exact hXlim_cent_k k Y hYk
  have hbdd : BddBelow ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Z, _, rfl⟩
    exact norm_nonneg _
  have hdist_le : sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K))) ≤ ‖T - Xlim‖ :=
    csInf_le hbdd ⟨Xlim, hXlim_cent_M, rfl⟩
  have hnorm_lim : ‖T - Xlim‖ ≤ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hXlim_ball
    exact hXlim_ball
  exact hdist_le.trans hnorm_lim
