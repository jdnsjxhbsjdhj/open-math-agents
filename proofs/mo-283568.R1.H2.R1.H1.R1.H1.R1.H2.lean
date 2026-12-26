import OMAReductions.R_mo_283568_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_283568_R1_H2_R1_H1_R1_H1_R1_H2

open OMA.S_mo_283568 Bundle Filter Topology
open scoped Bundle ContDiff Manifold Matrix

/-! Section 1: Stereographic chart and basis helpers -/

private lemma chart_target (p : S2) : (extChartAt (𝓡 2) p).target = Set.univ := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe,
    Set.inter_univ, Set.range_id]
  exact stereographic'_target (-p)

private lemma chart_right_inv (p : S2) (y : E2) :
    (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y) = y :=
  (extChartAt (𝓡 2) p).right_inv (by rw [chart_target]; trivial)

private lemma chart_map_target (p : S2) (y : E2) :
    (extChartAt (𝓡 2) p).symm y ∈ (extChartAt (𝓡 2) p).source :=
  (extChartAt (𝓡 2) p).map_target (by rw [chart_target]; trivial)

private lemma chart_right_deriv (p : S2) (y : E2) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) y) := by
  have hy : y ∈ (extChartAt (𝓡 2) p).target := by rw [chart_target]; trivial
  simpa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using
    mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 2) (x := p) hy

private lemma chart_left_deriv (p : S2) (y : E2) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y)) := by
  have hy : y ∈ (extChartAt (𝓡 2) p).target := by rw [chart_target]; trivial
  simpa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using
    mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := p) hy

private lemma basis_expansion (v : E2) : (∑ i : Fin 2, v i • basisVec2 i) = v := by
  simpa [basisVec2] using (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v

/-! Section 2: Partial derivative and 2x2 matrix calculus helpers -/

private lemma partialDeriv2_const (c : ℝ) (i : Fin 2) (y : E2) :
    partialDeriv2 (fun _ => c) i y = 0 := by
  simp [partialDeriv2]

private lemma partialDeriv2_congr_on {U : Set E2} (hU : IsOpen U) {f g : E2 → ℝ}
    (hfg : Set.EqOn f g U) {y : E2} (hy : y ∈ U) (i : Fin 2) :
    partialDeriv2 f i y = partialDeriv2 g i y := by
  have hev : f =ᶠ[𝓝 y] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hy) hfg
  simp [partialDeriv2, hev.fderiv_eq]

private lemma partialDeriv2_add {f g : E2 → ℝ} {y : E2}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (i : Fin 2) :
    partialDeriv2 (fun z => f z + g z) i y = partialDeriv2 f i y + partialDeriv2 g i y := by
  have h := congr_arg (fun L => L (basisVec2 i)) (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  change fderiv ℝ (f + g) y (basisVec2 i) = _
  simpa [partialDeriv2] using h

private lemma partialDeriv2_sub {f g : E2 → ℝ} {y : E2}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (i : Fin 2) :
    partialDeriv2 (fun z => f z - g z) i y = partialDeriv2 f i y - partialDeriv2 g i y := by
  have h := congr_arg (fun L => L (basisVec2 i)) (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  change fderiv ℝ (f - g) y (basisVec2 i) = _
  simpa [partialDeriv2] using h

private lemma partialDeriv2_neg {f : E2 → ℝ} {y : E2}
    (_hf : DifferentiableAt ℝ f y) (i : Fin 2) :
    partialDeriv2 (fun z => -f z) i y = -partialDeriv2 f i y := by
  simp [partialDeriv2]

private lemma partialDeriv2_mul {f g : E2 → ℝ} {y : E2}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (i : Fin 2) :
    partialDeriv2 (fun z => f z * g z) i y =
      partialDeriv2 f i y * g y + f y * partialDeriv2 g i y := by
  have h : fderiv ℝ (f * g) y (basisVec2 i) =
      f y * fderiv ℝ g y (basisVec2 i) + g y * fderiv ℝ f y (basisVec2 i) := by
    simpa [smul_eq_mul] using
      congr_arg (fun L => L (basisVec2 i)) (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ (f * g) y (basisVec2 i) = _
  rw [h]
  unfold partialDeriv2
  ring

private lemma partialDeriv2_comp {f : E2 → ℝ} {φ : E2 → E2} {y : E2}
    (hf : DifferentiableAt ℝ f (φ y)) (hφ : DifferentiableAt ℝ φ y) (j : Fin 2) :
    partialDeriv2 (fun z => f (φ z)) j y =
      ∑ a : Fin 2, (fderiv ℝ φ y (basisVec2 j) a) * partialDeriv2 f a (φ y) := by
  have h := congr_arg (fun L => L (basisVec2 j)) (hf.hasFDerivAt.comp y hφ.hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ φ) y (basisVec2 j) = _
  rw [h, ContinuousLinearMap.comp_apply]
  have hexp := (basis_expansion (fderiv ℝ φ y (basisVec2 j))).symm
  conv_lhs => rw [hexp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

private lemma contDiffOn_partialDeriv2 {U : Set E2} (hU : IsOpen U) {f : E2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (i : Fin 2) :
    ContDiffOn ℝ ∞ (partialDeriv2 f i) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private lemma contDiff_partialDeriv2 {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (partialDeriv2 f i) :=
  contDiffOn_univ.mp (contDiffOn_partialDeriv2 isOpen_univ hf.contDiffOn i)

private lemma partialDeriv2_comm {U : Set E2} (hU : IsOpen U) {f : E2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {y : E2} (hy : y ∈ U) (i j : Fin 2) :
    partialDeriv2 (partialDeriv2 f j) i y = partialDeriv2 (partialDeriv2 f i) j y := by
  have happly : ∀ v w : E2,
      fderiv ℝ (fun z => fderiv ℝ f z v) y w = fderiv ℝ (fderiv ℝ f) y w v := by
    intro v w
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) y :=
      (hf.fderiv_of_isOpen hU (by simp)).contDiffAt (hU.mem_nhds hy)
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f) y := hfd.differentiableAt (by simp)
    have h1 := hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const v y)
    simpa using congr_arg (fun L => L w) h1.fderiv
  unfold partialDeriv2
  rw [happly (basisVec2 j) (basisVec2 i), happly (basisVec2 i) (basisVec2 j)]
  have hmin : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  exact ((hf.contDiffAt (hU.mem_nhds hy)).isSymmSndFDerivAt hmin).eq (basisVec2 i) (basisVec2 j)

private noncomputable def matPartial (M : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (j : Fin 2) (y : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c => partialDeriv2 (fun z => M z r c) j y

private lemma matPartial_congr_on {U : Set E2} (hU : IsOpen U)
    {M N : E2 → Matrix (Fin 2) (Fin 2) ℝ} (hMN : ∀ z ∈ U, M z = N z)
    {y : E2} (hy : y ∈ U) (j : Fin 2) :
    matPartial M j y = matPartial N j y := by
  ext r c
  exact partialDeriv2_congr_on hU (fun z hz => congr_fun (congr_fun (hMN z hz) r) c) hy j

private lemma matPartial_add {M N : E2 → Matrix (Fin 2) (Fin 2) ℝ} {y : E2}
    (hM : ∀ r c, DifferentiableAt ℝ (fun z => M z r c) y)
    (hN : ∀ r c, DifferentiableAt ℝ (fun z => N z r c) y) (j : Fin 2) :
    matPartial (fun z => M z + N z) j y = matPartial M j y + matPartial N j y := by
  ext r c
  exact partialDeriv2_add (hM r c) (hN r c) j

private lemma matPartial_sub {M N : E2 → Matrix (Fin 2) (Fin 2) ℝ} {y : E2}
    (hM : ∀ r c, DifferentiableAt ℝ (fun z => M z r c) y)
    (hN : ∀ r c, DifferentiableAt ℝ (fun z => N z r c) y) (j : Fin 2) :
    matPartial (fun z => M z - N z) j y = matPartial M j y - matPartial N j y := by
  ext r c
  exact partialDeriv2_sub (hM r c) (hN r c) j

private lemma matPartial_transpose (M : E2 → Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) (y : E2) :
    matPartial (fun z => (M z)ᵀ) j y = (matPartial M j y)ᵀ := by
  ext r c
  rfl

private lemma matPartial_smul {f : E2 → ℝ} {M : E2 → Matrix (Fin 2) (Fin 2) ℝ} {y : E2}
    (hf : DifferentiableAt ℝ f y) (hM : ∀ r c, DifferentiableAt ℝ (fun z => M z r c) y)
    (j : Fin 2) :
    matPartial (fun z => f z • M z) j y =
      partialDeriv2 f j y • M y + f y • matPartial M j y := by
  ext r c
  exact partialDeriv2_mul hf (hM r c) j

private lemma matPartial_mul {M N : E2 → Matrix (Fin 2) (Fin 2) ℝ} {y : E2}
    (hM : ∀ r c, DifferentiableAt ℝ (fun z => M z r c) y)
    (hN : ∀ r c, DifferentiableAt ℝ (fun z => N z r c) y) (j : Fin 2) :
    matPartial (fun z => M z * N z) j y =
      matPartial M j y * N y + M y * matPartial N j y := by
  ext r c
  simp only [matPartial, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have h0 : DifferentiableAt ℝ (fun z => M z r 0 * N z 0 c) y := (hM r 0).mul (hN 0 c)
  have h1 : DifferentiableAt ℝ (fun z => M z r 1 * N z 1 c) y := (hM r 1).mul (hN 1 c)
  rw [partialDeriv2_add h0 h1,
    partialDeriv2_mul (hM r 0) (hN 0 c), partialDeriv2_mul (hM r 1) (hN 1 c)]
  ring

private lemma matPartial_comp {M : E2 → Matrix (Fin 2) (Fin 2) ℝ} {φ : E2 → E2} {y : E2}
    (hM : ∀ r c, DifferentiableAt ℝ (fun w => M w r c) (φ y))
    (hφ : DifferentiableAt ℝ φ y) (j : Fin 2) :
    matPartial (fun z => M (φ z)) j y =
      ∑ a : Fin 2, (fderiv ℝ φ y (basisVec2 j) a) • matPartial M a (φ y) := by
  ext r c
  simp only [matPartial, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact partialDeriv2_comp (hM r c) hφ j

private lemma matPartial_comm {U : Set E2} (hU : IsOpen U)
    {M : E2 → Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ r c, ContDiffOn ℝ ∞ (fun z => M z r c) U)
    {y : E2} (hy : y ∈ U) (i j : Fin 2) :
    matPartial (matPartial M j) i y = matPartial (matPartial M i) j y := by
  ext r c
  exact partialDeriv2_comm hU (hM r c) hy i j

private lemma diffAt_matMul {M N : E2 → Matrix (Fin 2) (Fin 2) ℝ} {y : E2}
    (hM : ∀ r c, DifferentiableAt ℝ (fun z => M z r c) y)
    (hN : ∀ r c, DifferentiableAt ℝ (fun z => N z r c) y) :
    ∀ r c, DifferentiableAt ℝ (fun z => (M z * N z) r c) y := by
  intro r c
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hM r 0).mul (hN 0 c)).add ((hM r 1).mul (hN 1 c))

private def skew2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c =>
    match r, c with
    | ⟨0, _⟩, ⟨1, _⟩ => -1
    | ⟨1, _⟩, ⟨0, _⟩ => 1
    | _, _ => 0

private lemma skew2_00 : skew2 0 0 = 0 := rfl
private lemma skew2_01 : skew2 0 1 = -1 := rfl
private lemma skew2_10 : skew2 1 0 = 1 := rfl
private lemma skew2_11 : skew2 1 1 = 0 := rfl

private lemma transpose_mul_skew2_mul (J : Matrix (Fin 2) (Fin 2) ℝ) :
    Jᵀ * skew2 * J = J.det • skew2 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two,
      skew2_00, skew2_01, skew2_10, skew2_11] <;> ring

private lemma sum_three (f : Fin 3 → ℝ) :
    ∑ k, f k = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ :=
  Fin.sum_univ_three f

/-! Section 3: Metric, Christoffel symbols, and 2D Riemann/Ricci identities -/

section Metric

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]

private lemma metric_symm (p : S2) (i j : Fin 2) (y : E2) :
    metricInChart p y i j = metricInChart p y j i := by
  simp only [metricInChart, Matrix.of_apply]
  exact real_inner_comm _ _

private lemma metric_transpose (p : S2) (y : E2) :
    (metricInChart p y)ᵀ = metricInChart p y := by
  ext i j
  exact metric_symm p j i y

private lemma metric_det_ne_zero (p : S2) (y : E2) : (metricInChart p y).det ≠ 0 := by
  let e := extChartAt (𝓡 2) p
  let d : E2 →L[ℝ] TangentSpace (𝓡 2) (e.symm y) := mfderiv (𝓡 2) (𝓡 2) e.symm y
  have hd : Function.Injective d := by
    apply Function.LeftInverse.injective (g := mfderiv (𝓡 2) (𝓡 2) e (e.symm y))
    intro v
    exact DFunLike.congr_fun (chart_right_deriv p y) v
  change (Matrix.gram ℝ (fun i => d (basisVec2 i))).det ≠ 0
  apply Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
  have h : LinearIndependent ℝ basisVec2 := by
    have heq : (⇑(EuclideanSpace.basisFun (Fin 2) ℝ) : Fin 2 → E2) = basisVec2 :=
      funext (EuclideanSpace.basisFun_apply (Fin 2) ℝ)
    rw [← heq]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
  exact h.map' d.toLinearMap (LinearMap.ker_eq_bot.mpr hd)

set_option maxHeartbeats 1000000 in
private lemma metric_smooth
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (i j : Fin 2) : ContDiff ℝ ∞ (fun y => metricInChart p y i j) := by
  let e := extChartAt (𝓡 2) p
  have he : ContMDiff (𝓡 2) (𝓡 2) ∞ e.symm := by
    rw [← contMDiffOn_univ, ← chart_target p]
    exact contMDiffOn_extChartAt_symm p
  have hd : ContMDiff (𝓡 2).tangent (𝓡 2).tangent ∞
      (tangentMap (𝓡 2) (𝓡 2) (e.symm : E2 → S2)) :=
    he.contMDiff_tangentMap (by simp)
  have hv (k : Fin 2) : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun y => (⟨e.symm y, mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 k)⟩ :
        TangentBundle (𝓡 2) S2)) := by
    have hsection : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
        (fun y : E2 => (⟨y, basisVec2 k⟩ : TangentBundle (𝓡 2) E2)) := by
      intro x
      apply (Bundle.contMDiffAt_section (IB := 𝓡 2) (F := E2)
        (E := TangentSpace (𝓡 2) (M := E2)) (n := ∞)
        (s := fun y : E2 => (basisVec2 k : TangentSpace (𝓡 2) y)) x).2
      simp only [trivializationAt_model_space_apply]
      exact contMDiffAt_const
    exact (hd.comp hsection).congr fun _ => rfl
  have hinner := ContMDiff.inner_bundle (IB := 𝓡 2) (F := E2)
    (E := TangentSpace (𝓡 2) (M := S2)) (hv i) (hv j)
  exact hinner.contDiff

private lemma christoffel_smooth
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (k i j : Fin 2) : ContDiff ℝ ∞ (christoffelInChart p k i j) := by
  have hg := metric_smooth p
  have hdet : ContDiff ℝ ∞ (fun y => (metricInChart p y).det) := by
    simp only [Matrix.det_fin_two]
    exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  have hadj (r c : Fin 2) : ContDiff ℝ ∞ (fun y => (metricInChart p y).adjugate r c) := by
    fin_cases r <;> fin_cases c <;> simp [Matrix.adjugate_fin_two, hg, ContDiff.neg]
  have hinv (r c : Fin 2) : ContDiff ℝ ∞ (fun y => invMetricInChart p y r c) := by
    simp only [invMetricInChart, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,
      smul_eq_mul]
    exact (hdet.inv (metric_det_ne_zero p)).mul (hadj r c)
  have hpartial (r c l : Fin 2) :
      ContDiff ℝ ∞ (fun y => partialDeriv2 (fun z => metricInChart p z r c) l y) :=
    contDiff_partialDeriv2 (hg r c) l
  unfold christoffelInChart
  simp only [Fin.sum_univ_two]
  exact contDiff_const.mul
    (((hinv k 0).mul (((hpartial j 0 i).add (hpartial i 0 j)).sub (hpartial i j 0))).add
      ((hinv k 1).mul (((hpartial j 1 i).add (hpartial i 1 j)).sub (hpartial i j 1))))

private lemma christoffel_symm (p : S2) (k i j : Fin 2) (y : E2) :
    christoffelInChart p k i j y = christoffelInChart p k j i y := by
  unfold christoffelInChart
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hswap : (fun z => metricInChart p z i j) = (fun z => metricInChart p z j i) :=
    funext (metric_symm p i j)
  rw [hswap]
  ring

private noncomputable def gammaMat (p : S2) (j : Fin 2) (y : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => christoffelInChart p a b j y

private lemma gammaMat_compat (p : S2) (j : Fin 2) (y : E2) :
    matPartial (metricInChart p) j y =
      (gammaMat p j y)ᵀ * metricInChart p y + metricInChart p y * gammaMat p j y := by
  have hlower : metricInChart p y * gammaMat p j y =
      Matrix.of fun i k => (1 / 2 : ℝ) *
        (partialDeriv2 (fun z => metricInChart p z j i) k y +
         partialDeriv2 (fun z => metricInChart p z k i) j y -
         partialDeriv2 (fun z => metricInChart p z k j) i y) := by
    have h : gammaMat p j y = (metricInChart p y)⁻¹ *
        Matrix.of fun i k => (1 / 2 : ℝ) *
          (partialDeriv2 (fun z => metricInChart p z j i) k y +
           partialDeriv2 (fun z => metricInChart p z k i) j y -
           partialDeriv2 (fun z => metricInChart p z k j) i y) := by
      ext i k
      simp only [gammaMat, Matrix.of_apply, Matrix.mul_apply, christoffelInChart,
        invMetricInChart, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [h, Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (metric_det_ne_zero p y))]
  ext i k
  have h1 := congr_fun (congr_fun hlower k) i
  have h2 := congr_fun (congr_fun hlower i) k
  simp only [matPartial, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply] at h1 h2 ⊢
  have hswap : (∑ l : Fin 2, gammaMat p j y l i * metricInChart p y l k) =
      ∑ l : Fin 2, metricInChart p y k l * gammaMat p j y l i := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [metric_symm p l k, mul_comm]
  rw [hswap, h1, h2]
  have hs1 : (fun z => metricInChart p z j k) = (fun z => metricInChart p z k j) :=
    funext (metric_symm p j k)
  have hs2 : (fun z => metricInChart p z i k) = (fun z => metricInChart p z k i) :=
    funext (metric_symm p i k)
  have hs3 : (fun z => metricInChart p z j i) = (fun z => metricInChart p z i j) :=
    funext (metric_symm p j i)
  rw [hs1, hs2, hs3]
  ring

private lemma gammaMat_unique (p : S2) (y : E2) (G : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hG_symm : ∀ a i j : Fin 2, G j a i = G i a j)
    (hG_compat : ∀ j : Fin 2,
      matPartial (metricInChart p) j y =
        (G j)ᵀ * metricInChart p y + metricInChart p y * G j) :
    ∀ j : Fin 2, G j = gammaMat p j y := by
  have hdiff : ∀ j : Fin 2,
      (G j - gammaMat p j y)ᵀ * metricInChart p y +
        metricInChart p y * (G j - gammaMat p j y) = 0 := by
    intro j
    have h1 := hG_compat j
    have h2 := gammaMat_compat p j y
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    have h3 : ((G j)ᵀ * metricInChart p y + metricInChart p y * G j) -
        ((gammaMat p j y)ᵀ * metricInChart p y + metricInChart p y * gammaMat p j y) = 0 := by
      rw [← h1, ← h2, sub_self]
    rw [← h3]
    abel
  let D : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun j => G j - gammaMat p j y
  have hD_symm : ∀ a i j : Fin 2, D j a i = D i a j := by
    intro a i j
    simp only [D, Matrix.sub_apply, gammaMat, Matrix.of_apply]
    rw [hG_symm a i j, christoffel_symm p a i j y]
  have hL : ∀ i j k : Fin 2,
      (metricInChart p y * D k) i j + (metricInChart p y * D k) j i = 0 := by
    intro i j k
    have h := congr_fun (congr_fun (hdiff k) i) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.zero_apply] at h ⊢
    have hsw : (∑ l : Fin 2, D k l i * metricInChart p y l j) =
        ∑ l : Fin 2, metricInChart p y j l * D k l i := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [metric_symm p l j, mul_comm]
    rw [← hsw]
    linarith
  have hR_symm : ∀ l i j : Fin 2, (metricInChart p y * D j) l i = (metricInChart p y * D i) l j := by
    intro l i j
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hD_symm a i j]
  have hgD_zero : ∀ j : Fin 2, metricInChart p y * D j = 0 := by
    intro j
    ext l i
    have h1 := hL l i j
    have h2 := hL j l i
    have h3 := hL i j l
    rw [hR_symm l j i] at h2
    rw [hR_symm i j l, hR_symm j i l] at h3
    simp only [Matrix.zero_apply]
    linarith
  intro j
  have hDj : D j = 0 := by
    have h := congr_arg (fun M => (metricInChart p y)⁻¹ * M) (hgD_zero j)
    rw [← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (metric_det_ne_zero p y)),
      Matrix.one_mul, Matrix.mul_zero] at h
    exact h
  exact sub_eq_zero.mp hDj

private noncomputable def riemannBlock (p : S2) (y : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  matPartial (gammaMat p 0) 1 y - matPartial (gammaMat p 1) 0 y +
    gammaMat p 1 y * gammaMat p 0 y - gammaMat p 0 y * gammaMat p 1 y

private lemma metric_mul_riemannBlock_skew
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (y : E2) :
    (metricInChart p y * riemannBlock p y)ᵀ + metricInChart p y * riemannBlock p y = 0 := by
  have hg_cd : ∀ r c, ContDiff ℝ ∞ (fun z => metricInChart p z r c) := metric_smooth p
  have hΓ_cd : ∀ j r c, ContDiff ℝ ∞ (fun z => gammaMat p j z r c) := fun j r c =>
    christoffel_smooth p r c j
  have hg_diff : ∀ r c, DifferentiableAt ℝ (fun z => metricInChart p z r c) y := fun r c =>
    (hg_cd r c).differentiable (by simp) y
  have hΓ_diff : ∀ j r c, DifferentiableAt ℝ (fun z => gammaMat p j z r c) y := fun j r c =>
    (hΓ_cd j r c).differentiable (by simp) y
  have hΓt_diff : ∀ j r c, DifferentiableAt ℝ (fun z => (gammaMat p j z)ᵀ r c) y := fun j r c =>
    hΓ_diff j c r
  have hstep : ∀ i j : Fin 2,
      matPartial (matPartial (metricInChart p) j) i y =
        (matPartial (gammaMat p j) i y + gammaMat p i y * gammaMat p j y)ᵀ * metricInChart p y +
        metricInChart p y * (matPartial (gammaMat p j) i y + gammaMat p i y * gammaMat p j y) +
        (gammaMat p j y)ᵀ * metricInChart p y * gammaMat p i y +
        (gammaMat p i y)ᵀ * metricInChart p y * gammaMat p j y := by
    intro i j
    have hfun : matPartial (metricInChart p) j = fun z =>
        (gammaMat p j z)ᵀ * metricInChart p z + metricInChart p z * gammaMat p j z :=
      funext (gammaMat_compat p j)
    rw [hfun]
    rw [matPartial_add (diffAt_matMul (hΓt_diff j) hg_diff) (diffAt_matMul hg_diff (hΓ_diff j)) i,
      matPartial_mul (hΓt_diff j) hg_diff i, matPartial_mul hg_diff (hΓ_diff j) i,
      matPartial_transpose, gammaMat_compat p i y]
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]
    abel
  have hcomm : matPartial (matPartial (metricInChart p) 0) 1 y -
      matPartial (matPartial (metricInChart p) 1) 0 y = 0 := by
    rw [matPartial_comm isOpen_univ (fun r c => (hg_cd r c).contDiffOn) (Set.mem_univ y) 1 0,
      sub_self]
  rw [hstep 1 0, hstep 0 1] at hcomm
  have hR_eq : (metricInChart p y * riemannBlock p y)ᵀ + metricInChart p y * riemannBlock p y =
      ((matPartial (gammaMat p 0) 1 y + gammaMat p 1 y * gammaMat p 0 y)ᵀ * metricInChart p y +
        metricInChart p y * (matPartial (gammaMat p 0) 1 y + gammaMat p 1 y * gammaMat p 0 y) +
        (gammaMat p 0 y)ᵀ * metricInChart p y * gammaMat p 1 y +
        (gammaMat p 1 y)ᵀ * metricInChart p y * gammaMat p 0 y) -
      ((matPartial (gammaMat p 1) 0 y + gammaMat p 0 y * gammaMat p 1 y)ᵀ * metricInChart p y +
        metricInChart p y * (matPartial (gammaMat p 1) 0 y + gammaMat p 0 y * gammaMat p 1 y) +
        (gammaMat p 1 y)ᵀ * metricInChart p y * gammaMat p 0 y +
        (gammaMat p 0 y)ᵀ * metricInChart p y * gammaMat p 1 y) := by
    rw [Matrix.transpose_mul, metric_transpose p y]
    unfold riemannBlock
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.sub_mul, Matrix.add_mul,
      Matrix.mul_sub, Matrix.mul_add]
    abel
  rw [hR_eq, hcomm]

private lemma ricci_eq_riemannBlock (p : S2) (y : E2) :
    ricciInChart p 0 0 y = riemannBlock p y 1 0 ∧
    ricciInChart p 0 1 y = riemannBlock p y 1 1 ∧
    ricciInChart p 1 0 y = -riemannBlock p y 0 0 ∧
    ricciInChart p 1 1 y = -riemannBlock p y 0 1 := by
  have hsymm_fun : ∀ a : Fin 2,
      christoffelInChart p a 1 0 = christoffelInChart p a 0 1 := fun a =>
    funext (christoffel_symm p a 1 0)
  have hsymm_pt : ∀ a : Fin 2,
      christoffelInChart p a 1 0 y = christoffelInChart p a 0 1 y := fun a =>
    christoffel_symm p a 1 0 y
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [ricciInChart, riemannBlock, matPartial, gammaMat, Matrix.of_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      hsymm_fun, hsymm_pt] <;> ring

private lemma metric_mul_riemannBlock_eq_gauss
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) :
    let y₁ := extChartAt (𝓡 2) p p
    metricInChart p y₁ * riemannBlock p y₁ =
      ((metricInChart p y₁).det * gaussCurvature p) • skew2 := by
  intro y₁
  let g := metricInChart p y₁
  let R := riemannBlock p y₁
  let c : ℝ := (g * R) 1 0
  have hskew := metric_mul_riemannBlock_skew p y₁
  have h00 : (g * R) 0 0 = 0 := by
    have h := congr_fun (congr_fun hskew 0) 0
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    linarith
  have h11 : (g * R) 1 1 = 0 := by
    have h := congr_fun (congr_fun hskew 1) 1
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    linarith
  have h01 : (g * R) 0 1 = -c := by
    have h := congr_fun (congr_fun hskew 0) 1
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    linarith
  have hgR : g * R = c • skew2 := by
    ext r c'
    fin_cases r <;> fin_cases c' <;>
      simp [h00, h01, h11, c, skew2_00, skew2_01, skew2_10, skew2_11]
  have hdet : g.det ≠ 0 := metric_det_ne_zero p y₁
  have hR_eq : R = g⁻¹ * (c • skew2) := by
    rw [← hgR, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
  have hgsym : g 1 0 = g 0 1 := metric_symm p 1 0 y₁
  have hinv_entry : ∀ r c' : Fin 2, g⁻¹ r c' = g.det⁻¹ * g.adjugate r c' := by
    intro r c'
    simp [Matrix.inv_def, Ring.inverse_eq_inv]
  have hR00 : R 0 0 = -(c / g.det) * g 0 1 := by
    rw [hR_eq]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hinv_entry, Matrix.adjugate_fin_two,
      skew2_00, skew2_10]
    field_simp [hdet]
  have hR01 : R 0 1 = -(c / g.det) * g 1 1 := by
    rw [hR_eq]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hinv_entry, Matrix.adjugate_fin_two,
      skew2_01, skew2_11]
    field_simp [hdet]
  have hR10 : R 1 0 = (c / g.det) * g 0 0 := by
    rw [hR_eq]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hinv_entry, Matrix.adjugate_fin_two,
      skew2_00, skew2_10]
    field_simp [hdet]
  have hR11 : R 1 1 = (c / g.det) * g 0 1 := by
    rw [hR_eq]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hinv_entry, Matrix.adjugate_fin_two,
      skew2_01, skew2_11, hgsym]
    field_simp [hdet]
  obtain ⟨hRic00, hRic01, hRic10, hRic11⟩ := ricci_eq_riemannBlock p y₁
  have hK : gaussCurvature p = c / g.det := by
    unfold gaussCurvature invMetricInChart
    simp only [Fin.sum_univ_two]
    change (1 / 2 : ℝ) *
      ((g⁻¹ 0 0 * ricciInChart p 0 0 y₁ + g⁻¹ 0 1 * ricciInChart p 0 1 y₁) +
       (g⁻¹ 1 0 * ricciInChart p 1 0 y₁ + g⁻¹ 1 1 * ricciInChart p 1 1 y₁)) = c / g.det
    rw [hRic00, hRic01, hRic10, hRic11]
    change (1 / 2 : ℝ) *
      ((g⁻¹ 0 0 * R 1 0 + g⁻¹ 0 1 * R 1 1) +
       (g⁻¹ 1 0 * -R 0 0 + g⁻¹ 1 1 * -R 0 1)) = c / g.det
    rw [hR00, hR01, hR10, hR11]
    have hg00 : g⁻¹ 0 0 = g.det⁻¹ * g 1 1 := by simp [hinv_entry, Matrix.adjugate_fin_two]
    have hg01 : g⁻¹ 0 1 = g.det⁻¹ * (-g 0 1) := by simp [hinv_entry, Matrix.adjugate_fin_two]
    have hg10 : g⁻¹ 1 0 = g.det⁻¹ * (-g 0 1) := by simp [hinv_entry, Matrix.adjugate_fin_two, hgsym]
    have hg11 : g⁻¹ 1 1 = g.det⁻¹ * g 0 0 := by simp [hinv_entry, Matrix.adjugate_fin_two]
    have hgdet : g.det = g 0 0 * g 1 1 - g 0 1 * g 0 1 := by simp [Matrix.det_fin_two, hgsym]
    rw [hg00, hg01, hg10, hg11]
    field_simp [hdet]
    rw [hgdet]
    ring
  rw [hgR, hK, mul_div_cancel₀ _ hdet]

/-! Section 4: Chart transition invariance of metric, B, Christoffel, Riemann, and Codazzi -/

private noncomputable def covBMat
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (q : S2) (j : Fin 2) (z : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  matPartial (endomInChart B q) j z +
    gammaMat q j z * endomInChart B q z -
    endomInChart B q z * gammaMat q j z

private lemma codazzi_eq_covBMat
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (q : S2) (k : Fin 2) (z : E2) :
    codazziInChart B q k 1 0 z = covBMat B q 1 z k 0 - covBMat B q 0 z k 1 := by
  simp only [codazziInChart, covDerivEndomInChart, covBMat, matPartial, gammaMat,
    Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [christoffel_symm q k 1 0 z, christoffel_symm q k 0 1 z,
    christoffel_symm q 0 1 0 z, christoffel_symm q 1 1 0 z]
  ring

end Metric

private def toE2 {q : S2} (v : TangentSpace (𝓡 2) q) : E2 := v
private def fromE2 (q : S2) (v : E2) : TangentSpace (𝓡 2) q := v
private def fromT (y : E2) (v : E2) : TangentSpace (𝓡 2) y := v
private def toT {y : E2} (v : TangentSpace (𝓡 2) y) : E2 := v

private lemma endom_apply_congr
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) {q₁ q₂ : S2} (hq : q₁ = q₂) (u : E2) :
    toT (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) q₁ (B q₁ (fromE2 q₁ u))) =
      toT (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) q₂ (B q₂ (fromE2 q₂ u))) := by
  subst hq; rfl

private noncomputable def transMap (p₀ p : S2) : E2 → E2 :=
  (extChartAt (𝓡 2) p) ∘ (extChartAt (𝓡 2) p₀).symm

private def transDom (p₀ p : S2) : Set E2 :=
  (extChartAt (𝓡 2) p₀).symm ⁻¹' (extChartAt (𝓡 2) p).source

private noncomputable def transJac (p₀ p : S2) (z : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => (fderiv ℝ (transMap p₀ p) z (basisVec2 b)) a

private lemma extChartAt_symm_smooth (p : S2) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (extChartAt (𝓡 2) p).symm := by
  rw [← contMDiffOn_univ, ← chart_target p]
  exact contMDiffOn_extChartAt_symm p

private lemma transDom_open (p₀ p : S2) : IsOpen (transDom p₀ p) :=
  (isOpen_extChartAt_source p).preimage (extChartAt_symm_smooth p₀).continuous

private lemma transMap_contMDiffOn (p₀ p : S2) :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ (transMap p₀ p) (transDom p₀ p) :=
  (contMDiffOn_extChartAt (I := 𝓡 2) (x := p) (n := ∞)).comp
    (extChartAt_symm_smooth p₀).contMDiffOn (fun _ hz => by
      simpa [transDom, extChartAt_source] using hz)

private lemma transMap_contDiffOn (p₀ p : S2) :
    ContDiffOn ℝ ∞ (transMap p₀ p) (transDom p₀ p) :=
  contMDiffOn_iff_contDiffOn.mp (transMap_contMDiffOn p₀ p)

private lemma transMap_diffAt (p₀ p : S2) {z : E2} (hz : z ∈ transDom p₀ p) :
    DifferentiableAt ℝ (transMap p₀ p) z :=
  ((transMap_contDiffOn p₀ p).contDiffAt ((transDom_open p₀ p).mem_nhds hz)).differentiableAt
    (by simp)

private lemma transJac_contDiffOn (p₀ p : S2) (a b : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => transJac p₀ p z a b) (transDom p₀ p) := by
  have hfd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (transMap p₀ p) z (basisVec2 b)) (transDom p₀ p) :=
    ((transMap_contDiffOn p₀ p).fderiv_of_isOpen (transDom_open p₀ p) (by simp)).clm_apply
      contDiffOn_const
  exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) a).contDiff.comp_contDiffOn hfd

private lemma transJac_diffAt (p₀ p : S2) {z : E2} (hz : z ∈ transDom p₀ p) (a b : Fin 2) :
    DifferentiableAt ℝ (fun u => transJac p₀ p u a b) z :=
  ((transJac_contDiffOn p₀ p a b).contDiffAt ((transDom_open p₀ p).mem_nhds hz)).differentiableAt
    (by simp)

private lemma transJac_deriv_symm (p₀ p : S2) {z : E2} (hz : z ∈ transDom p₀ p) (a : Fin 2) :
    matPartial (transJac p₀ p) 0 z a 1 = matPartial (transJac p₀ p) 1 z a 0 := by
  have hU := transDom_open p₀ p
  have hφa : ContDiffOn ℝ ∞ (fun u => transMap p₀ p u a) (transDom p₀ p) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) a).contDiff.comp_contDiffOn (transMap_contDiffOn p₀ p)
  have heq : ∀ u ∈ transDom p₀ p, ∀ b : Fin 2,
      transJac p₀ p u a b = partialDeriv2 (fun v => transMap p₀ p v a) b u := by
    intro u hu b
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) a).hasFDerivAt.comp u
      (transMap_diffAt p₀ p hu).hasFDerivAt
    have h1 := congr_arg (fun L => L (basisVec2 b)) hproj.fderiv
    change (fderiv ℝ (transMap p₀ p) u (basisVec2 b)) a =
      fderiv ℝ ((fun x : E2 => x a) ∘ transMap p₀ p) u (basisVec2 b)
    simpa [transJac] using h1.symm
  have h1 : partialDeriv2 (fun u => transJac p₀ p u a 1) 0 z =
      partialDeriv2 (partialDeriv2 (fun u => transMap p₀ p u a) 1) 0 z :=
    partialDeriv2_congr_on hU (fun u hu => heq u hu 1) hz 0
  have h2 : partialDeriv2 (fun u => transJac p₀ p u a 0) 1 z =
      partialDeriv2 (partialDeriv2 (fun u => transMap p₀ p u a) 0) 1 z :=
    partialDeriv2_congr_on hU (fun u hu => heq u hu 0) hz 1
  simp only [matPartial, Matrix.of_apply]
  rw [h1, h2]
  exact partialDeriv2_comm hU hφa hz 0 1

private lemma clm_basis_expansion {y : E2} {q : S2}
    (L : TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) q) (w : E2) :
    toE2 (L (fromT y w)) = ∑ i : Fin 2, w i • toE2 (L (fromT y (basisVec2 i))) := by
  have hw : fromT y w = ∑ i : Fin 2, w i • fromT y (basisVec2 i) := by
    change w = ∑ i : Fin 2, w i • basisVec2 i
    exact (basis_expansion w).symm
  have hL : L (fromT y w) = ∑ i : Fin 2, w i • L (fromT y (basisVec2 i)) := by
    rw [hw, map_sum]
    refine Finset.sum_congr rfl fun i _ => map_smul L (w i) (fromT y (basisVec2 i))
  exact hL

private lemma mfderiv_symm_eq_comp {f g : E2 → S2} {φ : E2 → E2} {z : E2}
    (heq : f =ᶠ[𝓝 z] g ∘ φ)
    (hg : MDifferentiableAt (𝓡 2) (𝓡 2) g (φ z))
    (hφ : MDifferentiableAt (𝓡 2) (𝓡 2) φ z)
    (v : E2) :
    toE2 (mfderiv (𝓡 2) (𝓡 2) f z (fromT z v)) =
      toE2 (mfderiv (𝓡 2) (𝓡 2) g (φ z) (fromT (φ z) (fderiv ℝ φ z v))) := by
  have h1 : mfderiv (𝓡 2) (𝓡 2) f z =
      (mfderiv (𝓡 2) (𝓡 2) g (φ z)).comp (mfderiv (𝓡 2) (𝓡 2) φ z) :=
    heq.mfderiv_eq.trans (mfderiv_comp z hg hφ)
  have h2 : toE2 (mfderiv (𝓡 2) (𝓡 2) f z (fromT z v)) =
      toE2 (mfderiv (𝓡 2) (𝓡 2) g (φ z) (mfderiv (𝓡 2) (𝓡 2) φ z (fromT z v))) :=
    DFunLike.congr_fun h1 (fromT z v)
  have hmf : mfderiv (𝓡 2) (𝓡 2) φ z = fderiv ℝ φ z := mfderiv_eq_fderiv
  have h3 : mfderiv (𝓡 2) (𝓡 2) φ z (fromT z v) = fromT (φ z) (fderiv ℝ φ z v) :=
    DFunLike.congr_fun hmf v
  exact h2.trans (congr_arg (fun w => toE2 (mfderiv (𝓡 2) (𝓡 2) g (φ z) w)) h3)

private lemma mfderiv_fwd_eq_comp {f g : S2 → E2} {φ : E2 → E2} {q : S2}
    (heq : f =ᶠ[𝓝 q] φ ∘ g)
    (hφ : MDifferentiableAt (𝓡 2) (𝓡 2) φ (g q))
    (hg : MDifferentiableAt (𝓡 2) (𝓡 2) g q)
    (u : TangentSpace (𝓡 2) q) :
    toT (mfderiv (𝓡 2) (𝓡 2) f q u) =
      fderiv ℝ φ (g q) (toT (mfderiv (𝓡 2) (𝓡 2) g q u)) := by
  have h1 : mfderiv (𝓡 2) (𝓡 2) f q =
      (mfderiv (𝓡 2) (𝓡 2) φ (g q)).comp (mfderiv (𝓡 2) (𝓡 2) g q) :=
    heq.mfderiv_eq.trans (mfderiv_comp q hφ hg)
  have h2 : toT (mfderiv (𝓡 2) (𝓡 2) f q u) =
      toT (mfderiv (𝓡 2) (𝓡 2) φ (g q) (mfderiv (𝓡 2) (𝓡 2) g q u)) :=
    DFunLike.congr_fun h1 u
  have h3 : mfderiv (𝓡 2) (𝓡 2) φ (g q) = fderiv ℝ φ (g q) := mfderiv_eq_fderiv
  exact h2.trans (DFunLike.congr_fun h3 _)

private lemma trans_mfderiv_symm_apply (p₀ p : S2) {z : E2} (hz : z ∈ transDom p₀ p) (v : E2) :
    toE2 (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p₀).symm z (fromT z v)) =
      toE2 (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm (transMap p₀ p z)
        (fromT (transMap p₀ p z) (fderiv ℝ (transMap p₀ p) z v))) := by
  have heq : (extChartAt (𝓡 2) p₀).symm =ᶠ[𝓝 z] (extChartAt (𝓡 2) p).symm ∘ transMap p₀ p :=
    Filter.eventuallyEq_of_mem ((transDom_open p₀ p).mem_nhds hz) fun u hu =>
      ((extChartAt (𝓡 2) p).left_inv hu).symm
  have hmd1 : MDifferentiableAt (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm (transMap p₀ p z) :=
    (extChartAt_symm_smooth p (transMap p₀ p z)).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt (𝓡 2) (𝓡 2) (transMap p₀ p) z :=
    ((transMap_contMDiffOn p₀ p).contMDiffAt
      ((transDom_open p₀ p).mem_nhds hz)).mdifferentiableAt (by simp)
  exact mfderiv_symm_eq_comp heq hmd1 hmd2 v

private lemma trans_mfderiv_fwd_apply (p₀ p : S2) {z : E2} (hz : z ∈ transDom p₀ p)
    (u : TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p₀).symm z)) :
    toT (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p₀).symm z) u) =
      fderiv ℝ (transMap p₀ p) z
        (toT (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p₀) ((extChartAt (𝓡 2) p₀).symm z) u)) := by
  let e₀ := extChartAt (𝓡 2) p₀
  let e₁ := extChartAt (𝓡 2) p
  let q := e₀.symm z
  have hq_mem : q ∈ e₀.source ∩ e₁.source := ⟨chart_map_target p₀ z, hz⟩
  have hopen : IsOpen (e₀.source ∩ e₁.source) :=
    (isOpen_extChartAt_source p₀).inter (isOpen_extChartAt_source p)
  have heq : e₁ =ᶠ[𝓝 q] transMap p₀ p ∘ e₀ :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hq_mem) fun r hr => by
      show e₁ r = e₁ (e₀.symm (e₀ r))
      rw [e₀.left_inv hr.1]
  have he₀q : e₀ q = z := chart_right_inv p₀ z
  have hmd1 : MDifferentiableAt (𝓡 2) (𝓡 2) (transMap p₀ p) (e₀ q) := by
    rw [he₀q]
    exact ((transMap_contMDiffOn p₀ p).contMDiffAt
      ((transDom_open p₀ p).mem_nhds hz)).mdifferentiableAt (by simp)
  have hmem_chart : (chartAt E2 p₀).source ∈ 𝓝 q := by
    have h := (isOpen_extChartAt_source p₀).mem_nhds hq_mem.1
    simpa [extChartAt_source] using h
  have hmd2 : MDifferentiableAt (𝓡 2) (𝓡 2) e₀ q :=
    ((contMDiffOn_extChartAt (I := 𝓡 2) (x := p₀) (n := ∞)).contMDiffAt
      hmem_chart).mdifferentiableAt (by simp)
  have h := mfderiv_fwd_eq_comp heq hmd1 hmd2 u
  rwa [he₀q] at h

private lemma trans_endom
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p₀ p : S2) {z : E2} (hz : z ∈ transDom p₀ p) :
    transJac p₀ p z * endomInChart B p₀ z =
      endomInChart B p (transMap p₀ p z) * transJac p₀ p z := by
  let e₀ := extChartAt (𝓡 2) p₀
  let e₁ := extChartAt (𝓡 2) p
  let y₁ := transMap p₀ p z
  let q₀ := e₀.symm z
  let q₁ := e₁.symm y₁
  have hpt : q₁ = q₀ := e₁.left_inv hz
  ext a j
  simp only [Matrix.mul_apply, endomInChart, Matrix.of_apply, transJac]
  have hlhs : (∑ k : Fin 2, (fderiv ℝ (transMap p₀ p) z (basisVec2 k) a) *
      (toT (mfderiv (𝓡 2) (𝓡 2) e₀ q₀
        (B q₀ (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j))))) k)) =
      (toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₀
        (B q₀ (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j))))) a) := by
    let v : E2 := toT (mfderiv (𝓡 2) (𝓡 2) e₀ q₀
      (B q₀ (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j)))))
    have hfwd := trans_mfderiv_fwd_apply p₀ p hz
      (B q₀ (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j))))
    rw [hfwd]
    change (∑ k : Fin 2, fderiv ℝ (transMap p₀ p) z (basisVec2 k) a * v k) =
      (fderiv ℝ (transMap p₀ p) z v) a
    conv_rhs => rw [← basis_expansion v]
    rw [map_sum]
    simp only [Fin.sum_univ_two, PiLp.add_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
    ring
  have hrhs : (∑ b : Fin 2,
      (toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₁
        (B q₁ (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 b))))) a) *
      (fderiv ℝ (transMap p₀ p) z (basisVec2 j) b)) =
      (toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₀
        (B q₀ (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j))))) a) := by
    let w : E2 := fderiv ℝ (transMap p₀ p) z (basisVec2 j)
    let vb : Fin 2 → E2 := fun b => toE2 (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 b)))
    have harg : toE2 (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j))) =
        ∑ b : Fin 2, w b • vb b := by
      rw [trans_mfderiv_symm_apply p₀ p hz (basisVec2 j)]
      exact clm_basis_expansion (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁) w
    have harg' : mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j)) =
        ∑ b : Fin 2, w b • fromE2 q₀ (vb b) := harg
    have hterm : ∀ b : Fin 2,
        toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₁ (B q₁ (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 b))))) =
        toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₀ (B q₀ (fromE2 q₀ (vb b)))) := fun b =>
      endom_apply_congr B p hpt (vb b)
    have hterm_a : ∀ b : Fin 2,
        toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₁ (B q₁ (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 b))))) a =
        toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₀ (B q₀ (fromE2 q₀ (vb b)))) a := fun b =>
      congr_arg (fun v : E2 => v a) (hterm b)
    simp_rw [hterm_a]
    rw [harg', map_sum, map_sum]
    have hsum_toT : ∀ (f : Fin 2 → TangentSpace (𝓡 2) (e₁ q₀)),
        toT (∑ b : Fin 2, f b) = ∑ b : Fin 2, toT (f b) := fun _ => rfl
    rw [hsum_toT]
    simp only [Fin.sum_univ_two, PiLp.add_apply, map_smul]
    change (toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₀ (B q₀ (fromE2 q₀ (vb 0)))) a) * w 0 +
        (toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₀ (B q₀ (fromE2 q₀ (vb 1)))) a) * w 1 =
      w 0 * (toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₀ (B q₀ (fromE2 q₀ (vb 0)))) a) +
        w 1 * (toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₀ (B q₀ (fromE2 q₀ (vb 1)))) a)
    ring
  exact hlhs.trans hrhs.symm

section Metric2

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]

private lemma inner_tangent_congr {q₁ q₂ : S2} (hq : q₁ = q₂) (u v : E2) :
    @inner ℝ (TangentSpace (𝓡 2) q₁) _ (fromE2 q₁ u) (fromE2 q₁ v) =
      @inner ℝ (TangentSpace (𝓡 2) q₂) _ (fromE2 q₂ u) (fromE2 q₂ v) := by
  subst hq; rfl

private noncomputable def pullbackGamma (p₀ p : S2) (j : Fin 2) (z : E2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ a : Fin 2, transJac p₀ p z a j • gammaMat p a (transMap p₀ p z)

private lemma trans_metric (p₀ p : S2) {z : E2} (hz : z ∈ transDom p₀ p) :
    metricInChart p₀ z =
      (transJac p₀ p z)ᵀ * metricInChart p (transMap p₀ p z) * transJac p₀ p z := by
  let e₀ := extChartAt (𝓡 2) p₀
  let e₁ := extChartAt (𝓡 2) p
  let y₁ := transMap p₀ p z
  let q₀ := e₀.symm z
  let q₁ := e₁.symm y₁
  have hpt : q₀ = q₁ := (e₁.left_inv hz).symm
  have hvec : ∀ k : Fin 2, toE2 (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 k))) =
      ∑ a : Fin 2, transJac p₀ p z a k •
        toE2 (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 a))) := by
    intro k
    rw [trans_mfderiv_symm_apply p₀ p hz (basisVec2 k)]
    exact clm_basis_expansion (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁)
      (fderiv ℝ (transMap p₀ p) z (basisVec2 k))
  ext i j
  simp only [metricInChart, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hstep0 :
      @inner ℝ (TangentSpace (𝓡 2) q₀) _
        (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 i)))
        (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j))) =
      @inner ℝ (TangentSpace (𝓡 2) q₁) _
        (fromE2 q₁ (toE2 (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 i)))))
        (fromE2 q₁ (toE2 (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j))))) :=
    inner_tangent_congr hpt
      (toE2 (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 i))))
      (toE2 (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j))))
  have hstep1 :
      @inner ℝ (TangentSpace (𝓡 2) q₁) _
        (fromE2 q₁ (toE2 (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 i)))))
        (fromE2 q₁ (toE2 (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j))))) =
      @inner ℝ (TangentSpace (𝓡 2) q₁) _
        (∑ a : Fin 2, transJac p₀ p z a i •
          mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 a)))
        (∑ b : Fin 2, transJac p₀ p z b j •
          mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 b))) := by
    rw [hvec i, hvec j]
    rfl
  refine (hstep0.trans hstep1).trans ?_
  rw [sum_inner]
  have h1 : ∀ a : Fin 2,
      @inner ℝ (TangentSpace (𝓡 2) q₁) _
        (transJac p₀ p z a i • mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 a)))
        (∑ b : Fin 2, transJac p₀ p z b j •
          mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 b))) =
      ∑ b : Fin 2, transJac p₀ p z a i *
        @inner ℝ (TangentSpace (𝓡 2) q₁) _
          (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 a)))
          (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 b))) *
        transJac p₀ p z b j := by
    intro a
    rw [inner_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  rfl

private lemma transJac_det_ne_zero (p₀ p : S2) {z : E2} (hz : z ∈ transDom p₀ p) :
    (transJac p₀ p z).det ≠ 0 := by
  intro h0
  have hdet := congr_arg Matrix.det (trans_metric p₀ p hz)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0] at hdet
  simp only [zero_mul, mul_zero] at hdet
  exact metric_det_ne_zero p₀ z hdet

private lemma trans_gauge
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p₀ p : S2) {z : E2} (hz : z ∈ transDom p₀ p) (j : Fin 2) :
    transJac p₀ p z * gammaMat p₀ j z =
      matPartial (transJac p₀ p) j z + pullbackGamma p₀ p j z * transJac p₀ p z := by
  let J := transJac p₀ p
  let A := pullbackGamma p₀ p
  let φ := transMap p₀ p
  let G : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k =>
    (J z)⁻¹ * (matPartial J k z + A k z * J z)
  have hJG : ∀ k : Fin 2, J z * G k = matPartial J k z + A k z * J z := fun k => by
    dsimp only [G]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _
      (isUnit_iff_ne_zero.mpr (transJac_det_ne_zero p₀ p hz))]
  have hG_symm : ∀ a i k : Fin 2, G k a i = G i a k := by
    have hnum : ∀ c i k : Fin 2,
        (matPartial J k z + A k z * J z) c i = (matPartial J i z + A i z * J z) c k := by
      intro c i k
      have hd : matPartial J k z c i = matPartial J i z c k := by
        fin_cases i <;> fin_cases k
        · rfl
        · exact (transJac_deriv_symm p₀ p hz c).symm
        · exact transJac_deriv_symm p₀ p hz c
        · rfl
      have hAJ : (A k z * J z) c i = (A i z * J z) c k := by
        simp only [A, J, pullbackGamma, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, gammaMat, Matrix.of_apply]
        rw [christoffel_symm p c 1 0 (transMap p₀ p z)]
        ring
      simp only [Matrix.add_apply]
      rw [hd, hAJ]
    intro a i k
    simp only [G, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hnum c i k]
  have hG_compat : ∀ k : Fin 2,
      matPartial (metricInChart p₀) k z =
        (G k)ᵀ * metricInChart p₀ z + metricInChart p₀ z * G k := by
    intro k
    have hJ_d : ∀ r c, DifferentiableAt ℝ (fun u => J u r c) z := transJac_diffAt p₀ p hz
    have hJt_d : ∀ r c, DifferentiableAt ℝ (fun u => (J u)ᵀ r c) z := fun r c => hJ_d c r
    have hg_p_d : ∀ r c, DifferentiableAt ℝ (fun w => metricInChart p w r c) (φ z) :=
      fun r c => (metric_smooth p r c).differentiable (by simp) (φ z)
    have hgφ_d : ∀ r c, DifferentiableAt ℝ (fun u => metricInChart p (φ u) r c) z :=
      fun r c => (hg_p_d r c).comp z (transMap_diffAt p₀ p hz)
    have hdg : matPartial (metricInChart p₀) k z =
        matPartial (fun u => (J u)ᵀ * metricInChart p (φ u) * J u) k z :=
      matPartial_congr_on (transDom_open p₀ p) (fun u hu => trans_metric p₀ p hu) hz k
    rw [hdg,
      matPartial_mul (diffAt_matMul hJt_d hgφ_d) hJ_d k,
      matPartial_mul hJt_d hgφ_d k,
      matPartial_transpose,
      matPartial_comp hg_p_d (transMap_diffAt p₀ p hz) k]
    have hsum_compat : (∑ a : Fin 2, (fderiv ℝ φ z (basisVec2 k) a) •
          matPartial (metricInChart p) a (φ z)) =
        (A k z)ᵀ * metricInChart p (φ z) + metricInChart p (φ z) * A k z := by
      simp only [A, pullbackGamma, gammaMat_compat p, Fin.sum_univ_two, Matrix.transpose_add,
        Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, smul_add]
      have hJ0 : fderiv ℝ φ z (basisVec2 k) 0 = J z 0 k := rfl
      have hJ1 : fderiv ℝ φ z (basisVec2 k) 1 = J z 1 k := rfl
      rw [hJ0, hJ1]
      abel
    rw [hsum_compat, trans_metric p₀ p hz]
    have hmul_eq : (G k)ᵀ * ((J z)ᵀ * metricInChart p (φ z) * J z) +
        ((J z)ᵀ * metricInChart p (φ z) * J z) * G k =
        (J z * G k)ᵀ * metricInChart p (φ z) * J z +
        (J z)ᵀ * metricInChart p (φ z) * (J z * G k) := by
      rw [Matrix.transpose_mul (J z) (G k)]
      simp only [Matrix.mul_assoc]
    rw [hmul_eq, hJG k, Matrix.transpose_add, Matrix.transpose_mul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  have huniq := gammaMat_unique p₀ z G hG_symm hG_compat
  rw [← huniq j, hJG j]

private lemma trans_curv
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p₀ : S2) (y : E2) :
    let p := (extChartAt (𝓡 2) p₀).symm y
    metricInChart p₀ y * riemannBlock p₀ y =
      ((metricInChart p₀ y).det * gaussCurvature p) • skew2 := by
  let p : S2 := (extChartAt (𝓡 2) p₀).symm y
  let y₁ : E2 := extChartAt (𝓡 2) p p
  let J := transJac p₀ p
  let A := pullbackGamma p₀ p
  let φ := transMap p₀ p
  have hy_U : y ∈ transDom p₀ p := mem_extChartAt_source p
  have hU_open : IsOpen (transDom p₀ p) := transDom_open p₀ p
  have hφ_y : φ y = y₁ := rfl
  have hφ_d : DifferentiableAt ℝ φ y := transMap_diffAt p₀ p hy_U
  have hJ_d : ∀ r c, DifferentiableAt ℝ (fun u => J u r c) y := transJac_diffAt p₀ p hy_U
  have hΓ₀_d : ∀ j r c, DifferentiableAt ℝ (fun u => gammaMat p₀ j u r c) y :=
    fun j r c => (christoffel_smooth p₀ r c j).differentiable (by simp) y
  have hΓ₁_d : ∀ j r c, DifferentiableAt ℝ (fun w => gammaMat p j w r c) (φ y) :=
    fun j r c => (christoffel_smooth p r c j).differentiable (by simp) (φ y)
  have hA_d : ∀ j r c, DifferentiableAt ℝ (fun u => A j u r c) y := by
    intro j r c
    simp only [A, pullbackGamma, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    exact ((hJ_d 0 j).mul ((hΓ₁_d 0 r c).comp y hφ_d)).add
      ((hJ_d 1 j).mul ((hΓ₁_d 1 r c).comp y hφ_d))
  have hd_gauge : ∀ i j : Fin 2,
      matPartial J i y * gammaMat p₀ j y + J y * matPartial (gammaMat p₀ j) i y =
        matPartial (matPartial J j) i y +
        matPartial (A j) i y * J y + A j y * matPartial J i y := by
    intro i j
    have h1 : matPartial (fun z => J z * gammaMat p₀ j z) i y =
        matPartial (fun z => matPartial J j z + A j z * J z) i y :=
      matPartial_congr_on hU_open (fun z hz => trans_gauge p₀ p hz j) hy_U i
    have hmatJ_d : ∀ r c, DifferentiableAt ℝ (fun z => matPartial J j z r c) y := fun r c =>
      ((contDiffOn_partialDeriv2 hU_open (transJac_contDiffOn p₀ p r c) j).contDiffAt
        (hU_open.mem_nhds hy_U)).differentiableAt (by simp)
    rw [matPartial_mul hJ_d (hΓ₀_d j) i,
      matPartial_add hmatJ_d (diffAt_matMul (hA_d j) hJ_d) i,
      matPartial_mul (hA_d j) hJ_d i] at h1
    rw [← add_assoc] at h1
    exact h1
  have hJ0 : matPartial J 0 y = J y * gammaMat p₀ 0 y - A 0 y * J y :=
    eq_sub_of_add_eq (trans_gauge p₀ p hy_U 0).symm
  have hJ1 : matPartial J 1 y = J y * gammaMat p₀ 1 y - A 1 y * J y :=
    eq_sub_of_add_eq (trans_gauge p₀ p hy_U 1).symm
  have hcommJ : matPartial (matPartial J 0) 1 y = matPartial (matPartial J 1) 0 y :=
    matPartial_comm hU_open (transJac_contDiffOn p₀ p) hy_U 1 0
  have hJR_A : J y * riemannBlock p₀ y =
      (matPartial (A 0) 1 y - matPartial (A 1) 0 y + A 1 y * A 0 y - A 0 y * A 1 y) * J y := by
    have hsub : (matPartial J 1 y * gammaMat p₀ 0 y + J y * matPartial (gammaMat p₀ 0) 1 y) -
        (matPartial J 0 y * gammaMat p₀ 1 y + J y * matPartial (gammaMat p₀ 1) 0 y) =
        (matPartial (matPartial J 0) 1 y + matPartial (A 0) 1 y * J y + A 0 y * matPartial J 1 y) -
        (matPartial (matPartial J 1) 0 y + matPartial (A 1) 0 y * J y + A 1 y * matPartial J 0 y) := by
      rw [hd_gauge 1 0, hd_gauge 0 1]
    rw [hcommJ] at hsub
    have hlhs_simp : (matPartial J 1 y * gammaMat p₀ 0 y + J y * matPartial (gammaMat p₀ 0) 1 y) -
        (matPartial J 0 y * gammaMat p₀ 1 y + J y * matPartial (gammaMat p₀ 1) 0 y) =
        J y * riemannBlock p₀ y - A 1 y * (J y * gammaMat p₀ 0 y) +
          A 0 y * (J y * gammaMat p₀ 1 y) := by
      rw [hJ1, hJ0]
      unfold riemannBlock
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc]
      abel
    rw [hlhs_simp, trans_gauge p₀ p hy_U 0, trans_gauge p₀ p hy_U 1] at hsub
    have h2 : (J y * riemannBlock p₀ y - A 1 y * (matPartial J 0 y + A 0 y * J y) +
        A 0 y * (matPartial J 1 y + A 1 y * J y)) -
        ((matPartial (matPartial J 1) 0 y + matPartial (A 0) 1 y * J y + A 0 y * matPartial J 1 y) -
        (matPartial (matPartial J 1) 0 y + matPartial (A 1) 0 y * J y + A 1 y * matPartial J 0 y)) = 0 :=
      sub_eq_zero.mpr hsub
    apply sub_eq_zero.mp
    rw [← h2]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  have hA_curv : matPartial (A 0) 1 y - matPartial (A 1) 0 y + A 1 y * A 0 y - A 0 y * A 1 y =
      (J y).det • riemannBlock p y₁ := by
    have hdA : ∀ i j : Fin 2, matPartial (A j) i y =
        matPartial J i y 0 j • gammaMat p 0 y₁ +
        J y 0 j • (J y 0 i • matPartial (gammaMat p 0) 0 y₁ +
          J y 1 i • matPartial (gammaMat p 0) 1 y₁) +
        (matPartial J i y 1 j • gammaMat p 1 y₁ +
        J y 1 j • (J y 0 i • matPartial (gammaMat p 1) 0 y₁ +
          J y 1 i • matPartial (gammaMat p 1) 1 y₁)) := by
      intro i j
      have hΓφ : ∀ a : Fin 2, ∀ r c, DifferentiableAt ℝ (fun u => gammaMat p a (φ u) r c) y :=
        fun a r c => (hΓ₁_d a r c).comp y hφ_d
      have hterm : ∀ a : Fin 2, ∀ r c,
          DifferentiableAt ℝ (fun u => (J u a j • gammaMat p a (φ u)) r c) y :=
        fun a r c => (hJ_d a j).mul (hΓφ a r c)
      have hfun : A j = fun u => J u 0 j • gammaMat p 0 (φ u) + J u 1 j • gammaMat p 1 (φ u) := by
        ext u r c; simp [A, J, φ, pullbackGamma, Fin.sum_univ_two]
      rw [hfun, matPartial_add (hterm 0) (hterm 1) i,
        matPartial_smul (hJ_d 0 j) (hΓφ 0) i,
        matPartial_smul (hJ_d 1 j) (hΓφ 1) i,
        matPartial_comp (hΓ₁_d 0) hφ_d i,
        matPartial_comp (hΓ₁_d 1) hφ_d i]
      simp only [Fin.sum_univ_two, hφ_y]
      rfl
    rw [hdA 1 0, hdA 0 1]
    have hsym0 : matPartial J 1 y 0 0 = matPartial J 0 y 0 1 := (transJac_deriv_symm p₀ p hy_U 0).symm
    have hsym1 : matPartial J 1 y 1 0 = matPartial J 0 y 1 1 := (transJac_deriv_symm p₀ p hy_U 1).symm
    have hφ_eq : transMap p₀ p y = y₁ := rfl
    have hJ_eq : transJac p₀ p y = J y := rfl
    ext r c
    simp only [riemannBlock, A, pullbackGamma, hφ_eq, hJ_eq, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.det_fin_two,
      Fin.sum_univ_two, hsym0, hsym1]
    ring
  have hJR : J y * riemannBlock p₀ y = (J y).det • (riemannBlock p y₁ * J y) := by
    rw [hJR_A, hA_curv, Matrix.smul_mul]
  calc metricInChart p₀ y * riemannBlock p₀ y
      = (J y)ᵀ * metricInChart p y₁ * (J y * riemannBlock p₀ y) := by
          rw [trans_metric p₀ p hy_U, Matrix.mul_assoc]
          rfl
    _ = (J y).det • ((J y)ᵀ * (metricInChart p y₁ * riemannBlock p y₁) * J y) := by
          rw [hJR, Matrix.mul_smul]
          congr 1
          simp only [Matrix.mul_assoc]
    _ = (J y).det • ((J y)ᵀ * (((metricInChart p y₁).det * gaussCurvature p) • skew2) * J y) := by
          rw [metric_mul_riemannBlock_eq_gauss p]
    _ = ((J y).det * ((metricInChart p y₁).det * gaussCurvature p)) •
          ((J y)ᵀ * skew2 * J y) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    _ = ((J y).det * ((metricInChart p y₁).det * gaussCurvature p) * (J y).det) • skew2 := by
          rw [transpose_mul_skew2_mul, smul_smul]
    _ = ((metricInChart p₀ y).det * gaussCurvature p) • skew2 := by
          have hdet : (metricInChart p₀ y).det =
              (J y).det * (metricInChart p y₁).det * (J y).det := by
            rw [trans_metric p₀ p hy_U, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
            rfl
          rw [hdet]
          congr 1; ring

private lemma trans_det_and_codazzi
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (hB : IsIntrinsicShapeOperator B) (p₀ : S2) (y : E2) :
    (endomInChart B p₀ y).det = gaussCurvature ((extChartAt (𝓡 2) p₀).symm y) ∧
    (∀ k : Fin 2, codazziInChart B p₀ k 1 0 y = 0) := by
  let p : S2 := (extChartAt (𝓡 2) p₀).symm y
  let y₁ : E2 := extChartAt (𝓡 2) p p
  let J := transJac p₀ p
  let A := pullbackGamma p₀ p
  let φ := transMap p₀ p
  have hy_U : y ∈ transDom p₀ p := mem_extChartAt_source p
  have hU_open : IsOpen (transDom p₀ p) := transDom_open p₀ p
  have hφ_y : φ y = y₁ := rfl
  have hφ_d : DifferentiableAt ℝ φ y := transMap_diffAt p₀ p hy_U
  have hJ_d : ∀ r c, DifferentiableAt ℝ (fun u => J u r c) y := transJac_diffAt p₀ p hy_U
  have hdetB_y : (endomInChart B p₀ y).det = gaussCurvature p := by
    have h1 := congr_arg Matrix.det (trans_endom B p₀ p hy_U)
    rw [Matrix.det_mul, Matrix.det_mul] at h1
    have h2 : (endomInChart B p₀ y).det = (endomInChart B p y₁).det :=
      mul_left_cancel₀ (transJac_det_ne_zero p₀ p hy_U) (h1.trans (mul_comm _ _))
    exact h2.trans (hB.2.2.2.1 p)
  have hB₀_d : ∀ r c, DifferentiableAt ℝ (fun u => endomInChart B p₀ u r c) y := by
    intro r c
    have hcd : ContDiff ℝ 2 (fun u => endomInChart B p₀ u r c) := by
      rw [← contDiffOn_univ, ← chart_target p₀]
      exact hB.1 p₀ r c
    exact hcd.differentiable (by simp) y
  have hB₁_d : ∀ r c, DifferentiableAt ℝ (fun u => endomInChart B p u r c) (φ y) := by
    intro r c
    have hcd : ContDiff ℝ 2 (fun u => endomInChart B p u r c) := by
      rw [← contDiffOn_univ, ← chart_target p]
      exact hB.1 p r c
    exact hcd.differentiable (by simp) (φ y)
  have hcov_trans : ∀ j : Fin 2,
      J y * covBMat B p₀ j y = (∑ a : Fin 2, J y a j • covBMat B p a y₁) * J y := by
    intro j
    have hBφ_d : ∀ r c, DifferentiableAt ℝ (fun z => endomInChart B p (φ z) r c) y :=
      fun r c => (hB₁_d r c).comp y hφ_d
    have h1 : matPartial (fun z => J z * endomInChart B p₀ z) j y =
        matPartial (fun z => endomInChart B p (φ z) * J z) j y :=
      matPartial_congr_on hU_open (fun z hz => trans_endom B p₀ p hz) hy_U j
    rw [matPartial_mul hJ_d hB₀_d j, matPartial_mul hBφ_d hJ_d j,
      matPartial_comp hB₁_d hφ_d j, hφ_y] at h1
    have hJj : matPartial J j y = J y * gammaMat p₀ j y - A j y * J y :=
      eq_sub_of_add_eq (trans_gauge p₀ p hy_U j).symm
    have hBJ : endomInChart B p y₁ * J y = J y * endomInChart B p₀ y :=
      (trans_endom B p₀ p hy_U).symm
    rw [hJj] at h1
    have hsum_eq : (∑ a : Fin 2, J y a j • covBMat B p a y₁) * J y =
        (∑ a : Fin 2, (fderiv ℝ φ y (basisVec2 j) a) • matPartial (endomInChart B p) a y₁) * J y +
          A j y * (J y * endomInChart B p₀ y) - endomInChart B p y₁ * (A j y * J y) := by
      have hAj : A j y = J y 0 j • gammaMat p 0 y₁ + J y 1 j • gammaMat p 1 y₁ := by
        change ∑ a : Fin 2, J y a j • gammaMat p a y₁ = _
        rw [Fin.sum_univ_two]
      have hJ0 : fderiv ℝ φ y (basisVec2 j) 0 = J y 0 j := rfl
      have hJ1 : fderiv ℝ φ y (basisVec2 j) 1 = J y 1 j := rfl
      rw [hAj]
      simp only [covBMat, Fin.sum_univ_two, hJ0, hJ1, smul_sub, smul_add,
        Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add,
        Matrix.mul_assoc, hBJ]
      abel
    rw [hsum_eq]
    unfold covBMat
    have h3 : ((J y * gammaMat p₀ j y - A j y * J y) * endomInChart B p₀ y +
        J y * matPartial (endomInChart B p₀) j y) -
      ((∑ a : Fin 2, (fderiv ℝ φ y (basisVec2 j) a) • matPartial (endomInChart B p) a y₁) * J y +
        endomInChart B p y₁ * (J y * gammaMat p₀ j y - A j y * J y)) = 0 :=
      sub_eq_zero.mpr h1
    have hBJ_G : endomInChart B p y₁ * (J y * gammaMat p₀ j y) =
        J y * (endomInChart B p₀ y * gammaMat p₀ j y) := by
      rw [← Matrix.mul_assoc, hBJ, Matrix.mul_assoc]
    apply sub_eq_zero.mp
    rw [← h3]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc, hBJ_G]
    abel
  have hJcod : ∀ c : Fin 2,
      J y c 0 * codazziInChart B p₀ 0 1 0 y + J y c 1 * codazziInChart B p₀ 1 1 0 y = 0 := by
    intro c
    have h1 := congr_fun (congr_fun (hcov_trans 1) c) 0
    have h0 := congr_fun (congr_fun (hcov_trans 0) c) 1
    have hcod_p : codazziInChart B p c 1 0 y₁ = 0 := hB.2.2.2.2 p c 1 0
    rw [codazzi_eq_covBMat] at hcod_p
    rw [codazzi_eq_covBMat, codazzi_eq_covBMat]
    have hsub : (J y * covBMat B p₀ 1 y) c 0 - (J y * covBMat B p₀ 0 y) c 1 =
        ((∑ a : Fin 2, J y a 1 • covBMat B p a y₁) * J y) c 0 -
        ((∑ a : Fin 2, J y a 0 • covBMat B p a y₁) * J y) c 1 := by
      rw [h1, h0]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] at hsub
    have hfac : J y c 0 * (covBMat B p₀ 1 y 0 0 - covBMat B p₀ 0 y 0 1) +
        J y c 1 * (covBMat B p₀ 1 y 1 0 - covBMat B p₀ 0 y 1 1) =
        (J y 0 0 * J y 1 1 - J y 0 1 * J y 1 0) *
          (covBMat B p 1 y₁ c 0 - covBMat B p 0 y₁ c 1) := by
      linear_combination hsub
    rw [hfac, hcod_p, mul_zero]
  have hdetJ : J y 0 0 * J y 1 1 - J y 0 1 * J y 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using transJac_det_ne_zero p₀ p hy_U
  have hc0 := hJcod 0
  have hc1 := hJcod 1
  refine ⟨hdetB_y, fun k => ?_⟩
  fin_cases k
  · have hmul : (J y 0 0 * J y 1 1 - J y 0 1 * J y 1 0) * codazziInChart B p₀ 0 1 0 y = 0 := by
      linear_combination J y 1 1 * hc0 - J y 0 1 * hc1
    exact (mul_eq_zero.mp hmul).resolve_left hdetJ
  · have hmul : (J y 0 0 * J y 1 1 - J y 0 1 * J y 1 0) * codazziInChart B p₀ 1 1 0 y = 0 := by
      linear_combination -J y 1 0 * hc0 + J y 0 0 * hc1
    exact (mul_eq_zero.mp hmul).resolve_left hdetJ

end Metric2

end OMA.P_mo_283568_R1_H2_R1_H1_R1_H1_R1_H2

open OMA.S_mo_283568 OMA.P_mo_283568_R1_H2_R1_H1_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_mo_283568_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro _ _ B hB p₀ y
  dsimp only
  have hCurv := trans_curv p₀ y
  obtain ⟨hdetB, hCod⟩ := trans_det_and_codazzi B hB p₀ y
  let g := metricInChart p₀ y
  let Bm := endomInChart B p₀ y
  let sff : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun z => metricInChart p₀ z * endomInChart B p₀ z
  have hg_diff : ∀ r c, DifferentiableAt ℝ (fun z => metricInChart p₀ z r c) y := fun r c =>
    (metric_smooth p₀ r c).differentiable (by simp) y
  have hB_diff : ∀ r c, DifferentiableAt ℝ (fun z => endomInChart B p₀ z r c) y := by
    intro r c
    have hcd : ContDiff ℝ 2 (fun z => endomInChart B p₀ z r c) := by
      rw [← contDiffOn_univ, ← chart_target p₀]
      exact hB.1 p₀ r c
    exact hcd.differentiable (by simp) y
  have hsff_diff : ∀ r c, DifferentiableAt ℝ (fun z => sff z r c) y :=
    diffAt_matMul hg_diff hB_diff
  let Bblock : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun r c => Bm r 0 * sff y c 1 - Bm r 1 * sff y c 0
  have hBblock_eq : g * Bblock = -((g.det * Bm.det) • skew2) := by
    have hs00 : skew2 0 0 = 0 := rfl
    have hs01 : skew2 0 1 = -1 := rfl
    have hs10 : skew2 1 0 = 1 := rfl
    have hs11 : skew2 1 1 = 0 := rfl
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Bblock, sff, g, Bm, hs00, hs01, hs10, hs11, Matrix.mul_apply, Matrix.det_fin_two,
        Fin.sum_univ_two] <;> ring
  have hTopLeft : riemannBlock p₀ y + Bblock = 0 := by
    have hmul : g * (riemannBlock p₀ y + Bblock) = 0 := by
      rw [Matrix.mul_add, hCurv, hBblock_eq, ← hdetB]
      abel
    have h := congr_arg (fun M => g⁻¹ * M) hmul
    rw [← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (metric_det_ne_zero p₀ y)),
      Matrix.one_mul, Matrix.mul_zero] at h
    exact h
  have hBotLeft : ∀ c : Fin 2,
      partialDeriv2 (fun z => -sff z c 0) 1 y - partialDeriv2 (fun z => -sff z c 1) 0 y +
        (-sff y 0 1 * christoffelInChart p₀ 0 c 0 y + -sff y 1 1 * christoffelInChart p₀ 1 c 0 y) -
        (-sff y 0 0 * christoffelInChart p₀ 0 c 1 y + -sff y 1 0 * christoffelInChart p₀ 1 c 1 y) = 0 := by
    intro c
    rw [partialDeriv2_neg (hsff_diff c 0) 1, partialDeriv2_neg (hsff_diff c 1) 0]
    have hd0 : partialDeriv2 (fun z => sff z c 0) 1 y =
        (matPartial (metricInChart p₀) 1 y * Bm + g * matPartial (endomInChart B p₀) 1 y) c 0 := by
      have h := congr_fun (congr_fun (matPartial_mul hg_diff hB_diff 1) c) 0
      simpa [matPartial, sff, g, Bm] using h
    have hd1 : partialDeriv2 (fun z => sff z c 1) 0 y =
        (matPartial (metricInChart p₀) 0 y * Bm + g * matPartial (endomInChart B p₀) 0 y) c 1 := by
      have h := congr_fun (congr_fun (matPartial_mul hg_diff hB_diff 0) c) 1
      simpa [matPartial, sff, g, Bm] using h
    rw [hd0, hd1, gammaMat_compat p₀ 1 y, gammaMat_compat p₀ 0 y]
    have hcod0 := hCod 0
    have hcod1 := hCod 1
    rw [codazzi_eq_covBMat] at hcod0 hcod1
    simp only [covBMat, matPartial, gammaMat, sff, g, Bm, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two] at hcod0 hcod1 ⊢
    have hcsym0 : christoffelInChart p₀ 0 1 0 y = christoffelInChart p₀ 0 0 1 y :=
      christoffel_symm p₀ 0 1 0 y
    have hcsym1 : christoffelInChart p₀ 1 1 0 y = christoffelInChart p₀ 1 0 1 y :=
      christoffel_symm p₀ 1 1 0 y
    simp only [hcsym0, hcsym1] at hcod0 hcod1 ⊢
    linear_combination -(metricInChart p₀ y c 0) * hcod0 - (metricInChart p₀ y c 1) * hcod1
  have hBotRight : (-sff y 0 1 * Bm 0 0 + -sff y 1 1 * Bm 1 0) -
      (-sff y 0 0 * Bm 0 1 + -sff y 1 0 * Bm 1 1) = 0 := by
    have hgsym := metric_symm p₀ 1 0 y
    simp only [sff, Bm, Matrix.mul_apply, Fin.sum_univ_two, hgsym]
    ring
  ext r c
  fin_cases r <;> fin_cases c
  · have h := congr_fun (congr_fun hTopLeft 0) 0
    simp only [riemannBlock, Bblock, matPartial, gammaMat, sff, Bm, Matrix.sub_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, sum_three,
      Fin.sum_univ_two] at h ⊢
    linarith
  · have h := congr_fun (congr_fun hTopLeft 0) 1
    simp only [riemannBlock, Bblock, matPartial, gammaMat, sff, Bm, Matrix.sub_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, sum_three,
      Fin.sum_univ_two] at h ⊢
    linarith
  · have h := hCod 0
    rw [codazzi_eq_covBMat] at h
    simp only [covBMat, matPartial, gammaMat, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, sum_three, Fin.sum_univ_two] at h ⊢
    rw [christoffel_symm p₀ 0 1 0 y, christoffel_symm p₀ 1 1 0 y] at h
    rw [christoffel_symm p₀ 0 1 0 y]
    linarith
  · have h := congr_fun (congr_fun hTopLeft 1) 0
    simp only [riemannBlock, Bblock, matPartial, gammaMat, sff, Bm, Matrix.sub_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, sum_three,
      Fin.sum_univ_two] at h ⊢
    linarith
  · have h := congr_fun (congr_fun hTopLeft 1) 1
    simp only [riemannBlock, Bblock, matPartial, gammaMat, sff, Bm, Matrix.sub_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, sum_three,
      Fin.sum_univ_two] at h ⊢
    linarith
  · have h := hCod 1
    rw [codazzi_eq_covBMat] at h
    simp only [covBMat, matPartial, gammaMat, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, sum_three, Fin.sum_univ_two] at h ⊢
    rw [christoffel_symm p₀ 0 1 0 y, christoffel_symm p₀ 1 1 0 y] at h
    rw [christoffel_symm p₀ 1 1 0 y]
    linarith
  · have h := hBotLeft 0
    simp only [sff, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.zero_apply, sum_three] at h ⊢
    linarith
  · have h := hBotLeft 1
    simp only [sff, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.zero_apply, sum_three] at h ⊢
    linarith
  · simp only [sff, Bm, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.zero_apply, sum_three, partialDeriv2_const] at hBotRight ⊢
    linarith
