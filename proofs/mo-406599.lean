import OMAStatements.S_mo_406599
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Disproof of MathOverflow 406599

We construct a counterexample on the round `3`-sphere `(S³, g_round)` with constant Riemannian
metric family `g_t = g_round` and fixed minimal surface equal to the Clifford torus
`P = {x ∈ S³ : x₀² + x₁² = x₂² + x₃² = 1/2}`. Applying block `SO(4)` rotations `R_{α(t), β(t)}` in
the `(x₀, x₂)`- and `(x₁, x₃)`-planes with `α(t) = t / (10 √(1 + t²))` and
`β(t) = α(t) cos(π t / 2)` yields a smooth `1`-parameter family of embedded minimal geodesic normal
graphs `Σ_t = R_{α(t), β(t)}(P)` over `P` with `Σ_0 = P` and `Σ_t ≠ P` for all `t ≠ 0`, whereas
`P \ Σ_1` has at least `4` connected components (`β(1) = 0`) and `P \ Σ_2` has at most `2`
connected components (`β(2) = -α(2)`).
-/

open scoped ContDiff Manifold

namespace Mo406599

lemma infty_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
lemma two_add_one_le_infty : ((2 : ℕ) : WithTop ℕ∞) + 1 ≤ ∞ := by
  change ((3 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  exact WithTop.coe_le_coe.mpr le_top
lemma two_ne_zero_wt : ((2 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
lemma minSmooth_two_le_infty : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
lemma one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := by simp
lemma infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp

open OMA.S_mo_406599 MeasureTheory

/-! ## Section 1: The round 3-sphere `S³ ⊂ ℝ⁴` -/

local instance fact_finrank_euc4 : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) :=
  ⟨by simp⟩

abbrev S3 : Type := Metric.sphere (0 : Euc 4) 1

lemma s3_norm (p : S3) : ‖p.1‖ = 1 := by
  simp [mem_sphere_zero_iff_norm.mp p.2]

lemma s3_inner_self (p : S3) : @inner ℝ (Euc 4) _ p.1 p.1 = 1 := by
  rw [real_inner_self_eq_norm_sq, s3_norm, one_pow]

lemma s3_sum_sq (p : S3) :
    p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 = 1 := by
  have h := s3_inner_self p
  rw [PiLp.inner_apply, Fin.sum_univ_four] at h
  simp only [RCLike.inner_apply, conj_trivial] at h
  linarith [sq (p.1 0), sq (p.1 1), sq (p.1 2), sq (p.1 3)]

lemma mk_s3_mem {z : Euc 4} (h : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 1) :
    z ∈ Metric.sphere (0 : Euc 4) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h2 : ‖z‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial]
    linarith
  nlinarith [norm_nonneg z]

local instance s3_connected : ConnectedSpace S3 := by
  let e₀ : S3 := ⟨EuclideanSpace.single 0 1, mk_s3_mem (by simp)⟩
  let e₁ : S3 := ⟨EuclideanSpace.single 1 1, mk_s3_mem (by simp)⟩
  have hjoin : ∀ p q : S3, @inner ℝ (Euc 4) _ p.1 q.1 = 0 → Joined p q := fun p q hpq => by
    let f : ℝ → Euc 4 := fun t => Real.cos (Real.pi / 2 * t) • p.1 +
      Real.sin (Real.pi / 2 * t) • q.1
    have hmem : ∀ t, f t ∈ Metric.sphere (0 : Euc 4) 1 := fun t => by
      rw [mem_sphere_zero_iff_norm]
      have h2 : ‖f t‖ ^ 2 = 1 := by
        have hqp : @inner ℝ (Euc 4) _ q.1 p.1 = 0 := by rw [real_inner_comm]; exact hpq
        rw [← real_inner_self_eq_norm_sq]
        simp only [f, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          conj_trivial, s3_inner_self, hpq, hqp]
        linarith [Real.sin_sq_add_cos_sq (Real.pi / 2 * t)]
      nlinarith [norm_nonneg (f t)]
    have hcont : Continuous (fun t : ℝ => (⟨f t, hmem t⟩ : S3)) :=
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul continuous_const).add
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).smul
          continuous_const)).subtype_mk hmem
    refine ⟨{ toFun := fun t : unitInterval => ⟨f t.1, hmem t.1⟩
              continuous_toFun := hcont.comp continuous_subtype_val
              source' := Subtype.ext (by simp [f])
              target' := Subtype.ext (by simp [f]) }⟩
  have hjoined : ∀ p : S3, Joined e₀ p := fun p => by
    by_cases hneg : p.1 = -e₀.1
    · have h1 : Joined e₀ e₁ := hjoin e₀ e₁ (by simp [e₀, e₁, PiLp.inner_apply])
      have h2 : Joined e₁ p := hjoin e₁ p (by simp [hneg, e₀, e₁, PiLp.inner_apply])
      exact h1.trans h2
    · let g : ℝ → Euc 4 := fun t => (1 - t) • e₀.1 + t • p.1
      have hgnz : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0 := fun t ht h0 => by
        by_cases ht1 : t = 1
        · subst ht1; simp [g] at h0; have := s3_norm p; simp [h0] at this
        · by_cases ht0 : t = 0
          · subst ht0; simp [g] at h0; have := s3_norm e₀; simp [h0] at this
          · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
            have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
            have heq : t • p.1 = -((1 - t) • e₀.1) := eq_neg_of_add_eq_zero_right h0
            have hnm : t = 1 - t := by
              have := congrArg norm heq
              rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg htp.le,
                Real.norm_of_nonneg h1t.le, s3_norm, s3_norm, mul_one, mul_one] at this
              exact this
            have hp : p.1 = -e₀.1 := by
              have := congrArg (fun v => t⁻¹ • v) heq
              rw [← hnm, smul_neg, inv_smul_smul₀ htp.ne', inv_smul_smul₀ htp.ne'] at this
              exact this
            exact hneg hp
      let f : unitInterval → Euc 4 := fun t => (‖g t.1‖)⁻¹ • g t.1
      have hmem : ∀ t, f t ∈ Metric.sphere (0 : Euc 4) 1 := fun t => by
        simp [f, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hgnz t.1 t.2))]
      have hgc : Continuous (fun t : unitInterval => g t.1) :=
        (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const))
      refine ⟨{ toFun := fun t => ⟨f t, hmem t⟩
                continuous_toFun := (((hgc.norm.inv₀ fun t =>
                  norm_ne_zero_iff.mpr (hgnz t.1 t.2)).smul hgc)).subtype_mk hmem
                source' := Subtype.ext (by simp [f, g])
                target' := Subtype.ext (by simp [f, g]) }⟩
  have hpc : PathConnectedSpace S3 :=
    ⟨⟨e₀⟩, fun x y => (hjoined x).symm.trans (hjoined y)⟩
  infer_instance

def incS3 : S3 → Euc 4 := Subtype.val

lemma contMDiff_incS3 : ContMDiff (𝓡 3) (𝓡 4) ∞ incS3 :=
  contMDiff_coe_sphere

noncomputable def dInc (p : S3) : TangentSpace (𝓡 3) p →ₗ[ℝ] Euc 4 :=
  (mfderiv (𝓡 3) (𝓡 4) incS3 p).toLinearMap

lemma dInc_apply (p : S3) (v : TangentSpace (𝓡 3) p) :
    dInc p v = mfderiv (𝓡 3) (𝓡 4) incS3 p v := rfl

lemma dInc_injective (p : S3) : Function.Injective (dInc p) :=
  injective_mvfderiv_subtypeVal_sphere p

lemma dInc_range (p : S3) : LinearMap.range (dInc p) = (ℝ ∙ p.1)ᗮ :=
  range_mvfderiv_subtypeVal p

lemma dInc_orth (p : S3) (v : TangentSpace (𝓡 3) p) :
    @inner ℝ (Euc 4) _ p.1 (dInc p v) = 0 := by
  have hv : dInc p v ∈ (ℝ ∙ p.1)ᗮ := by
    rw [← dInc_range]; exact ⟨v, rfl⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv

lemma chart_dInc_eq_fderiv (p₀ : S3) {x : Euc 3} (hx : x ∈ (chartAt (Euc 3) p₀).target)
    (v : Euc 3) :
    dInc ((chartAt (Euc 3) p₀).symm x)
      (mfderiv (𝓡 3) (𝓡 3) (chartAt (Euc 3) p₀).symm x v) =
      fderiv ℝ (incS3 ∘ (chartAt (Euc 3) p₀).symm) x v := by
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) (chartAt (Euc 3) p₀).symm x :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas (Euc 3) p₀) hx
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 4) incS3 ((chartAt (Euc 3) p₀).symm x) :=
    contMDiff_incS3.mdifferentiableAt infty_ne_zero
  have hcomp := mfderiv_comp x h2 h1
  rw [mfderiv_eq_fderiv] at hcomp
  exact (congrArg (fun L => L v) hcomp).symm

lemma contDiffAt_chart_incS3 (p₀ : S3) :
    ContDiffAt ℝ ∞ (incS3 ∘ (chartAt (Euc 3) p₀).symm) (chartAt (Euc 3) p₀ p₀) := by
  have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (chartAt (Euc 3) p₀).symm (chartAt (Euc 3) p₀ p₀) :=
    (contMDiffOn_chart_symm (I := 𝓡 3) (n := ∞) (x := p₀)).contMDiffAt
      ((chartAt (Euc 3) p₀).open_target.mem_nhds (mem_chart_target (Euc 3) p₀))
  have h2 : ContMDiffAt (𝓡 3) (𝓡 4) ∞ incS3
      ((chartAt (Euc 3) p₀).symm (chartAt (Euc 3) p₀ p₀)) :=
    contMDiff_incS3.contMDiffAt
  exact (h2.comp (chartAt (Euc 3) p₀ p₀) h1).contDiffAt

/-- Multilinear determinant `det [p, w₀, w₁, w₂]` on `ℝ⁴`. -/
noncomputable def det3At (z : Euc 4) : Euc 4 [⋀^Fin 3]→ₗ[ℝ] ℝ :=
  { toFun := fun w => Matrix.det (fun r c : Fin 4 => Fin.cases (z c) (fun i => w i c) r)
    map_update_add' := fun w i a b => by
      classical
      let M : (Fin 3 → Euc 4) → Matrix (Fin 4) (Fin 4) ℝ := fun u r c =>
        Fin.cases (z c) (fun j => u j c) r
      have hrow : ∀ x : Euc 4, M (Function.update w i x) =
          (M w).updateRow i.succ (fun c => x c) := fun x => by
        ext r c; cases r using Fin.cases with
        | zero =>
          rw [Matrix.updateRow_ne (Fin.succ_ne_zero i).symm]; rfl
        | succ j =>
          by_cases hj : j = i
          · subst hj; rw [Matrix.updateRow_self]; simp [M]
          · rw [Matrix.updateRow_ne (Fin.succ_inj.not.mpr hj)]; simp [M, hj]
      change (M (Function.update w i (a + b))).det =
        (M (Function.update w i a)).det + (M (Function.update w i b)).det
      rw [hrow (a + b), hrow a, hrow b]
      exact Matrix.det_updateRow_add (M w) i.succ (fun c => a c) (fun c => b c)
    map_update_smul' := fun w i r a => by
      classical
      let M : (Fin 3 → Euc 4) → Matrix (Fin 4) (Fin 4) ℝ := fun u row c =>
        Fin.cases (z c) (fun j => u j c) row
      have hrow : ∀ x : Euc 4, M (Function.update w i x) =
          (M w).updateRow i.succ (fun c => x c) := fun x => by
        ext row c; cases row using Fin.cases with
        | zero =>
          rw [Matrix.updateRow_ne (Fin.succ_ne_zero i).symm]; rfl
        | succ j =>
          by_cases hj : j = i
          · subst hj; rw [Matrix.updateRow_self]; simp [M]
          · rw [Matrix.updateRow_ne (Fin.succ_inj.not.mpr hj)]; simp [M, hj]
      change (M (Function.update w i (r • a))).det = r * (M (Function.update w i a)).det
      rw [hrow (r • a), hrow a]
      exact Matrix.det_updateRow_smul (M w) i.succ r (fun c => a c)
    map_eq_zero_of_eq' := fun w i j h hij =>
      Matrix.det_zero_of_row_eq (Fin.succ_inj.not.mpr hij) (by ext c; simp [h]) }

lemma contDiffAt_det4 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : X → Matrix (Fin 4) (Fin 4) ℝ} {x₀ : X}
    (hM : ∀ r c : Fin 4, ContDiffAt ℝ ∞ (fun x => M x r c) x₀) :
    ContDiffAt ℝ ∞ (fun x => (M x).det) x₀ := by
  have heq : (fun x => (M x).det) = fun x =>
      ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 4, M x (σ i) i :=
    funext fun x => by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiffAt.sum fun σ _ => ?_
  have hprod : ContDiffAt ℝ ∞ (fun x => ∏ i : Fin 4, M x (σ i) i) x₀ := by
    simpa only [Fin.prod_univ_four] using
      (((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3)
  exact contDiffAt_const.mul hprod

lemma s3_orientable : IsOrientableManifold 3 S3 := by
  refine ⟨fun p => (det3At p.1).compLinearMap (dInc p), ?_, ?_⟩
  · intro p hzero
    have hfin : Module.finrank ℝ ↥(ℝ ∙ p.1)ᗮ = 3 := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ p.1)
      have hp : p.1 ≠ 0 := by intro hp0; have := s3_norm p; simp [hp0] at this
      have hs : Module.finrank ℝ ↥(ℝ ∙ p.1) = 1 := finrank_span_singleton hp
      have h4 : Module.finrank ℝ (Euc 4) = 4 := by simp
      omega
    let b := stdOrthonormalBasis ℝ ↥(ℝ ∙ p.1)ᗮ
    let idx : Fin 3 ≃ Fin (Module.finrank ℝ ↥(ℝ ∙ p.1)ᗮ) := finCongr hfin.symm
    have hmem : ∀ i : Fin 3, ((b (idx i) : ↥(ℝ ∙ p.1)ᗮ) : Euc 4) ∈ LinearMap.range (dInc p) := by
      intro i; rw [dInc_range]; exact (b (idx i)).2
    choose v hv using hmem
    let A : Matrix (Fin 4) (Fin 4) ℝ :=
      fun r c : Fin 4 => Fin.cases (p.1 c) (fun i => dInc p (v i) c) r
    have hdet0 : A.det = 0 := congrArg (fun L => L v) hzero
    have hinner : ∀ u w : Euc 4, (∑ k : Fin 4, u k * w k) = @inner ℝ (Euc 4) _ u w := by
      intro u w; simp [PiLp.inner_apply, mul_comm]
    have horth : A * A.transpose = 1 := by
      ext r s
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
      cases r using Fin.cases with
      | zero =>
        cases s using Fin.cases with
        | zero => simp only [A, Fin.cases_zero, hinner, s3_inner_self, ↓reduceIte]
        | succ j =>
          simp only [A, Fin.cases_zero, Fin.cases_succ, hinner, dInc_orth,
            (Fin.succ_ne_zero j).symm, ↓reduceIte]
      | succ i =>
        cases s using Fin.cases with
        | zero =>
          simp only [A, Fin.cases_zero, Fin.cases_succ, hinner, Fin.succ_ne_zero i, ↓reduceIte]
          rw [real_inner_comm]; exact dInc_orth p (v i)
        | succ j =>
          simp only [A, Fin.cases_succ, Fin.succ_inj, hinner, hv]
          by_cases h : i = j
          · subst h
            have hn : ‖((b (idx i) : ↥(ℝ ∙ p.1)ᗮ) : Euc 4)‖ = 1 := b.orthonormal.1 (idx i)
            simp [hn]
          · have hij : @inner ℝ (Euc 4) _ (b (idx i) : Euc 4) (b (idx j) : Euc 4) = 0 :=
              b.orthonormal.2 (idx.injective.ne h)
            simp [h, hij]
    have h1 : A.det * A.det = 1 := by
      have := congrArg Matrix.det horth
      simpa [Matrix.det_mul, Matrix.det_transpose] using this
    rw [hdet0, mul_zero] at h1
    exact zero_ne_one h1
  · intro p₀
    let φ := chartAt (Euc 3) p₀
    let x₀ := φ p₀
    let F : Euc 3 → Euc 4 := incS3 ∘ φ.symm
    have hF : ContDiffAt ℝ ∞ F x₀ := contDiffAt_chart_incS3 p₀
    have hdF : ∀ i : Fin 3,
        ContDiffAt ℝ ∞ (fun x => fderiv ℝ F x (EuclideanSpace.single i 1)) x₀ :=
      fun i => (hF.fderiv_right (m := ∞) infty_add_one_le).clm_apply contDiffAt_const
    let G : Euc 3 → ℝ := fun x =>
      Matrix.det (fun r c : Fin 4 =>
        Fin.cases (F x c) (fun i => fderiv ℝ F x (EuclideanSpace.single i 1) c) r)
    have hG : ContDiffAt ℝ ∞ G x₀ := by
      refine contDiffAt_det4 fun r c => ?_
      cases r using Fin.cases with
      | zero =>
        exact ((EuclideanSpace.proj c).contDiff.contDiffAt).comp x₀ hF
      | succ i =>
        exact ((EuclideanSpace.proj c).contDiff.contDiffAt).comp x₀ (hdF i)
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [φ.open_target.mem_nhds (mem_chart_target (Euc 3) p₀)] with x hx
    refine congrArg (Matrix.det : Matrix (Fin 4) (Fin 4) ℝ → ℝ) ?_
    ext r c
    cases r using Fin.cases with
    | zero => rfl
    | succ i => exact congrArg (fun z : Euc 4 => z c) (chart_dInc_eq_fderiv p₀ hx _)

noncomputable def roundMetric : RiemannianMetricFamily S3 where
  inner := fun _ p =>
    { toFun := fun u =>
        { toFun := fun v => @inner ℝ (Euc 4) _ (dInc p u) (dInc p v)
          map_add' := fun v₁ v₂ => by simp [inner_add_right]
          map_smul' := fun r v => by simp [inner_smul_right] }
      map_add' := fun u₁ u₂ => by ext v; simp [inner_add_left]
      map_smul' := fun r u => by ext v; simp [inner_smul_left] }
  symm := fun _ p u v => real_inner_comm (dInc p v) (dInc p u)
  pos := fun _ p v hv =>
    real_inner_self_pos.mpr fun h0 => hv (dInc_injective p (by simpa using h0))
  smooth := fun t₀ p₀ i j => by
    let φ := chartAt (Euc 3) p₀
    let F : Euc 3 → Euc 4 := incS3 ∘ φ.symm
    have hd : ∀ k : Fin 3, ContDiffAt ℝ ∞
        (fun tx : ℝ × Euc 3 => fderiv ℝ F tx.2 (EuclideanSpace.single k 1)) (t₀, φ p₀) := fun k =>
      (((contDiffAt_chart_incS3 p₀).fderiv_right (m := ∞) infty_add_one_le).clm_apply contDiffAt_const).comp
        (t₀, φ p₀) contDiffAt_snd
    have hinner : ContDiffAt ℝ ∞
        (fun tx : ℝ × Euc 3 => @inner ℝ (Euc 4) _
          (fderiv ℝ F tx.2 (EuclideanSpace.single i 1))
          (fderiv ℝ F tx.2 (EuclideanSpace.single j 1))) (t₀, φ p₀) :=
      (hd i).inner ℝ (hd j)
    refine hinner.congr_of_eventuallyEq ?_
    have hmem : Set.univ ×ˢ φ.target ∈ nhds (t₀, φ p₀) :=
      prod_mem_nhds Filter.univ_mem (φ.open_target.mem_nhds (mem_chart_target (Euc 3) p₀))
    filter_upwards [hmem] with tx htx
    change @inner ℝ (Euc 4) _
        (dInc (φ.symm tx.2) (mfderiv (𝓡 3) (𝓡 3) φ.symm tx.2 (EuclideanSpace.single i 1)))
        (dInc (φ.symm tx.2) (mfderiv (𝓡 3) (𝓡 3) φ.symm tx.2 (EuclideanSpace.single j 1))) =
      @inner ℝ (Euc 4) _ (fderiv ℝ F tx.2 (EuclideanSpace.single i 1))
        (fderiv ℝ F tx.2 (EuclideanSpace.single j 1))
    rw [chart_dInc_eq_fderiv p₀ htx.2, chart_dInc_eq_fderiv p₀ htx.2]

/-! ## Section 2: The flat 2-torus `T² = (ℝ / 2πℤ)²` as a closed orientable smooth 2-manifold -/

noncomputable abbrev twoPi : ℝ := 2 * Real.pi

local instance fact_twoPi_pos : Fact (0 < twoPi) := ⟨by positivity⟩

abbrev T2 : Type := AddCircle twoPi × AddCircle twoPi

noncomputable def quot2 (x : Euc 2) : T2 :=
  (QuotientAddGroup.mk (x 0), QuotientAddGroup.mk (x 1))

lemma quot2_eq_iff (x y : Euc 2) :
    quot2 x = quot2 y ↔ ∃ m n : ℤ, x 0 - y 0 = m * twoPi ∧ x 1 - y 1 = n * twoPi := by
  simp only [quot2, Prod.mk.injEq, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff,
    zsmul_eq_mul, neg_add_eq_sub]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨-m, -n, by push_cast; linarith, by push_cast; linarith⟩
  · rintro ⟨m, n, hm, hn⟩
    exact ⟨⟨-m, by push_cast; linarith⟩, ⟨-n, by push_cast; linarith⟩⟩

lemma quot2_surjective : Function.Surjective quot2 := by
  rintro ⟨a, b⟩
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective b
  refine ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x₀, x₁], ?_⟩
  simp [quot2]

lemma continuous_quot2 : Continuous quot2 :=
  (continuous_quotient_mk'.comp (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).continuous).prodMk
    (continuous_quotient_mk'.comp (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).continuous)

lemma isOpenMap_quot2 : IsOpenMap quot2 := by
  have h1 : IsOpenMap (QuotientAddGroup.mk : ℝ → AddCircle twoPi) :=
    QuotientAddGroup.isOpenMap_coe
  have hprod : IsOpenMap (fun p : ℝ × ℝ =>
      (QuotientAddGroup.mk p.1, QuotientAddGroup.mk p.2) : ℝ × ℝ → T2) := h1.prodMap h1
  let e : Euc 2 ≃ₜ ℝ × ℝ :=
    (PiLp.homeomorph 2 fun _ : Fin 2 => ℝ).trans (Homeomorph.finTwoArrow)
  have heq : quot2 = (fun p : ℝ × ℝ => (QuotientAddGroup.mk p.1, QuotientAddGroup.mk p.2)) ∘ e := by
    ext x <;> rfl
  rw [heq]
  exact hprod.comp e.isOpenMap

lemma coord_abs_le_norm2 (x : Euc 2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa using norm_le_pi_norm (WithLp.equiv 2 _ x) i |>.trans (by
    rw [EuclideanSpace.norm_eq]
    have : (x i) ^ 2 ≤ ∑ j : Fin 2, ‖x j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i) |>.trans_eq' (by simp)
    exact le_trans (by
      have h0 : ‖WithLp.equiv 2 _ x‖ ≤ Real.sqrt (∑ j : Fin 2, ‖x j‖ ^ 2) := by
        rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
        intro j
        exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun k _ => sq_nonneg ‖x k‖)
          (Finset.mem_univ j))
      exact h0) le_rfl)

lemma injOn_quot2_ball (c : Euc 2) : Set.InjOn quot2 (Metric.ball c 1) := by
  intro x hx y hy hxy
  rw [Metric.mem_ball, dist_eq_norm] at hx hy
  obtain ⟨m, n, hm, hn⟩ := (quot2_eq_iff x y).mp hxy
  have hpi : (2 : ℝ) < twoPi := by have := Real.pi_gt_three; unfold twoPi; linarith
  have hmz : m = 0 := by
    have h0 : |x 0 - y 0| < 2 := by
      have hx0 := coord_abs_le_norm2 (x - c) 0
      have hy0 := coord_abs_le_norm2 (y - c) 0
      simp only [PiLp.sub_apply] at hx0 hy0
      have hxa := abs_lt.mp (lt_of_le_of_lt hx0 hx)
      have hya := abs_lt.mp (lt_of_le_of_lt hy0 hy)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [hm, abs_mul, abs_of_pos (by linarith : 0 < twoPi)] at h0
    have : |(m : ℝ)| < 1 := by nlinarith
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast this)
  have hnz : n = 0 := by
    have h1 : |x 1 - y 1| < 2 := by
      have hx1 := coord_abs_le_norm2 (x - c) 1
      have hy1 := coord_abs_le_norm2 (y - c) 1
      simp only [PiLp.sub_apply] at hx1 hy1
      have hxa := abs_lt.mp (lt_of_le_of_lt hx1 hx)
      have hya := abs_lt.mp (lt_of_le_of_lt hy1 hy)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [hn, abs_mul, abs_of_pos (by linarith : 0 < twoPi)] at h1
    have : |(n : ℝ)| < 1 := by nlinarith
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast this)
  ext i; fin_cases i
  · simp only [Fin.zero_eta, hmz, Int.cast_zero, zero_mul] at hm ⊢; linarith
  · simp only [Fin.mk_one, hnz, Int.cast_zero, zero_mul] at hn ⊢; linarith

noncomputable def torusChartInv (c : Euc 2) (q : T2) : Euc 2 := by
  classical
  exact if h : ∃ x ∈ Metric.ball (0 : Euc 2) 1, quot2 (c + x) = q then Classical.choose h else 0

lemma torusChartInv_apply (c x : Euc 2) (hx : x ∈ Metric.ball (0 : Euc 2) 1) :
    torusChartInv c (quot2 (c + x)) = x := by
  classical
  have h : ∃ w ∈ Metric.ball (0 : Euc 2) 1, quot2 (c + w) = quot2 (c + x) := ⟨x, hx, rfl⟩
  unfold torusChartInv
  rw [dif_pos h]
  have hs := Classical.choose_spec h
  exact add_left_cancel (injOn_quot2_ball c
    (by simpa [Metric.mem_ball, dist_eq_norm] using hs.1)
    (by simpa [Metric.mem_ball, dist_eq_norm] using hx) hs.2)

noncomputable def torusChart (c : Euc 2) : OpenPartialHomeomorph T2 (Euc 2) where
  toFun := torusChartInv c
  invFun := fun x => quot2 (c + x)
  source := (fun x => quot2 (c + x)) '' Metric.ball (0 : Euc 2) 1
  target := Metric.ball (0 : Euc 2) 1
  map_source' := fun _ ⟨x, hx, hxq⟩ => hxq ▸ (torusChartInv_apply c x hx).symm ▸ hx
  map_target' := fun x hx => ⟨x, hx, rfl⟩
  left_inv' := fun _ ⟨x, hx, hxq⟩ => hxq ▸ by rw [torusChartInv_apply c x hx]
  right_inv' := fun x hx => torusChartInv_apply c x hx
  open_source := isOpenMap_quot2.comp (Homeomorph.addLeft c).isOpenMap _ Metric.isOpen_ball
  open_target := Metric.isOpen_ball
  continuousOn_toFun := by
    rintro _ ⟨x, hx, rfl⟩
    have hopen : IsOpen ((fun y => quot2 (c + y)) '' Metric.ball (0 : Euc 2) 1) :=
      isOpenMap_quot2.comp (Homeomorph.addLeft c).isOpenMap _ Metric.isOpen_ball
    rw [continuousWithinAt_iff_continuousAt (hopen.mem_nhds ⟨x, hx, rfl⟩),
      Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x hx
    have hδ : 0 < min ε r := lt_min hε hrpos
    have hU : IsOpen ((fun y => quot2 (c + y)) '' Metric.ball x (min ε r)) :=
      isOpenMap_quot2.comp (Homeomorph.addLeft c).isOpenMap _ Metric.isOpen_ball
    obtain ⟨η, hη, hηsub⟩ := Metric.isOpen_iff.mp hU _ ⟨x, Metric.mem_ball_self hδ, rfl⟩
    refine ⟨η, hη, fun q' hq' => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hηsub hq'
    have hy1 : y ∈ Metric.ball (0 : Euc 2) 1 :=
      hrball (Metric.ball_subset_ball (min_le_right ε r) hy)
    rw [torusChartInv_apply c y hy1, torusChartInv_apply c x hx]
    exact lt_of_lt_of_le hy (min_le_left ε r)
  continuousOn_invFun := (continuous_quot2.comp (continuous_const.add continuous_id)).continuousOn

noncomputable def liftT2 (q : T2) : Euc 2 := Classical.choose (quot2_surjective q)

lemma quot2_liftT2 (q : T2) : quot2 (liftT2 q) = q :=
  Classical.choose_spec (quot2_surjective q)

noncomputable local instance t2_chartedSpace : ChartedSpace (Euc 2) T2 where
  atlas := Set.range torusChart
  chartAt := fun q => torusChart (liftT2 q)
  mem_chart_source := fun q => ⟨0, Metric.mem_ball_self zero_lt_one, by simp [quot2_liftT2]⟩
  chart_mem_atlas := fun q => ⟨liftT2 q, rfl⟩

lemma torusChart_symm_apply (c x : Euc 2) : (torusChart c).symm x = quot2 (c + x) := rfl

lemma torusChart_target (c : Euc 2) : (torusChart c).target = Metric.ball (0 : Euc 2) 1 := rfl

lemma torusChart_apply_quot2 (c x : Euc 2) (hx : x ∈ Metric.ball (0 : Euc 2) 1) :
    torusChart c (quot2 (c + x)) = x :=
  torusChartInv_apply c x hx

lemma torusChart_transition_locally_add (c₁ c₂ x₀ : Euc 2)
    (hx1 : x₀ ∈ Metric.ball (0 : Euc 2) 1)
    (hx2 : quot2 (c₁ + x₀) ∈ (torusChart c₂).source) :
    ∃ d : Euc 2, ∀ᶠ x in nhds x₀, (torusChart c₂) ((torusChart c₁).symm x) = x + d := by
  obtain ⟨y₀, hy₀, hq⟩ := hx2
  let d := y₀ - x₀
  have hd0 : d 0 = y₀ 0 - x₀ 0 := rfl
  have hd1 : d 1 = y₀ 1 - x₀ 1 := rfl
  refine ⟨d, ?_⟩
  have hopen : Metric.ball (0 : Euc 2) 1 ∩ (fun x => x + d) ⁻¹' Metric.ball (0 : Euc 2) 1 ∈
      nhds x₀ :=
    Filter.inter_mem (Metric.isOpen_ball.mem_nhds hx1)
      ((Metric.isOpen_ball.preimage (continuous_id.add continuous_const)).mem_nhds
        (show x₀ + d ∈ Metric.ball (0 : Euc 2) 1 by simpa [d] using hy₀))
  filter_upwards [hopen] with x ⟨_, hxd⟩
  have heq : quot2 (c₁ + x) = quot2 (c₂ + (x + d)) := by
    obtain ⟨m, n, hm, hn⟩ := (quot2_eq_iff (c₂ + y₀) (c₁ + x₀)).mp hq
    rw [quot2_eq_iff]
    exact ⟨-m, -n,
      by simp only [PiLp.add_apply, hd0, Int.cast_neg] at hm ⊢; linarith,
      by simp only [PiLp.add_apply, hd1, Int.cast_neg] at hn ⊢; linarith⟩
  rw [torusChart_symm_apply, heq, torusChart_apply_quot2 c₂ (x + d) hxd]

local instance t2_hasGroupoid : HasGroupoid T2 (contDiffGroupoid ∞ (𝓡 2)) := by
  apply hasGroupoid_of_pregroupoid
  rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩ x₀ hx₀
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq, Set.preimage_id_eq,
    Set.range_id, Set.inter_univ, Function.comp_id, Function.id_comp] at hx₀ ⊢
  obtain ⟨d, hd⟩ := torusChart_transition_locally_add c₁ c₂ x₀ hx₀.1 hx₀.2
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hd).contDiffWithinAt

local instance t2_isManifold : IsManifold (𝓡 2) ∞ T2 := ⟨⟩

local instance t2_connected : ConnectedSpace T2 := inferInstance

noncomputable def det2Alt : Euc 2 [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  { toFun := fun v => v 0 0 * v 1 1 - v 0 1 * v 1 0
    map_update_add' := fun v i a b => by fin_cases i <;> simp <;> ring
    map_update_smul' := fun v i r a => by fin_cases i <;> simp <;> ring
    map_eq_zero_of_eq' := fun v i j h hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · have h0 := congrArg (fun z : Euc 2 => z 0) h
        have h1 := congrArg (fun z : Euc 2 => z 1) h
        dsimp at h0 h1 ⊢; rw [h0, h1]; ring
      · have h0 := congrArg (fun z : Euc 2 => z 0) h
        have h1 := congrArg (fun z : Euc 2 => z 1) h
        dsimp at h0 h1 ⊢; rw [h0, h1]; ring
      · exact absurd rfl hij }

lemma t2_orientable : IsOrientableManifold 2 T2 := by
  refine ⟨fun _ => det2Alt, fun _ h0 => ?_, fun q₀ => ?_⟩
  · have hzero : det2Alt (fun i => EuclideanSpace.single i 1) = 0 :=
      congrArg (fun L : Euc 2 [⋀^Fin 2]→ₗ[ℝ] ℝ => L (fun i => EuclideanSpace.single i 1)) h0
    have hval : det2Alt (fun i => EuclideanSpace.single i 1) = 1 := by
      change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 *
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 -
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 *
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 1
      simp
    linarith
  · have hconst : ContDiffAt ℝ ∞ (fun _ : Euc 2 => (1 : ℝ)) (chartAt (Euc 2) q₀ q₀) :=
      contDiffAt_const
    refine hconst.congr_of_eventuallyEq ?_
    let c := liftT2 q₀
    have hball : Metric.ball (0 : Euc 2) 1 ∈ nhds (chartAt (Euc 2) q₀ q₀) :=
      Metric.isOpen_ball.mem_nhds (mem_chart_target (Euc 2) q₀)
    filter_upwards [hball] with x hx
    have hmf : ∀ i : Fin 2,
        mfderiv (𝓡 2) (𝓡 2) (chartAt (Euc 2) q₀).symm x (EuclideanSpace.single i 1) =
          EuclideanSpace.single i 1 := by
      intro i
      let q := (chartAt (Euc 2) q₀).symm x
      obtain ⟨d, hd⟩ := torusChart_transition_locally_add c (liftT2 q) x hx
        (mem_chart_source (Euc 2) q)
      have hmd : MDifferentiableAt (𝓡 2) (𝓡 2) (chartAt (Euc 2) q₀).symm x :=
        mdifferentiableAt_atlas_symm (chart_mem_atlas (Euc 2) q₀) hx
      have hfd : fderiv ℝ (fun y : Euc 2 => (chartAt (Euc 2) q) ((chartAt (Euc 2) q₀).symm y)) x =
          ContinuousLinearMap.id ℝ (Euc 2) :=
        (((hasFDerivAt_id x).add_const d).congr_of_eventuallyEq hd).fderiv
      have hdef : mfderiv (𝓡 2) (𝓡 2) (chartAt (Euc 2) q₀).symm x =
          fderiv ℝ (fun y : Euc 2 => (chartAt (Euc 2) q) ((chartAt (Euc 2) q₀).symm y)) x := by
        simp only [mfderiv, hmd, ↓reduceIte, writtenInExtChartAt, extChartAt,
          OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
          modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id, fderivWithin_univ,
          Function.comp_def, id_eq, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
          OpenPartialHomeomorph.refl_apply]; rfl
      rw [hdef, hfd]; rfl
    change _ * _ - _ * _ = (1 : ℝ)
    simp [hmf]

lemma quot2_chart_locally_add (x₀ : Euc 2) :
    ∃ d : Euc 2, ∀ᶠ x in nhds x₀, torusChart (liftT2 (quot2 x₀)) (quot2 x) = x + d := by
  let c := liftT2 (quot2 x₀)
  obtain ⟨y₀, hy₀, hq⟩ : quot2 x₀ ∈ (torusChart c).source := mem_chart_source (Euc 2) (quot2 x₀)
  let d := y₀ - x₀
  have hd0 : d 0 = y₀ 0 - x₀ 0 := rfl
  have hd1 : d 1 = y₀ 1 - x₀ 1 := rfl
  refine ⟨d, ?_⟩
  have hmem : (fun x : Euc 2 => x + d) ⁻¹' Metric.ball (0 : Euc 2) 1 ∈ nhds x₀ := by
    refine (Metric.isOpen_ball.preimage (continuous_id.add continuous_const)).mem_nhds ?_
    change (x₀ + d) ∈ Metric.ball (0 : Euc 2) 1
    have hsum : x₀ + d = y₀ := add_sub_cancel x₀ y₀
    rwa [hsum]
  filter_upwards [hmem] with x hx
  obtain ⟨m, n, hm, hn⟩ := (quot2_eq_iff (c + y₀) x₀).mp hq
  have heq : quot2 x = quot2 (c + (x + d)) := by
    rw [quot2_eq_iff]
    exact ⟨-m, -n,
      by simp only [PiLp.add_apply, hd0, Int.cast_neg] at hm ⊢; linarith,
      by simp only [PiLp.add_apply, hd1, Int.cast_neg] at hn ⊢; linarith⟩
  rw [heq, torusChart_apply_quot2 c (x + d) hx]

lemma contMDiff_quot2 : ContMDiff (𝓡 2) (𝓡 2) ∞ quot2 := by
  intro x₀
  rw [contMDiffAt_iff]
  refine ⟨continuous_quot2.continuousAt, ?_⟩
  obtain ⟨d, hd⟩ := quot2_chart_locally_add x₀
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hd).contDiffWithinAt

lemma mfderiv_quot2 (x₀ : Euc 2) :
    mfderiv (𝓡 2) (𝓡 2) quot2 x₀ = ContinuousLinearMap.id ℝ (Euc 2) := by
  have hmd : MDifferentiableAt (𝓡 2) (𝓡 2) quot2 x₀ :=
    contMDiff_quot2.mdifferentiableAt infty_ne_zero
  obtain ⟨d, hd⟩ := quot2_chart_locally_add x₀
  have hfd := (((hasFDerivAt_id (𝕜 := ℝ) x₀).add_const d).congr_of_eventuallyEq hd).fderiv
  have hdef : mfderiv (𝓡 2) (𝓡 2) quot2 x₀ =
      fderiv ℝ (fun x => torusChart (liftT2 (quot2 x₀)) (quot2 x)) x₀ := by
    simp only [mfderiv, hmd, ↓reduceIte, writtenInExtChartAt, extChartAt,
      OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id, fderivWithin_univ,
      Function.comp_def, id_eq, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply]
    rfl
  rw [hdef, hfd]

lemma contMDiff_from_t2 {E' H' Y : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y]
    [ChartedSpace H' Y] {F : T2 → Y} (hF : ContMDiff (𝓡 2) J ∞ (F ∘ quot2)) :
    ContMDiff (𝓡 2) J ∞ F := by
  intro q
  let c := liftT2 q
  have hchart : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chartAt (Euc 2) q) q :=
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞) (x := q)).contMDiffAt
      ((chartAt (Euc 2) q).open_source.mem_nhds (mem_chart_source (Euc 2) q))
  have hsub : ContMDiffAt (𝓡 2) J ∞ (fun x : Euc 2 => F (quot2 (c + x))) (chartAt (Euc 2) q q) :=
    hF.contMDiffAt.comp (chartAt (Euc 2) q q)
      ((contDiff_const.add contDiff_id).contMDiff.contMDiffAt)
  refine (hsub.comp q hchart).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (Euc 2) q).open_source.mem_nhds (mem_chart_source (Euc 2) q)] with q' hq'
  exact congrArg F ((chartAt (Euc 2) q).left_inv hq').symm

lemma contMDiff_prod_t2 {E' H' Y : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y]
    [ChartedSpace H' Y] {F : ℝ × T2 → Y}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) J ∞ (fun tx : ℝ × Euc 2 => F (tx.1, quot2 tx.2))) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) J ∞ F := by
  intro ⟨t, q⟩
  let c := liftT2 q
  have hcq : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chartAt (Euc 2) q) q :=
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞) (x := q)).contMDiffAt
      ((chartAt (Euc 2) q).open_source.mem_nhds (mem_chart_source (Euc 2) q))
  have hchart : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun tq : ℝ × T2 => (tq.1, chartAt (Euc 2) q tq.2)) (t, q) :=
    contMDiffAt_fst.prodMk (hcq.comp (t, q) contMDiffAt_snd)
  have hshift : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun tx : ℝ × Euc 2 => (tx.1, c + tx.2)) :=
    contMDiff_fst.prodMk ((contDiff_const.add contDiff_id).contMDiff.comp contMDiff_snd)
  refine ((hF.comp hshift).contMDiffAt.comp (t, q) hchart).congr_of_eventuallyEq ?_
  have hopen : Set.univ ×ˢ (chartAt (Euc 2) q).source ∈ nhds (t, q) :=
    prod_mem_nhds Filter.univ_mem
      ((chartAt (Euc 2) q).open_source.mem_nhds (mem_chart_source (Euc 2) q))
  filter_upwards [hopen] with tq htq
  exact congrArg (fun z => F (tq.1, z)) ((chartAt (Euc 2) q).left_inv htq.2).symm

/-! ## Section 3: Geodesics and exponential map on `(S³, roundMetric)` -/

lemma is_const_on_Icc_of_deriv_zero {f : ℝ → ℝ} (hcont : ContinuousOn f (Set.Icc 0 1))
    (hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f 0 x) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    f τ = f 0 := by
  have h1 := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc (0 : ℝ) 1) hcont
    (fun x hx => (hd x (by rwa [interior_Icc] at hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => le_of_eq (hd x (by rwa [interior_Icc] at hx)).deriv) 0 (by simp) τ hτ
  have h2 := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (0 : ℝ) 1) hcont
    (fun x hx => (hd x (by rwa [interior_Icc] at hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => ge_of_eq (hd x (by rwa [interior_Icc] at hx)).deriv) 0 (by simp) τ hτ
  linarith [h1 hτ.1, h2 hτ.1]

lemma contDiffAt_of_prod_contMDiffAt {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {f : E₁ × E₂ → E₃} {p : E₁ × E₂}
    (hf : ContMDiffAt (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₃) ∞ f p) :
    ContDiffAt ℝ ∞ f p := by
  rw [contMDiffAt_iff] at hf
  exact (hf.2.congr (fun _ _ => rfl) rfl).contDiffAt (by simp)

lemma contMDiff_prod_of_contDiff {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {f : E₁ × E₂ → E₃} (hf : ContDiff ℝ ∞ f) :
    ContMDiff (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₃) ∞ f := fun p => by
  rw [contMDiffAt_iff]
  exact ⟨hf.continuous.continuousAt, hf.contDiffAt.contDiffWithinAt.congr (fun _ _ => rfl) rfl⟩

lemma contMDiffOn_prod_of_contDiffOn {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {f : E₁ × E₂ → E₃} {s : Set (E₁ × E₂)} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    ContMDiffOn (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₃) ∞ f s := fun p hp => by
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [contMDiffAt_iff]
  have ha : ContDiffAt ℝ ∞ f p := (hf p hp).contDiffAt (hs.mem_nhds hp)
  exact ⟨ha.continuousAt, ha.contDiffWithinAt.congr (fun _ _ => rfl) rfl⟩

lemma hasDerivAt_prodMk {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : ℝ → E₁} {g : ℝ → E₂}
    {f' : E₁} {g' : E₂} {x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => (f t, g t)) (f', g') x :=
  by simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

lemma hasDerivAt_fst_slice {E₂ E₃ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] {f : ℝ × E₂ → E₃} {r : ℝ} {y : E₂}
    (hf : DifferentiableAt ℝ f (r, y)) :
    HasDerivAt (fun u => f (u, y)) (fderiv ℝ f (r, y) (1, 0)) r :=
  hf.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_prodMk (hasDerivAt_id' r) (hasDerivAt_const r y))

lemma hasDerivAt_snd_slice {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {f : ℝ × ℝ → E₃} {r τ : ℝ} (hf : DifferentiableAt ℝ f (r, τ)) :
    HasDerivAt (fun θ => f (r, θ)) (fderiv ℝ f (r, τ) (0, 1)) τ :=
  hf.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_prodMk (hasDerivAt_const τ r) (hasDerivAt_id' τ))

lemma mixed_partials_comm {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {f : ℝ × ℝ → E₃} {r₀ τ₀ : ℝ} (hf : ∀ᶠ q in nhds (r₀, τ₀), ContDiffAt ℝ ∞ f q) :
    deriv (fun r => deriv (fun θ => f (r, θ)) τ₀) r₀ =
      deriv (fun θ => deriv (fun r => f (r, θ)) r₀) τ₀ := by
  have hf0 : ContDiffAt ℝ ∞ f (r₀, τ₀) := hf.self_of_nhds
  have hf2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (r₀, τ₀)) (r₀, τ₀) :=
    ((hf0.fderiv_right (m := ∞) infty_add_one_le).differentiableAt infty_ne_zero).hasFDerivAt
  have h1 : HasDerivAt (fun r => fderiv ℝ f (r, τ₀) (0, 1))
      ((fderiv ℝ (fderiv ℝ f) (r₀, τ₀) (1, 0)) (0, 1)) r₀ :=
    (ContinuousLinearMap.apply ℝ E₃ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt r₀
      (hf2.comp_hasDerivAt r₀
        (hasDerivAt_prodMk (hasDerivAt_id' r₀) (hasDerivAt_const r₀ τ₀)))
  have h2 : HasDerivAt (fun θ => fderiv ℝ f (r₀, θ) (1, 0))
      ((fderiv ℝ (fderiv ℝ f) (r₀, τ₀) (0, 1)) (1, 0)) τ₀ :=
    (ContinuousLinearMap.apply ℝ E₃ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt τ₀
      (hf2.comp_hasDerivAt τ₀
        (hasDerivAt_prodMk (hasDerivAt_const τ₀ r₀) (hasDerivAt_id' τ₀)))
  have hev1 : (fun r => deriv (fun θ => f (r, θ)) τ₀) =ᶠ[nhds r₀]
      fun r => fderiv ℝ f (r, τ₀) (0, 1) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hf] with r hr
    exact (hasDerivAt_snd_slice (hr.differentiableAt infty_ne_zero)).deriv
  have hev2 : (fun θ => deriv (fun r => f (r, θ)) r₀) =ᶠ[nhds τ₀]
      fun θ => fderiv ℝ f (r₀, θ) (1, 0) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hf] with θ hθ
    exact (hasDerivAt_fst_slice (hθ.differentiableAt infty_ne_zero)).deriv
  have hsymm : (fderiv ℝ (fderiv ℝ f) (r₀, τ₀) (1, 0)) (0, 1) =
      (fderiv ℝ (fderiv ℝ f) (r₀, τ₀) (0, 1)) (1, 0) :=
    hf0.isSymmSndFDerivAt minSmooth_two_le_infty (1, 0) (0, 1)
  exact (h1.congr_of_eventuallyEq hev1).deriv.trans (hsymm.trans
    (h2.congr_of_eventuallyEq hev2).deriv.symm)

lemma roundMetric_curve_speed (t : ℝ) {γ : ℝ → S3} {τ : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ τ) :
    let w := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ τ (1 : ℝ)
    roundMetric.inner t (γ τ) w w = ‖deriv (incS3 ∘ γ) τ‖ ^ 2 := by
  intro w
  have hw : dInc (γ τ) w = deriv (incS3 ∘ γ) τ := by
    have h2 : MDifferentiableAt (𝓡 3) (𝓡 4) incS3 (γ τ) :=
      contMDiff_incS3.mdifferentiableAt infty_ne_zero
    have hcomp := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp τ h2 hγ)
    rw [mfderiv_eq_fderiv] at hcomp
    exact hcomp.symm
  change @inner ℝ (Euc 4) _ (dInc (γ τ) w) (dInc (γ τ) w) = ‖deriv (incS3 ∘ γ) τ‖ ^ 2
  rw [hw, real_inner_self_eq_norm_sq]

lemma contMDiff_toS3 {E' H' X : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace X]
    [ChartedSpace H' X] [IsManifold I' ∞ X] {f : X → Euc 4} (hf : ContMDiff I' (𝓡 4) ∞ f)
    (hmem : ∀ x, f x ∈ Metric.sphere (0 : Euc 4) 1) :
    ContMDiff I' (𝓡 3) ∞ (fun x => (⟨f x, hmem x⟩ : S3)) :=
  ContMDiff.codRestrict_sphere (E := Euc 4) (n := 3) hf hmem

lemma contMDiffOn_toS3 {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    {s : Set (ℝ × E')} (hs : IsOpen s) {f : ℝ × E' → Euc 4}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E')) (𝓡 4) ∞ f s)
    (hmem : ∀ x, f x ∈ Metric.sphere (0 : Euc 4) 1) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E')) (𝓡 3) ∞ (fun x => (⟨f x, hmem x⟩ : S3)) s := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs x hx
  let a : ℝ := r / 2
  have ha : 0 < a := half_pos hr
  let q : ℝ × E' → ℝ := fun w => w.1 ^ 2 + ‖w.2‖ ^ 2
  have hq_nn : ∀ w, 0 ≤ q w := fun w => by positivity
  have hq_sm : ContDiff ℝ ∞ q :=
    (contDiff_fst.pow 2).add ((contDiff_norm_sq ℝ).comp contDiff_snd)
  let ρ : ℝ × E' → ℝ × E' := fun w => x + (a / Real.sqrt (a ^ 2 + q w)) • w
  have hρ_sm : ContDiff ℝ ∞ ρ :=
    contDiff_const.add ((contDiff_const.div
      (contDiff_iff_contDiffAt.mpr fun w =>
        (contDiffAt_const.add hq_sm.contDiffAt).sqrt (by nlinarith [hq_nn w]))
      (fun w => (Real.sqrt_pos.mpr (by nlinarith [hq_nn w])).ne')).smul contDiff_id)
  have hρ_mem : ∀ w, ρ w ∈ s := fun w => by
    apply hball
    have hden : 0 < Real.sqrt (a ^ 2 + q w) := Real.sqrt_pos.mpr (by nlinarith [hq_nn w])
    have hc_pos : 0 < a / Real.sqrt (a ^ 2 + q w) := div_pos ha hden
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hc_pos.le, Prod.norm_def, mul_max_of_nonneg _ _ hc_pos.le]
    have har : a < r := half_lt_self hr
    have h1 : a / Real.sqrt (a ^ 2 + q w) * ‖w.1‖ < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      have hle : ‖w.1‖ ≤ Real.sqrt (a ^ 2 + q w) := by
        rw [← Real.sqrt_sq (norm_nonneg w.1)]
        exact Real.sqrt_le_sqrt (by
          have : ‖w.1‖ ^ 2 = w.1 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg w.1, sq_nonneg ‖w.2‖, sq_nonneg a])
      nlinarith [mul_le_mul_of_nonneg_left hle ha.le]
    have h2 : a / Real.sqrt (a ^ 2 + q w) * ‖w.2‖ < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      have hle : ‖w.2‖ ≤ Real.sqrt (a ^ 2 + q w) := by
        rw [← Real.sqrt_sq (norm_nonneg w.2)]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w.1, sq_nonneg a])
      nlinarith [mul_le_mul_of_nonneg_left hle ha.le]
    exact max_lt h1 h2
  have hfρ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E')) (𝓡 4) ∞ (fun w => f (ρ w)) :=
    contMDiff_prod_of_contDiff (contDiff_iff_contDiffAt.mpr fun w =>
      (contDiffAt_of_prod_contMDiffAt
        ((hf (ρ w) (hρ_mem w)).contMDiffAt (hs.mem_nhds (hρ_mem w)))).comp w hρ_sm.contDiffAt)
  have hcod : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E')) (𝓡 3) ∞
      (fun w => (⟨f (ρ w), hmem (ρ w)⟩ : S3)) :=
    contMDiff_toS3 (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E')) hfρ (fun w => hmem (ρ w))
  let σ : ℝ × E' → ℝ × E' := fun y => (a / Real.sqrt (a ^ 2 - q (y - x))) • (y - x)
  have hqx : q (x - x) = 0 := by simp [q]
  have hσ_sm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E')) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E')) ∞ σ x := by
    have hsub : ContDiffAt ℝ ∞ (fun y => a ^ 2 - q (y - x)) x :=
      contDiffAt_const.sub (hq_sm.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const))
    have hpos : 0 < a ^ 2 - q (x - x) := by rw [hqx, sub_zero]; exact sq_pos_of_pos ha
    have hcd : ContDiffAt ℝ ∞ σ x :=
      (contDiffAt_const.div (hsub.sqrt hpos.ne') (Real.sqrt_pos.mpr hpos).ne').smul
        (contDiffAt_id.sub contDiffAt_const)
    rw [contMDiffAt_iff]
    exact ⟨hcd.continuousAt, hcd.contDiffWithinAt.congr (fun _ _ => rfl) rfl⟩
  have hopen_q : {y : ℝ × E' | q (y - x) < a ^ 2} ∈ nhds x :=
    (isOpen_lt (hq_sm.continuous.comp (continuous_id.sub continuous_const))
      continuous_const).mem_nhds (by change q (x - x) < a ^ 2; rw [hqx]; exact sq_pos_of_pos ha)
  refine (((hcod (σ x)).comp x hσ_sm).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hopen_q] with y hy
  have hpos : 0 < a ^ 2 - q (y - x) := sub_pos.mpr hy
  have hqσ : a ^ 2 + q (σ y) = a ^ 4 / (a ^ 2 - q (y - x)) := by
    have hsc : q (σ y) = (a / Real.sqrt (a ^ 2 - q (y - x))) ^ 2 * q (y - x) := by
      simp only [q, σ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs]
      rw [mul_pow, mul_pow, sq_abs]; ring
    have hdp : (a / Real.sqrt (a ^ 2 - q (y - x))) ^ 2 = a ^ 2 / (a ^ 2 - q (y - x)) := by
      rw [div_pow, Real.sq_sqrt hpos.le]
    rw [hsc, hdp]
    have hne' : a ^ 2 - q (y - x) ≠ 0 := hpos.ne'
    field_simp [hne']; ring
  have hcoeff : a / Real.sqrt (a ^ 2 + q (σ y)) * (a / Real.sqrt (a ^ 2 - q (y - x))) = 1 := by
    rw [hqσ, Real.sqrt_div (by positivity), show a ^ 4 = (a ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    have hsne : Real.sqrt (a ^ 2 - q (y - x)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hane : a ≠ 0 := ha.ne'
    field_simp [hsne, hane]
  have hρσ : ρ (σ y) = y := by
    simp only [ρ, σ, smul_smul, hcoeff, one_smul, add_sub_cancel]
  exact Subtype.ext (congrArg f hρσ.symm)

lemma isExpMapTo_s3_iff (t : ℝ) (p : S3) (ν : TangentSpace (𝓡 3) p)
    (hν : ‖dInc p ν‖ = 1) (s : ℝ) (y : S3) :
    IsExpMapTo (roundMetric.inner t) p (s • ν) y ↔
      y.1 = Real.cos s • p.1 + Real.sin s • dInc p ν := by
  let c₀ : ℝ → Euc 4 := fun τ => Real.cos (τ * s) • p.1 + Real.sin (τ * s) • dInc p ν
  have hc₀_mem : ∀ τ, c₀ τ ∈ Metric.sphere (0 : Euc 4) 1 := by
    intro τ
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖c₀ τ‖ ^ 2 = 1 := by
      have horth1 : @inner ℝ (Euc 4) _ p.1 (dInc p ν) = 0 := dInc_orth p ν
      have horth2 : @inner ℝ (Euc 4) _ (dInc p ν) p.1 = 0 := by
        rw [real_inner_comm]; exact horth1
      rw [← real_inner_self_eq_norm_sq]
      simp only [c₀, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, horth1, horth2, real_inner_self_eq_norm_sq, s3_norm, hν, one_pow]
      linarith [Real.sin_sq_add_cos_sq (τ * s)]
    nlinarith [norm_nonneg (c₀ τ)]
  have hc₀_deriv : ∀ τ, HasDerivAt c₀
      (s • (-(Real.sin (τ * s)) • p.1 + Real.cos (τ * s) • dInc p ν)) τ := by
    intro τ
    have hmul : HasDerivAt (fun θ : ℝ => θ * s) s τ := by
      simpa using (hasDerivAt_id τ).mul_const s
    have h1 : HasDerivAt (fun θ => Real.cos (θ * s)) (-Real.sin (τ * s) * s) τ :=
      hmul.cos
    have h2 : HasDerivAt (fun θ => Real.sin (θ * s)) (Real.cos (τ * s) * s) τ :=
      hmul.sin
    refine ((h1.smul_const p.1).add (h2.smul_const (dInc p ν))).congr_deriv ?_
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hc₀_deriv2 : ∀ τ, HasDerivAt (deriv c₀) (-(s ^ 2) • c₀ τ) τ := by
    intro τ
    have heq : deriv c₀ = fun θ =>
        s • (-(Real.sin (θ * s)) • p.1 + Real.cos (θ * s) • dInc p ν) :=
      funext fun θ => (hc₀_deriv θ).deriv
    rw [heq]
    have hmul : HasDerivAt (fun θ : ℝ => θ * s) s τ := by
      simpa using (hasDerivAt_id τ).mul_const s
    have h1 : HasDerivAt (fun θ => -Real.sin (θ * s)) (-(Real.cos (τ * s) * s)) τ :=
      hmul.sin.neg
    have h2 : HasDerivAt (fun θ => Real.cos (θ * s)) (-Real.sin (τ * s) * s) τ :=
      hmul.cos
    refine (((h1.smul_const p.1).add (h2.smul_const (dInc p ν))).const_smul s).congr_deriv ?_
    ext i; simp only [c₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  constructor
  · -- Uniqueness of S³ geodesics
    rintro ⟨γ, h0, ⟨hγsm, hγvar⟩, hv, hy⟩
    let c : ℝ → Euc 4 := incS3 ∘ γ
    have hc_sm : ContDiff ℝ ∞ c := (contMDiff_incS3.comp hγsm).contDiff
    have hc0 : c 0 = p.1 := congrArg Subtype.val h0
    have hcd0 : deriv c 0 = s • dInc p ν := by
      subst h0
      have hv' : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ) = s • ν := hv
      have h2 : MDifferentiableAt (𝓡 3) (𝓡 4) incS3 (γ 0) :=
        contMDiff_incS3.mdifferentiableAt infty_ne_zero
      have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0 := hγsm.mdifferentiableAt infty_ne_zero
      have hcomp := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp 0 h2 h1)
      rw [mfderiv_eq_fderiv] at hcomp
      have := congrArg (dInc (γ 0)) hv'
      rw [map_smul] at this
      exact hcomp.trans this
    have hc_norm : ∀ τ, ‖c τ‖ = 1 := fun τ => s3_norm (γ τ)
    have hc_orth : ∀ τ, @inner ℝ (Euc 4) _ (c τ) (deriv c τ) = 0 := by
      intro τ
      have h := (hc_sm.differentiable infty_ne_zero τ).hasDerivAt
      have hd : HasDerivAt (fun θ => @inner ℝ (Euc 4) _ (c θ) (c θ))
          (2 * @inner ℝ (Euc 4) _ (c τ) (deriv c τ)) τ :=
        (h.inner ℝ h).congr_deriv (by
          change @inner ℝ (Euc 4) _ (c τ) (deriv c τ) +
            @inner ℝ (Euc 4) _ (deriv c τ) (c τ) = _
          rw [real_inner_comm (deriv c τ) (c τ)]; ring)
      have hconst : (fun θ => @inner ℝ (Euc 4) _ (c θ) (c θ)) = fun _ => (1 : ℝ) :=
        funext fun θ => s3_inner_self (γ θ)
      rw [hconst] at hd
      have := hd.unique (hasDerivAt_const τ 1)
      linarith
    have hc_orth2 : ∀ τ, @inner ℝ (Euc 4) _ (c τ) (deriv (deriv c) τ) = -‖deriv c τ‖ ^ 2 := by
      intro τ
      have h1 : HasDerivAt c (deriv c τ) τ := (hc_sm.differentiable infty_ne_zero τ).hasDerivAt
      have h2 : HasDerivAt (deriv c) (deriv (deriv c) τ) τ :=
        ((hc_sm.iterate_deriv 1).differentiable infty_ne_zero τ).hasDerivAt
      have hd := h1.inner ℝ h2
      have hconst : (fun θ => @inner ℝ (Euc 4) _ (c θ) (deriv c θ)) = fun _ => (0 : ℝ) :=
        funext hc_orth
      rw [hconst] at hd
      have h0eq := hd.unique (hasDerivAt_const τ 0)
      have hsum : @inner ℝ (Euc 4) _ (c τ) (deriv (deriv c) τ) +
          @inner ℝ (Euc 4) _ (deriv c τ) (deriv c τ) = 0 := h0eq
      rw [real_inner_self_eq_norm_sq] at hsum
      linarith
    -- Euler-Lagrange equation: c'' + ‖c'‖² • c = 0 on [0, 1]
    let acc : ℝ → Euc 4 := fun τ => deriv (deriv c) τ + (‖deriv c τ‖ ^ 2) • c τ
    have hacc_cont : Continuous acc :=
      ((hc_sm.iterate_deriv 2).continuous).add
        (((hc_sm.iterate_deriv 1).continuous.norm.pow 2).smul hc_sm.continuous)
    have hacc_zero : ∀ τ ∈ Set.Icc (0 : ℝ) 1, acc τ = 0 := by
      have hopen : ∀ τ₀ ∈ Set.Ioo (0 : ℝ) 1, acc τ₀ = 0 := by
        intro τ₀ hτ₀
        by_contra hne
        have hpos : 0 < @inner ℝ (Euc 4) _ (acc τ₀) (acc τ₀) := real_inner_self_pos.mpr hne
        have hcont_in : Continuous (fun τ => @inner ℝ (Euc 4) _ (acc τ₀) (acc τ)) :=
          continuous_const.inner hacc_cont
        obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp
          ((isOpen_lt continuous_const hcont_in).inter isOpen_Ioo) τ₀ ⟨hpos, hτ₀⟩
        let R := ρ / 2
        have hR : 0 < R := half_pos hρ
        let bump : ContDiffBump τ₀ := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
        let W : ℝ → Euc 4 := fun τ => (bump τ) • acc τ₀
        have hW_sm : ContDiff ℝ ∞ W := bump.contDiff.smul contDiff_const
        have hW_supp : ∀ τ, τ ∉ Metric.ball τ₀ R → W τ = 0 := fun τ hτ => by
          simp [W, bump.zero_of_le_dist (not_lt.mp hτ)]
        have hball_sub : Metric.ball τ₀ R ⊆ Set.Ioo (0 : ℝ) 1 := fun τ hτ =>
          (hρsub (Metric.ball_subset_ball (half_le_self hρ.le) hτ)).2
        have hW0 : W 0 = 0 := hW_supp 0 fun h => (lt_irrefl (0 : ℝ)) (hball_sub h).1
        have hW1 : W 1 = 0 := hW_supp 1 fun h => (lt_irrefl (1 : ℝ)) (hball_sub h).2
        let M : ℝ := ‖acc τ₀‖ + 1
        have hW_le : ∀ τ, ‖W τ‖ ≤ ‖acc τ₀‖ := fun τ => by
          rw [norm_smul, Real.norm_of_nonneg bump.nonneg]
          exact mul_le_of_le_one_left (norm_nonneg _) bump.le_one
        let δ : ℝ := 1 / (2 * M)
        have hδ : 0 < δ := by positivity
        have hnz : ∀ r ∈ Set.Ioo (-δ) δ, ∀ τ : ℝ, c τ + r • W τ ≠ 0 := by
          intro r hr τ h0'
          have h1 : |r| * ‖W τ‖ < 1 / 2 := by
            have hr' : |r| < δ := abs_lt.mpr hr
            have hM : 0 < M := by positivity
            calc |r| * ‖W τ‖ ≤ δ * ‖acc τ₀‖ :=
                  mul_le_mul hr'.le (hW_le τ) (norm_nonneg _) hδ.le
              _ < δ * M := mul_lt_mul_of_pos_left (by simp [M]) hδ
              _ = 1 / 2 := by simp only [δ]; field_simp
          have h2 : ‖c τ‖ ≤ ‖c τ + r • W τ‖ + ‖r • W τ‖ := by
            simpa using norm_sub_le (c τ + r • W τ) (r • W τ)
          rw [hc_norm τ, h0', norm_zero, zero_add, norm_smul, Real.norm_eq_abs] at h2
          linarith
        let G : ℝ × ℝ → Euc 4 := fun q =>
          if c q.2 + q.1 • W q.2 = 0 then c 0
          else (‖c q.2 + q.1 • W q.2‖)⁻¹ • (c q.2 + q.1 • W q.2)
        have hG_eq : ∀ q : ℝ × ℝ, q.1 ∈ Set.Ioo (-δ) δ →
            G q = (‖c q.2 + q.1 • W q.2‖)⁻¹ • (c q.2 + q.1 • W q.2) := fun q hq =>
          if_neg (hnz q.1 hq q.2)
        have hG_mem : ∀ q, G q ∈ Metric.sphere (0 : Euc 4) 1 := by
          intro q; by_cases h : c q.2 + q.1 • W q.2 = 0
          · simp [G, h, hc_norm 0]
          · simp only [G, h, ↓reduceIte, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
        let Γ : ℝ × ℝ → S3 := fun q => ⟨G q, hG_mem q⟩
        let H : ℝ × ℝ → Euc 4 := fun q => c q.2 + q.1 • W q.2
        have hH_sm : ContDiff ℝ ∞ H :=
          (hc_sm.comp contDiff_snd).add (contDiff_fst.smul (hW_sm.comp contDiff_snd))
        let K : ℝ × ℝ → Euc 4 := fun q => (‖H q‖)⁻¹ • H q
        have hK_sm : ∀ q : ℝ × ℝ, q.1 ∈ Set.Ioo (-δ) δ → ContDiffAt ℝ ∞ K q := fun q hq =>
          ((hH_sm.contDiffAt.norm ℝ (hnz q.1 hq q.2)).inv
            (norm_ne_zero_iff.mpr (hnz q.1 hq q.2))).smul hH_sm.contDiffAt
        have hG_sm : ContDiffOn ℝ ∞ G (Set.Ioo (-δ) δ ×ˢ Set.univ) := by
          have hopen' : IsOpen (Set.Ioo (-δ) δ ×ˢ (Set.univ : Set ℝ)) :=
            isOpen_Ioo.prod isOpen_univ
          intro q hq
          exact ((hK_sm q hq.1).congr_of_eventuallyEq (by
            filter_upwards [hopen'.mem_nhds hq] with z hz
            exact hG_eq z hz.1)).contDiffWithinAt
        have hΓ_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Γ
            (Set.Ioo (-δ) δ ×ˢ Set.Ioo (-δ) (1 + δ)) :=
          contMDiffOn_toS3 (isOpen_Ioo.prod isOpen_Ioo)
            (contMDiffOn_prod_of_contDiffOn (isOpen_Ioo.prod isOpen_Ioo)
              (hG_sm.mono (Set.prod_mono_right (Set.subset_univ _)))) hG_mem
        have hvar := hγvar Γ δ hδ hΓ_sm
          (fun τ _ => Subtype.ext (by
            have h0d : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
            exact (hG_eq (0, τ) h0d).trans
              (by simp only [zero_smul, add_zero, hc_norm τ, inv_one, one_smul]; rfl)))
          (fun r hr => ⟨Subtype.ext ((hG_eq (r, 0) hr).trans
              (by simp only [hW0, smul_zero, add_zero, hc_norm 0, inv_one, one_smul]; rfl)),
            Subtype.ext ((hG_eq (r, 1) hr).trans
              (by simp only [hW1, smul_zero, add_zero, hc_norm 1, inv_one, one_smul]; rfl))⟩)
        let Kt : ℝ → ℝ → Euc 4 := fun r τ => deriv (fun θ => K (r, θ)) τ
        have hKt_sm : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Kt q.1 q.2)
            (Set.Ioo (-δ) δ ×ˢ Set.univ) := by
          intro q hq
          have h1 : ContDiffAt ℝ ∞
              (fun z : ℝ × ℝ => fderiv ℝ K z ((0 : ℝ), (1 : ℝ))) q :=
            ((hK_sm q hq.1).fderiv_right (m := ∞) infty_add_one_le).clm_apply contDiffAt_const
          refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
          filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hq] with z hz
          exact (hasDerivAt_snd_slice ((hK_sm z hz.1).differentiableAt infty_ne_zero)).deriv
        let F : ℝ → ℝ → ℝ := fun r τ => ‖Kt r τ‖ ^ 2
        have hF_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2)
            (Set.Ioo (-δ) δ ×ˢ Set.univ) := by
          intro p hp
          have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Kt q.1 q.2) p :=
            (hKt_sm p hp).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
          have h2 : ContDiffAt ℝ ∞
              (fun q : ℝ × ℝ => @inner ℝ (Euc 4) _ (Kt q.1 q.2) (Kt q.1 q.2)) p :=
            h1.inner ℝ h1
          exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q =>
            (real_inner_self_eq_norm_sq (Kt q.1 q.2)).symm)).contDiffWithinAt
        let F' : ℝ → ℝ → ℝ := fun r τ => deriv (fun u => F u τ) r
        have hF'_cont : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2)
            (Set.Icc (-δ / 2) (δ / 2) ×ˢ Set.Icc (0 : ℝ) 1) := by
          have hsub : Set.Icc (-δ / 2) (δ / 2) ×ˢ Set.Icc (0 : ℝ) 1 ⊆
              Set.Ioo (-δ) δ ×ˢ Set.univ :=
            Set.prod_mono (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
              (Set.subset_univ _)
          intro p hp
          have hfa : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => F q.1 q.2) p :=
            (hF_sm p (hsub hp)).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds (hsub hp))
          have h1 : ContDiffAt ℝ ∞
              (fun q : ℝ × ℝ => fderiv ℝ (fun z : ℝ × ℝ => F z.1 z.2) q ((1 : ℝ), (0 : ℝ))) p :=
            (hfa.fderiv_right (m := ∞) infty_add_one_le).clm_apply contDiffAt_const
          refine (h1.continuousAt.congr ?_).continuousWithinAt
          filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds (hsub hp)] with q hq
          have hqa : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => F z.1 z.2) q :=
            (hF_sm q hq).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
          exact (hasDerivAt_fst_slice (hqa.differentiableAt infty_ne_zero)).deriv.symm
        obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont
        have hint_deriv : HasDerivAt (fun r => ∫ τ in Set.Icc (0 : ℝ) 1, F r τ)
            (∫ τ in Set.Icc (0 : ℝ) 1, F' 0 τ) 0 := by
          refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ : ℝ => B)
            (Metric.ball_mem_nhds 0 (half_pos hδ)) ?_ ?_ ?_ ?_ ?_ ?_).2
          · filter_upwards [Metric.ball_mem_nhds 0 (half_pos hδ)] with r hr
            have hr' : r ∈ Set.Ioo (-δ) δ := by
              rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt] at hr
              exact ⟨by linarith, by linarith⟩
            exact (hF_sm.continuousOn.comp (Continuous.prodMk_right r).continuousOn
              fun τ _ => ⟨hr', trivial⟩).aestronglyMeasurable measurableSet_Icc
          · exact (hF_sm.continuousOn.comp (Continuous.prodMk_right 0).continuousOn
              fun τ _ => ⟨by simp [hδ], trivial⟩).integrableOn_compact isCompact_Icc
          · exact (hF'_cont.comp (Continuous.prodMk_right 0).continuousOn
              fun τ hτ => ⟨⟨by linarith, by linarith⟩, hτ⟩).aestronglyMeasurable measurableSet_Icc
          · refine ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ r hr => ?_
            rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt] at hr
            exact hB (r, τ) ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hτ⟩
          · exact integrableOn_const (hs := measure_Icc_lt_top.ne)
          · refine ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ r hr => ?_
            rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt] at hr
            have hq : (r, τ) ∈ Set.Ioo (-δ) δ ×ˢ (Set.univ : Set ℝ) :=
              ⟨⟨by linarith, by linarith⟩, trivial⟩
            have hqa : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => F z.1 z.2) (r, τ) :=
              (hF_sm (r, τ) hq).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
            have hd := hasDerivAt_fst_slice (hqa.differentiableAt infty_ne_zero)
            exact hd.congr_deriv hd.deriv.symm
        have hint_eq : HasDerivAt (fun r => ∫ τ in Set.Icc (0 : ℝ) 1, F r τ) 0 0 := by
          refine hvar.congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioo.mem_nhds (by simp [hδ] : (0 : ℝ) ∈ Set.Ioo (-δ) δ)] with r hr
          refine setIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
          have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun θ => Γ (r, θ)) τ := by
            have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Γ (r, τ) :=
              (hΓ_sm (r, τ) ⟨hr, by linarith [hτ.1], by linarith [hτ.2]⟩).contMDiffAt
                ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hr, by linarith [hτ.1], by linarith [hτ.2]⟩)
            exact (h1.comp τ (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt infty_ne_zero
          have hsp := roundMetric_curve_speed t hmd
          have hceq : incS3 ∘ (fun θ => Γ (r, θ)) = fun θ => K (r, θ) :=
            funext fun θ => hG_eq (r, θ) hr
          simpa [F, Kt, hceq] using hsp.symm
        have hzero_int : ∫ τ in Set.Icc (0 : ℝ) 1, F' 0 τ = 0 := hint_deriv.unique hint_eq
        -- Compute F' 0 τ = 2 * ⟪(W⊥)', c'⟫ where W⊥ τ = W τ - ⟪c τ, W τ⟫ • c τ
        let Wp : ℝ → Euc 4 := fun τ => W τ - (@inner ℝ (Euc 4) _ (c τ) (W τ)) • c τ
        have hWp_sm : ContDiff ℝ ∞ Wp :=
          hW_sm.sub ((hc_sm.inner ℝ hW_sm).smul hc_sm)
        have hKr0 : ∀ τ, HasDerivAt (fun r => K (r, τ)) (Wp τ) 0 := by
          intro τ
          have hHr : HasDerivAt (fun r => H (r, τ)) (W τ) 0 := by
            simpa [H] using ((hasDerivAt_id (0 : ℝ)).smul_const (W τ)).const_add (c τ)
          have hH0 : H (0, τ) = c τ := by simp [H]
          have hH0i : @inner ℝ (Euc 4) _ (H (0, τ)) (H (0, τ)) = 1 := by
            rw [hH0]; exact s3_inner_self (γ τ)
          have hH0n : ‖H (0, τ)‖ = 1 := by rw [hH0, hc_norm]
          have hn2 : HasDerivAt (fun r => @inner ℝ (Euc 4) _ (H (r, τ)) (H (r, τ)))
              (2 * @inner ℝ (Euc 4) _ (c τ) (W τ)) 0 :=
            (hHr.inner ℝ hHr).congr_deriv (by
              change @inner ℝ (Euc 4) _ (H (0, τ)) (W τ) +
                @inner ℝ (Euc 4) _ (W τ) (H (0, τ)) = _
              rw [hH0, real_inner_comm (W τ) (c τ)]; ring)
          have hn1 : HasDerivAt (fun r => ‖H (r, τ)‖) (@inner ℝ (Euc 4) _ (c τ) (W τ)) 0 := by
            have heq : (fun r => ‖H (r, τ)‖) =
                fun r => Real.sqrt (@inner ℝ (Euc 4) _ (H (r, τ)) (H (r, τ))) :=
              funext fun r => by rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
            rw [heq]
            exact ((Real.hasDerivAt_sqrt (by linarith)).comp 0 hn2).congr_deriv
              (by rw [hH0i, Real.sqrt_one]; ring)
          have hinv : HasDerivAt (fun r => (‖H (r, τ)‖)⁻¹)
              (-@inner ℝ (Euc 4) _ (c τ) (W τ)) 0 :=
            (hn1.inv (by linarith)).congr_deriv (by rw [hH0n]; ring)
          exact (hinv.smul hHr).congr_deriv (by
            have hcn : ‖c τ‖ = 1 := hc_norm τ
            simp only [Wp, hH0, hcn, inv_one, one_smul, neg_smul, sub_eq_add_neg])
        have hF'0 : ∀ τ, F' 0 τ = 2 * @inner ℝ (Euc 4) _ (deriv Wp τ) (deriv c τ) := by
          intro τ
          have hp0 : ((0 : ℝ), τ) ∈ Set.Ioo (-δ) δ ×ˢ (Set.univ : Set ℝ) :=
            ⟨by simp [hδ], trivial⟩
          have hcomm : deriv (fun r => Kt r τ) 0 = deriv Wp τ := by
            have hWpeq : Wp = fun θ => deriv (fun r => K (r, θ)) 0 :=
              funext fun θ => (hKr0 θ).deriv.symm
            rw [hWpeq]
            refine mixed_partials_comm ?_
            filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hp0] with q hq
            exact hK_sm q hq.1
          have hKt_diff : HasDerivAt (fun r => Kt r τ) (deriv Wp τ) 0 := by
            have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Kt q.1 q.2) (0, τ) :=
              (hKt_sm (0, τ) hp0).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp0)
            have hd := hasDerivAt_fst_slice (h1.differentiableAt infty_ne_zero)
            exact hd.congr_deriv (hd.deriv.symm.trans hcomm)
          have hKt0 : Kt 0 τ = deriv c τ := by
            have : (fun θ => K (0, θ)) = c := funext fun θ => by simp [K, H, hc_norm]
            simp [Kt, this]
          have hFd : HasDerivAt (fun r => F r τ)
              (2 * @inner ℝ (Euc 4) _ (deriv Wp τ) (deriv c τ)) 0 := by
            have heq : (fun r => F r τ) = fun r => @inner ℝ (Euc 4) _ (Kt r τ) (Kt r τ) :=
              funext fun r => (real_inner_self_eq_norm_sq _).symm
            rw [heq]
            exact (hKt_diff.inner ℝ hKt_diff).congr_deriv (by
              change @inner ℝ (Euc 4) _ (Kt 0 τ) (deriv Wp τ) +
                @inner ℝ (Euc 4) _ (deriv Wp τ) (Kt 0 τ) = _
              rw [hKt0, real_inner_comm (deriv c τ) (deriv Wp τ)]; ring)
          exact hFd.deriv
        have hibp : ∫ τ in Set.Icc (0 : ℝ) 1, F' 0 τ =
            -2 * ∫ τ in Set.Icc (0 : ℝ) 1, (bump τ) * @inner ℝ (Euc 4) _ (acc τ₀) (acc τ) := by
          have hprod : ∀ τ, HasDerivAt (fun θ => 2 * @inner ℝ (Euc 4) _ (Wp θ) (deriv c θ))
              (F' 0 τ + 2 * @inner ℝ (Euc 4) _ (Wp τ) (deriv (deriv c) τ)) τ := by
            intro τ
            have h1 : HasDerivAt Wp (deriv Wp τ) τ :=
              (hWp_sm.differentiable infty_ne_zero τ).hasDerivAt
            have h2 : HasDerivAt (deriv c) (deriv (deriv c) τ) τ :=
              ((hc_sm.iterate_deriv 1).differentiable infty_ne_zero τ).hasDerivAt
            exact ((h1.inner ℝ h2).const_mul 2).congr_deriv (by
              change 2 * (@inner ℝ (Euc 4) _ (Wp τ) (deriv (deriv c) τ) +
                @inner ℝ (Euc 4) _ (deriv Wp τ) (deriv c τ)) = _
              rw [hF'0 τ]; ring)
          have hi1 : IntervalIntegrable (F' 0) volume 0 1 :=
            (((hWp_sm.iterate_deriv 1).continuous.inner (hc_sm.iterate_deriv 1).continuous
              |>.const_mul 2).congr fun τ => (hF'0 τ).symm).intervalIntegrable 0 1
          have hi2 : IntervalIntegrable
              (fun τ => 2 * @inner ℝ (Euc 4) _ (Wp τ) (deriv (deriv c) τ)) volume 0 1 :=
            ((hWp_sm.continuous.inner (hc_sm.iterate_deriv 2).continuous).const_mul 2)
              |>.intervalIntegrable 0 1
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun τ _ => hprod τ) (hi1.add hi2)
          have hWp0 : Wp 0 = 0 := by simp [Wp, hW0]
          have hWp1 : Wp 1 = 0 := by simp [Wp, hW1]
          rw [hWp0, hWp1] at hftc
          simp only [inner_zero_left, mul_zero, sub_self] at hftc
          rw [intervalIntegral.integral_add hi1 hi2] at hftc
          rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
            ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
          have hpt : ∀ τ, @inner ℝ (Euc 4) _ (Wp τ) (deriv (deriv c) τ) =
              (bump τ) * @inner ℝ (Euc 4) _ (acc τ₀) (acc τ) := by
            intro τ
            have horth2' : @inner ℝ (Euc 4) _ (c τ) (deriv (deriv c) τ) = -‖deriv c τ‖ ^ 2 :=
              hc_orth2 τ
            have hcn2 : @inner ℝ (Euc 4) _ (c τ) (c τ) = 1 := by
              rw [real_inner_self_eq_norm_sq, hc_norm τ, one_pow]
            have hda : deriv (deriv c) τ = acc τ - ‖deriv c τ‖ ^ 2 • c τ := by simp [acc]
            have hca : @inner ℝ (Euc 4) _ (c τ) (acc τ) = 0 := by
              simp only [acc, inner_add_right, inner_smul_right, horth2', hcn2]; ring
            have hac : @inner ℝ (Euc 4) _ (acc τ₀) (c τ) =
                @inner ℝ (Euc 4) _ (c τ) (acc τ₀) := real_inner_comm _ _
            rw [hda]
            simp only [Wp, W, inner_sub_left, inner_sub_right, inner_smul_left,
              inner_smul_right, conj_trivial, hac, hca, hcn2]
            ring
          have hrew : (∫ τ in (0 : ℝ)..1, 2 * @inner ℝ (Euc 4) _ (Wp τ) (deriv (deriv c) τ)) =
              2 * ∫ τ in Set.Icc (0 : ℝ) 1, (bump τ) * @inner ℝ (Euc 4) _ (acc τ₀) (acc τ) := by
            rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
              ← intervalIntegral.integral_of_le (zero_le_one' ℝ),
              ← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun τ _ => by rw [hpt τ]
          linarith
        have hint_pos : 0 < ∫ τ in Set.Icc (0 : ℝ) 1,
            (bump τ) * @inner ℝ (Euc 4) _ (acc τ₀) (acc τ) := by
          let gfn : ℝ → ℝ := fun τ => (bump τ) * @inner ℝ (Euc 4) _ (acc τ₀) (acc τ)
          have hg_cont : Continuous gfn := bump.continuous.mul hcont_in
          have hg_nn : ∀ τ, 0 ≤ gfn τ := fun τ => by
            by_cases h : τ ∈ Metric.ball τ₀ R
            · exact mul_nonneg bump.nonneg
                (hρsub (Metric.ball_subset_ball (half_le_self hρ.le) h)).1.le
            · simp [gfn, bump.zero_of_le_dist (not_lt.mp h)]
          have hg_pos : 0 < gfn τ₀ := by
            have hb0 : bump τ₀ = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self
              (half_pos hR).le)
            simpa [gfn, hb0] using hpos
          rw [integral_pos_iff_support_of_nonneg_ae
            (ae_of_all _ hg_nn) (hg_cont.continuousOn.integrableOn_compact isCompact_Icc)]
          obtain ⟨η, hη, hηsub⟩ := Metric.isOpen_iff.mp
            ((isOpen_lt continuous_const hg_cont).inter isOpen_Ioo) τ₀ ⟨hg_pos, hτ₀⟩
          have hsub : Set.Ioo (τ₀ - η) (τ₀ + η) ⊆ Function.support gfn ∩ Set.Icc 0 1 := by
            intro τ hτ
            have hm : τ ∈ Metric.ball τ₀ η := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.1, hτ.2]
            obtain ⟨h1, h2⟩ := hηsub hm
            exact ⟨ne_of_gt h1, Set.Ioo_subset_Icc_self h2⟩
          have hsub1 : Set.Ioo (τ₀ - η) (τ₀ + η) ⊆ Function.support gfn := fun τ hτ => (hsub hτ).1
          have hsub2 : Set.Ioo (τ₀ - η) (τ₀ + η) ⊆ Set.Icc 0 1 := fun τ hτ => (hsub hτ).2
          calc (0 : ENNReal) < volume (Set.Ioo (τ₀ - η) (τ₀ + η)) := by
                rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
            _ = (volume.restrict (Set.Icc 0 1)) (Set.Ioo (τ₀ - η) (τ₀ + η)) := by
                rw [MeasureTheory.Measure.restrict_apply isOpen_Ioo.measurableSet,
                  Set.inter_eq_left.mpr hsub2]
            _ ≤ (volume.restrict (Set.Icc 0 1)) (Function.support gfn) := measure_mono hsub1
        linarith
      intro τ hτ
      rcases eq_or_lt_of_le hτ.1 with rfl | h0'
      · have hlim : Filter.Tendsto acc (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx =>
            (hopen x hx).symm)
        have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; simp)
        exact tendsto_nhds_unique (hacc_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
      · rcases eq_or_lt_of_le hτ.2 with rfl | h1'
        · have hlim : Filter.Tendsto acc (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0) :=
            tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx =>
              (hopen x hx).symm)
          have : (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; simp)
          exact tendsto_nhds_unique
            (hacc_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
        · exact hopen τ ⟨h0', h1'⟩
    have hspeed : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖deriv c τ‖ ^ 2 = s ^ 2 := by
      have hd : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun θ => ‖deriv c θ‖ ^ 2) 0 τ := by
        intro τ hτ
        have h1 : HasDerivAt (deriv c) (deriv (deriv c) τ) τ :=
          ((hc_sm.iterate_deriv 1).differentiable infty_ne_zero τ).hasDerivAt
        have heq : (fun θ => ‖deriv c θ‖ ^ 2) =
            fun θ => @inner ℝ (Euc 4) _ (deriv c θ) (deriv c θ) :=
          funext fun θ => (real_inner_self_eq_norm_sq _).symm
        rw [heq]
        have haccτ : deriv (deriv c) τ = -(‖deriv c τ‖ ^ 2) • c τ :=
          by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left (hacc_zero τ (Set.Ioo_subset_Icc_self hτ))
        have horth' : @inner ℝ (Euc 4) _ (deriv c τ) (c τ) = 0 := by
          rw [real_inner_comm]; exact hc_orth τ
        exact (h1.inner ℝ h1).congr_deriv (by
          change @inner ℝ (Euc 4) _ (deriv c τ) (deriv (deriv c) τ) +
            @inner ℝ (Euc 4) _ (deriv (deriv c) τ) (deriv c τ) = 0
          rw [haccτ, inner_smul_right, inner_smul_left, hc_orth τ, horth']
          ring)
      have hcont : ContinuousOn (fun θ => ‖deriv c θ‖ ^ 2) (Set.Icc 0 1) :=
        ((hc_sm.iterate_deriv 1).continuous.norm.pow 2).continuousOn
      intro τ hτ
      have h0eq : ‖deriv c 0‖ ^ 2 = s ^ 2 := by
        rw [hcd0, norm_smul, Real.norm_eq_abs, hν, mul_one, sq_abs]
      rw [← h0eq]
      exact is_const_on_Icc_of_deriv_zero hcont hd hτ
    let u : ℝ → Euc 4 := fun τ => c τ - c₀ τ
    let u' : ℝ → Euc 4 := fun τ => deriv c τ - deriv c₀ τ
    have hu_d : ∀ τ, HasDerivAt u (u' τ) τ := fun τ =>
      ((hc_sm.differentiable infty_ne_zero τ).hasDerivAt).sub
        ((hc₀_deriv τ).congr_deriv (hc₀_deriv τ).deriv.symm)
    have hu'_d : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u' (-(s ^ 2) • u τ) τ := by
      intro τ hτ
      have hcd2 : HasDerivAt (deriv c) (-(s ^ 2) • c τ) τ := by
        have h : HasDerivAt (deriv c) (deriv (deriv c) τ) τ :=
          ((hc_sm.iterate_deriv 1).differentiable infty_ne_zero τ).hasDerivAt
        have haccτ : deriv (deriv c) τ = -(‖deriv c τ‖ ^ 2) • c τ :=
          by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left (hacc_zero τ hτ)
        rwa [haccτ, hspeed τ hτ] at h
      exact (hcd2.sub (hc₀_deriv2 τ)).congr_deriv (by simp only [u, smul_sub])
    let En : ℝ → ℝ := fun τ => @inner ℝ (Euc 4) _ (u' τ) (u' τ) +
      s ^ 2 * @inner ℝ (Euc 4) _ (u τ) (u τ)
    have hEn_d : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt En 0 τ := by
      intro τ hτ
      refine (((hu'_d τ hτ).inner ℝ (hu'_d τ hτ)).add
        (((hu_d τ).inner ℝ (hu_d τ)).const_mul (s ^ 2))).congr_deriv ?_
      change (@inner ℝ (Euc 4) _ (u' τ) (-(s ^ 2) • u τ) +
        @inner ℝ (Euc 4) _ (-(s ^ 2) • u τ) (u' τ)) +
        s ^ 2 * (@inner ℝ (Euc 4) _ (u τ) (u' τ) + @inner ℝ (Euc 4) _ (u' τ) (u τ)) = 0
      simp only [inner_smul_left, inner_smul_right, conj_trivial]
      rw [real_inner_comm (u τ) (u' τ)]
      ring
    have hEn_cont : ContinuousOn En (Set.Icc 0 1) :=
      fun τ hτ => (hEn_d τ hτ).continuousAt.continuousWithinAt
    have hEn0 : En 0 = 0 := by
      have hu0 : u 0 = 0 := by simp [u, c₀, hc0]
      have hu'0 : u' 0 = 0 := by simp [u', hcd0, (hc₀_deriv 0).deriv]
      simp [En, hu0, hu'0]
    have hEn_zero : ∀ τ ∈ Set.Icc (0 : ℝ) 1, En τ = 0 := fun τ hτ => by
      rw [← hEn0]
      exact is_const_on_Icc_of_deriv_zero hEn_cont
        (fun x hx => hEn_d x (Set.Ioo_subset_Icc_self hx)) hτ
    have hu1 : u 1 = 0 := by
      by_cases hs : s = 0
      · have hu'_zero : ∀ τ ∈ Set.Icc (0 : ℝ) 1, u' τ = 0 := fun τ hτ => by
          have h := hEn_zero τ hτ
          simp only [En, hs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
            add_zero, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h
          exact h
        have hu0 : u 0 = 0 := by simp [u, c₀, hc0]
        ext i
        have hci : u 1 i = u 0 i := is_const_on_Icc_of_deriv_zero
          (fun τ _ => ((EuclideanSpace.proj i).continuous.continuousAt.comp
            (hu_d τ).continuousAt).continuousWithinAt)
          (fun τ hτ => by
            have hd := (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt τ (hu_d τ)
            simpa [hu'_zero τ (Set.Ioo_subset_Icc_self hτ)] using hd)
          (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
        simp [hci, hu0]
      · have h := hEn_zero 1 (by simp)
        simp only [En, real_inner_self_eq_norm_sq] at h
        have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
        have : ‖u 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u' 1‖, sq_nonneg ‖u 1‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    have hc1 : c 1 = c₀ 1 := sub_eq_zero.mp hu1
    have hy' : c 1 = y.1 := congrArg Subtype.val hy
    rw [← hy', hc1]; simp [c₀]
  · intro hy
    have hc₀_sm : ContDiff ℝ ∞ c₀ :=
      ((Real.contDiff_cos.comp (contDiff_id.mul contDiff_const)).smul contDiff_const).add
        ((Real.contDiff_sin.comp (contDiff_id.mul contDiff_const)).smul contDiff_const)
    let γ : ℝ → S3 := fun τ => ⟨c₀ τ, hc₀_mem τ⟩
    have hγsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ := contMDiff_toS3 hc₀_sm.contMDiff hc₀_mem
    have h0 : γ 0 = p := Subtype.ext (by simp [γ, c₀])
    have h1 : γ 1 = y := Subtype.ext (by simp [γ, c₀, hy])
    refine ⟨γ, h0, ⟨hγsm, ?_⟩, ?_, h1⟩
    · intro Γ δ hδ hΓ_sm hΓ0 hΓend
      let K : ℝ × ℝ → Euc 4 := incS3 ∘ Γ
      let Dom : Set (ℝ × ℝ) := Set.Ioo (-δ) δ ×ˢ Set.Ioo (-δ) (1 + δ)
      have hDom : IsOpen Dom := isOpen_Ioo.prod isOpen_Ioo
      have hK_sm : ∀ q ∈ Dom, ContDiffAt ℝ ∞ K q := fun q hq =>
        contDiffAt_of_prod_contMDiffAt
          ((contMDiff_incS3.comp_contMDiffOn hΓ_sm q hq).contMDiffAt (hDom.mem_nhds hq))
      let Kt : ℝ → ℝ → Euc 4 := fun r τ => deriv (fun θ => K (r, θ)) τ
      have hKt_sm : ∀ q ∈ Dom, ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => Kt z.1 z.2) q := fun q hq => by
        have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => fderiv ℝ K z (0, 1)) q :=
          ((hK_sm q hq).fderiv_right (m := ∞) infty_add_one_le).clm_apply contDiffAt_const
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hDom.mem_nhds hq] with z hz
        exact (hasDerivAt_snd_slice ((hK_sm z hz).differentiableAt infty_ne_zero)).deriv
      let F : ℝ → ℝ → ℝ := fun r τ => @inner ℝ (Euc 4) _ (Kt r τ) (Kt r τ)
      have hF_sm : ∀ q ∈ Dom, ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => F z.1 z.2) q := fun q hq =>
        (hKt_sm q hq).inner ℝ (hKt_sm q hq)
      let F' : ℝ → ℝ → ℝ := fun r τ => deriv (fun u => F u τ) r
      have hbox : Set.Icc (-δ / 2) (δ / 2) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Dom :=
        Set.prod_mono (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
          (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
      have hF'_cont : ContinuousOn (fun z : ℝ × ℝ => F' z.1 z.2)
          (Set.Icc (-δ / 2) (δ / 2) ×ˢ Set.Icc (0 : ℝ) 1) := by
        intro q hq
        have h1 : ContDiffAt ℝ ∞
            (fun z : ℝ × ℝ => fderiv ℝ (fun w : ℝ × ℝ => F w.1 w.2) z (1, 0)) q :=
          ((hF_sm q (hbox hq)).fderiv_right (m := ∞) infty_add_one_le).clm_apply contDiffAt_const
        refine (h1.continuousAt.congr ?_).continuousWithinAt
        filter_upwards [hDom.mem_nhds (hbox hq)] with z hz
        exact (hasDerivAt_fst_slice ((hF_sm z hz).differentiableAt infty_ne_zero)).deriv.symm
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont
      have hint : HasDerivAt (fun r => ∫ τ in Set.Icc (0 : ℝ) 1, F r τ)
          (∫ τ in Set.Icc (0 : ℝ) 1, F' 0 τ) 0 := by
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ : ℝ => B)
          (Metric.ball_mem_nhds 0 (half_pos hδ)) ?_ ?_ ?_ ?_ ?_ ?_).2
        · filter_upwards [Metric.ball_mem_nhds 0 (half_pos hδ)] with r hr
          rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt] at hr
          have hc : ContinuousOn (F r) (Set.Icc 0 1) := fun τ hτ =>
            (hF_sm (r, τ) (hbox ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hτ⟩)).continuousAt.comp_continuousWithinAt
              (continuous_const.prodMk continuous_id).continuousWithinAt
          exact hc.aestronglyMeasurable measurableSet_Icc
        · have hc : ContinuousOn (F 0) (Set.Icc 0 1) := fun τ hτ =>
            (hF_sm (0, τ) (hbox ⟨⟨by linarith, by linarith⟩, hτ⟩)).continuousAt
              |>.comp_continuousWithinAt (continuous_const.prodMk continuous_id).continuousWithinAt
          exact hc.integrableOn_compact isCompact_Icc
        · exact (hF'_cont.comp (Continuous.prodMk_right 0).continuousOn
            fun τ hτ => ⟨⟨by linarith, by linarith⟩, hτ⟩).aestronglyMeasurable measurableSet_Icc
        · refine ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ r hr => ?_
          rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt] at hr
          exact hB (r, τ) ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hτ⟩
        · exact integrableOn_const (hs := measure_Icc_lt_top.ne)
        · refine ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ r hr => ?_
          rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt] at hr
          have hd := hasDerivAt_fst_slice
            ((hF_sm (r, τ) (hbox ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hτ⟩)).differentiableAt infty_ne_zero)
          exact hd.congr_deriv hd.deriv.symm
      let W : ℝ → Euc 4 := fun τ => deriv (fun r => K (r, τ)) 0
      have hW_d : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt W (deriv (fun r => Kt r τ) 0) τ := by
        intro τ hτ
        have hq : ((0 : ℝ), τ) ∈ Dom := hbox ⟨⟨by linarith, by linarith⟩, hτ⟩
        have hK0 := hK_sm (0, τ) hq
        have hf2 := ((hK0.fderiv_right (m := ∞) infty_add_one_le).differentiableAt
          infty_ne_zero).hasFDerivAt
        have hda : HasDerivAt (fun θ => fderiv ℝ K (0, θ) (1, 0))
            ((fderiv ℝ (fderiv ℝ K) (0, τ) (0, 1)) (1, 0)) τ :=
          ((hf2.comp_hasDerivAt τ
            (hasDerivAt_prodMk (hasDerivAt_const τ 0) (hasDerivAt_id' τ))).clm_apply
            (hasDerivAt_const τ ((1 : ℝ), (0 : ℝ)))).congr_deriv (by rw [map_zero, add_zero])
        have hda' : HasDerivAt W ((fderiv ℝ (fderiv ℝ K) (0, τ) (0, 1)) (1, 0)) τ := by
          refine hda.congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioo.mem_nhds (show τ ∈ Set.Ioo (-δ) (1 + δ) from
            ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)] with θ hθ
          exact (hasDerivAt_fst_slice ((hK_sm (0, θ) ⟨by simp [hδ], hθ⟩).differentiableAt
            (by decide))).deriv
        have hcomm : deriv (fun r => Kt r τ) 0 = deriv W τ :=
          mixed_partials_comm (by filter_upwards [hDom.mem_nhds hq] with z hz; exact hK_sm z hz)
        exact hda'.congr_deriv (hda'.deriv.symm.trans hcomm.symm)
      have hKt0 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, Kt 0 τ = deriv c₀ τ := by
        intro τ hτ
        rcases eq_or_lt_of_le hτ.1 with rfl | h0'
        · have hlim1 : Filter.Tendsto (Kt 0) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (Kt 0 0)) :=
            ((hKt_sm (0, 0) (hbox ⟨⟨by linarith, by linarith⟩, by simp⟩)).continuousAt.comp
              (continuous_const.prodMk continuous_id).continuousAt).tendsto.mono_left
              nhdsWithin_le_nhds
          have hlim2 : Filter.Tendsto (Kt 0) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (deriv c₀ 0)) := by
            refine ((hc₀_sm.iterate_deriv 1).continuous.continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds).congr' ?_
            refine eventually_nhdsWithin_of_forall fun x hx => (Filter.EventuallyEq.deriv_eq ?_).symm
            filter_upwards [Icc_mem_nhds hx.1 hx.2] with θ hθ
            exact congrArg Subtype.val (hΓ0 θ hθ)
          have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; simp)
          exact tendsto_nhds_unique hlim1 hlim2
        · rcases eq_or_lt_of_le hτ.2 with rfl | h1'
          · have hlim1 : Filter.Tendsto (Kt 0) (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (Kt 0 1)) :=
              ((hKt_sm (0, 1) (hbox ⟨⟨by linarith, by linarith⟩, by simp⟩)).continuousAt.comp
                (continuous_const.prodMk continuous_id).continuousAt).tendsto.mono_left
                nhdsWithin_le_nhds
            have hlim2 : Filter.Tendsto (Kt 0) (nhdsWithin 1 (Set.Ioo 0 1))
                (nhds (deriv c₀ 1)) := by
              refine ((hc₀_sm.iterate_deriv 1).continuous.continuousAt.tendsto.mono_left
                nhdsWithin_le_nhds).congr' ?_
              refine eventually_nhdsWithin_of_forall fun x hx =>
                (Filter.EventuallyEq.deriv_eq ?_).symm
              filter_upwards [Icc_mem_nhds hx.1 hx.2] with θ hθ
              exact congrArg Subtype.val (hΓ0 θ hθ)
            have : (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; simp)
            exact tendsto_nhds_unique hlim1 hlim2
          · refine Filter.EventuallyEq.deriv_eq ?_
            filter_upwards [Icc_mem_nhds h0' h1'] with θ hθ
            exact congrArg Subtype.val (hΓ0 θ hθ)
      have hW_orth : ∀ τ ∈ Set.Icc (0 : ℝ) 1, @inner ℝ (Euc 4) _ (W τ) (c₀ τ) = 0 := by
        intro τ hτ
        have hq : ((0 : ℝ), τ) ∈ Dom := hbox ⟨⟨by linarith, by linarith⟩, hτ⟩
        have hd0 := hasDerivAt_fst_slice ((hK_sm (0, τ) hq).differentiableAt infty_ne_zero)
        have hd : HasDerivAt (fun r => K (r, τ)) (W τ) 0 := hd0.congr_deriv hd0.deriv.symm
        have hin := hd.inner ℝ hd
        have hconst : (fun r => @inner ℝ (Euc 4) _ (K (r, τ)) (K (r, τ))) = fun _ => (1 : ℝ) :=
          funext fun r => s3_inner_self (Γ (r, τ))
        rw [hconst] at hin
        have hK0τ : K (0, τ) = c₀ τ := congrArg Subtype.val (hΓ0 τ hτ)
        have hsum : @inner ℝ (Euc 4) _ (K (0, τ)) (W τ) +
            @inner ℝ (Euc 4) _ (W τ) (K (0, τ)) = 0 := hin.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
        rw [hK0τ, real_inner_comm (W τ) (c₀ τ)] at hsum
        linarith
      have hF'0 : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun θ => 2 * @inner ℝ (Euc 4) _ (W θ) (deriv c₀ θ)) (F' 0 τ) τ := by
        intro τ hτ
        have hq : ((0 : ℝ), τ) ∈ Dom := hbox ⟨⟨by linarith, by linarith⟩, hτ⟩
        have hKtd0 := hasDerivAt_fst_slice ((hKt_sm (0, τ) hq).differentiableAt infty_ne_zero)
        have hKtd : HasDerivAt (fun r => Kt r τ) (deriv (fun r => Kt r τ) 0) 0 :=
          hKtd0.congr_deriv hKtd0.deriv.symm
        have hFd : F' 0 τ = 2 * @inner ℝ (Euc 4) _ (deriv (fun r => Kt r τ) 0) (deriv c₀ τ) := by
          have h : F' 0 τ = @inner ℝ (Euc 4) _ (Kt 0 τ) (deriv (fun r => Kt r τ) 0) +
              @inner ℝ (Euc 4) _ (deriv (fun r => Kt r τ) 0) (Kt 0 τ) :=
            (hKtd.inner ℝ hKtd).deriv
          rw [h, hKt0 τ hτ, real_inner_comm (deriv c₀ τ)]; ring
        refine (((hW_d τ hτ).inner ℝ (hc₀_deriv2 τ)).const_mul 2).congr_deriv ?_
        change 2 * (@inner ℝ (Euc 4) _ (W τ) (-(s ^ 2) • c₀ τ) +
          @inner ℝ (Euc 4) _ (deriv (fun r => Kt r τ) 0) (deriv c₀ τ)) = F' 0 τ
        rw [hFd, inner_smul_right, hW_orth τ hτ]
        ring
      have hW0 : W 0 = 0 := by
        refine (Filter.EventuallyEq.deriv_eq ?_).trans (deriv_const (0 : ℝ) (γ 0).1)
        filter_upwards [isOpen_Ioo.mem_nhds (by simp [hδ] : (0 : ℝ) ∈ Set.Ioo (-δ) δ)] with r hr
        exact congrArg Subtype.val (hΓend r hr).1
      have hW1 : W 1 = 0 := by
        refine (Filter.EventuallyEq.deriv_eq ?_).trans (deriv_const (0 : ℝ) (γ 1).1)
        filter_upwards [isOpen_Ioo.mem_nhds (by simp [hδ] : (0 : ℝ) ∈ Set.Ioo (-δ) δ)] with r hr
        exact congrArg Subtype.val (hΓend r hr).2
      have hzero : ∫ τ in Set.Icc (0 : ℝ) 1, F' 0 τ = 0 := by
        rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
          ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ hτ => hF'0 τ (by simpa [Set.uIcc_of_le (zero_le_one' ℝ)] using hτ))
          ((hF'_cont.comp (Continuous.prodMk_right 0).continuousOn
            fun τ hτ => ⟨⟨by linarith, by linarith⟩, hτ⟩).intervalIntegrable_of_Icc zero_le_one)
        rw [hftc, hW0, hW1]; simp
      rw [hzero] at hint
      refine hint.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds (by simp [hδ] : (0 : ℝ) ∈ Set.Ioo (-δ) δ)] with r hr
      refine setIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
      have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun θ => Γ (r, θ)) τ :=
        (((hΓ_sm (r, τ) ⟨hr, by linarith [hτ.1], by linarith [hτ.2]⟩).contMDiffAt
          (hDom.mem_nhds ⟨hr, by linarith [hτ.1], by linarith [hτ.2]⟩)).comp τ
          (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt infty_ne_zero
      exact (roundMetric_curve_speed t hmd).trans (real_inner_self_eq_norm_sq (Kt r τ)).symm
    · apply dInc_injective p
      have h1 : dInc (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ)) = s • dInc p ν := by
        have hmd1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0 := hγsm.mdifferentiableAt infty_ne_zero
        have hmd2 : MDifferentiableAt (𝓡 3) (𝓡 4) incS3 (γ 0) :=
          contMDiff_incS3.mdifferentiableAt infty_ne_zero
        have hcomp := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp 0 hmd2 hmd1)
        rw [mfderiv_eq_fderiv] at hcomp
        have hd0 : fderiv ℝ (incS3 ∘ γ) 0 1 = s • dInc p ν := by
          have : deriv c₀ 0 = s • dInc p ν := by rw [(hc₀_deriv 0).deriv]; simp
          exact this
        exact hcomp.symm.trans hd0
      have hgen : ∀ (q0 : S3) (hq : q0 = p) (w : TangentSpace (𝓡 3) q0),
          dInc q0 w = s • dInc p ν → dInc p (hq ▸ w) = dInc p (s • ν) := by
        rintro _ rfl w hw; rwa [map_smul]
      exact hgen (γ 0) h0 _ h1


/-! ## Section 4: The Clifford torus `P ⊂ S³` and its smooth unit normal -/

noncomputable def vec4 (a b c d : ℝ) : Euc 4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![a, b, c, d]

@[simp] lemma vec4_0 (a b c d : ℝ) : vec4 a b c d 0 = a := rfl
@[simp] lemma vec4_1 (a b c d : ℝ) : vec4 a b c d 1 = b := rfl
@[simp] lemma vec4_2 (a b c d : ℝ) : vec4 a b c d 2 = c := rfl
@[simp] lemma vec4_3 (a b c d : ℝ) : vec4 a b c d 3 = d := rfl

lemma inner_vec4 (u w : Euc 4) :
    @inner ℝ (Euc 4) _ u w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma contDiff_vec4 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b c d : X → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (fun x => vec4 (a x) (b x) (c x) (d x)) := by
  rw [contDiff_euclidean]
  intro i; fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

def quadForm (z : Euc 4) : ℝ := z 0 ^ 2 + z 1 ^ 2 - z 2 ^ 2 - z 3 ^ 2

noncomputable def cliffFlip : Euc 4 →L[ℝ] Euc 4 :=
  { toFun := fun z => vec4 (-z 0) (-z 1) (z 2) (z 3)
    map_add' := fun u w => by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun r u => by ext i; fin_cases i <;> simp
    cont := contDiff_vec4
      ((EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ).contDiff.neg)
      ((EuclideanSpace.proj (1 : Fin 4) : Euc 4 →L[ℝ] ℝ).contDiff.neg)
      (EuclideanSpace.proj (2 : Fin 4) : Euc 4 →L[ℝ] ℝ).contDiff
      (EuclideanSpace.proj (3 : Fin 4) : Euc 4 →L[ℝ] ℝ).contDiff |>.continuous }

lemma hasFDerivAt_proj2 (i : Fin 2) (x : Euc 2) :
    HasFDerivAt (fun y : Euc 2 => y i) (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ).hasFDerivAt

lemma hasFDerivAt_proj4 (i : Fin 4) (z : Euc 4) :
    HasFDerivAt (fun y : Euc 4 => y i) (EuclideanSpace.proj i : Euc 4 →L[ℝ] ℝ) z :=
  (EuclideanSpace.proj i : Euc 4 →L[ℝ] ℝ).hasFDerivAt

@[simp] lemma cliffFlip_apply (z : Euc 4) : cliffFlip z = vec4 (-z 0) (-z 1) (z 2) (z 3) := rfl

lemma hasFDerivAt_quadForm (z : Euc 4) :
    HasFDerivAt quadForm ((-2 : ℝ) • innerSL ℝ (cliffFlip z)) z := by
  have h0 := (hasFDerivAt_proj4 0 z).pow 2
  have h1 := (hasFDerivAt_proj4 1 z).pow 2
  have h2 := (hasFDerivAt_proj4 2 z).pow 2
  have h3 := (hasFDerivAt_proj4 3 z).pow 2
  refine (((h0.add h1).sub h2).sub h3).congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  simp only [sub_apply, add_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, inner_vec4, cliffFlip_apply,
    vec4_0, vec4_1, vec4_2, vec4_3]
  have hu : ∀ i : Fin 4, (EuclideanSpace.proj i : Euc 4 →L[ℝ] ℝ) u = u i := fun _ => rfl
  rw [hu 0, hu 1, hu 2, hu 3]; ring

lemma periodic_cos_twoPi : Function.Periodic Real.cos twoPi := fun x => by
  rw [twoPi]; exact Real.cos_add_two_pi x

lemma periodic_sin_twoPi : Function.Periodic Real.sin twoPi := fun x => by
  rw [twoPi]; exact Real.sin_add_two_pi x

noncomputable def cosCircle : AddCircle twoPi → ℝ := periodic_cos_twoPi.lift
noncomputable def sinCircle : AddCircle twoPi → ℝ := periodic_sin_twoPi.lift

@[simp] lemma cosCircle_coe (x : ℝ) : cosCircle (x : AddCircle twoPi) = Real.cos x :=
  Function.Periodic.lift_coe _ x

@[simp] lemma sinCircle_coe (x : ℝ) : sinCircle (x : AddCircle twoPi) = Real.sin x :=
  Function.Periodic.lift_coe _ x

lemma cosCircle_eq_sinCircle_inj {a b : AddCircle twoPi}
    (hc : cosCircle a = cosCircle b) (hs : sinCircle a = sinCircle b) : a = b := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
  change cosCircle (x : AddCircle twoPi) = cosCircle (y : AddCircle twoPi) at hc
  change sinCircle (x : AddCircle twoPi) = sinCircle (y : AddCircle twoPi) at hs
  rw [cosCircle_coe, cosCircle_coe] at hc
  rw [sinCircle_coe, sinCircle_coe] at hs
  have hcexp : Complex.exp (x * Complex.I) = Complex.exp (y * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  rw [Complex.exp_eq_exp_iff_exists_int] at hcexp
  obtain ⟨k, hk⟩ := hcexp
  have hreal : x = y + k * twoPi := by
    have := congrArg Complex.im hk
    simp [mul_comm, mul_left_comm] at this
    linarith
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  exact ⟨-k, by simp [zsmul_eq_mul, hreal]⟩

lemma exists_circle_of_sq_add_sq {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : AddCircle twoPi, cosCircle θ = a ∧ sinCircle θ = b := by
  let z : ℂ := ⟨a, b⟩
  have hnz : z ≠ 0 := by
    intro h0
    have : a = 0 ∧ b = 0 := ⟨congrArg Complex.re h0, congrArg Complex.im h0⟩
    nlinarith [this.1, this.2]
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    have : a * a + b * b = 1 := by linarith
    simp [this]
  refine ⟨(z.arg : AddCircle twoPi), ?_, ?_⟩
  · rw [cosCircle_coe, Complex.cos_arg hnz, hnorm]; simp [z]
  · rw [sinCircle_coe, Complex.sin_arg, hnorm]; simp [z]

noncomputable def cliffVec (q : T2) : Euc 4 :=
  let r := (Real.sqrt 2)⁻¹
  vec4 (r * cosCircle q.1) (r * sinCircle q.1) (r * cosCircle q.2) (r * sinCircle q.2)

lemma cliffVec_quot2 (x : Euc 2) :
    cliffVec (quot2 x) =
      let r := (Real.sqrt 2)⁻¹
      vec4 (r * Real.cos (x 0)) (r * Real.sin (x 0))
        (r * Real.cos (x 1)) (r * Real.sin (x 1)) := by simp [cliffVec, quot2]

lemma cliffVec_mem_s3 (q : T2) : cliffVec q ∈ Metric.sphere (0 : Euc 4) 1 := by
  obtain ⟨x, rfl⟩ := quot2_surjective q
  apply mk_s3_mem
  simp only [cliffVec_quot2, vec4_0, vec4_1, vec4_2, vec4_3, mul_pow, inv_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  linarith [Real.sin_sq_add_cos_sq (x 0), Real.sin_sq_add_cos_sq (x 1)]

noncomputable def cliffEmb : T2 → S3 := fun q => ⟨cliffVec q, cliffVec_mem_s3 q⟩

lemma contDiff_cliffVec_quot2 : ContDiff ℝ ∞ (cliffVec ∘ quot2) := by
  have heq : cliffVec ∘ quot2 = fun x : Euc 2 =>
      vec4 ((Real.sqrt 2)⁻¹ * Real.cos (x 0)) ((Real.sqrt 2)⁻¹ * Real.sin (x 0))
        ((Real.sqrt 2)⁻¹ * Real.cos (x 1)) ((Real.sqrt 2)⁻¹ * Real.sin (x 1)) :=
    funext cliffVec_quot2
  rw [heq]
  exact contDiff_vec4
    (contDiff_const.mul (Real.contDiff_cos.comp (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff))
    (contDiff_const.mul (Real.contDiff_sin.comp (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff))
    (contDiff_const.mul (Real.contDiff_cos.comp (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff))
    (contDiff_const.mul (Real.contDiff_sin.comp (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff))

lemma contMDiff_cliffEmb : ContMDiff (𝓡 2) (𝓡 3) ∞ cliffEmb :=
  contMDiff_from_t2 (contMDiff_toS3 contDiff_cliffVec_quot2.contMDiff
    fun x => cliffVec_mem_s3 (quot2 x))

lemma cliffEmb_injective : Function.Injective cliffEmb := by
  intro q₁ q₂ h
  have hv := congrArg Subtype.val h
  have hr : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  have h0 := mul_left_cancel₀ hr (congrArg (fun z : Euc 4 => z 0) hv)
  have h1 := mul_left_cancel₀ hr (congrArg (fun z : Euc 4 => z 1) hv)
  have h2 := mul_left_cancel₀ hr (congrArg (fun z : Euc 4 => z 2) hv)
  have h3 := mul_left_cancel₀ hr (congrArg (fun z : Euc 4 => z 3) hv)
  exact Prod.ext (cosCircle_eq_sinCircle_inj h0 h1) (cosCircle_eq_sinCircle_inj h2 h3)

lemma range_cliffEmb : Set.range cliffEmb = {p : S3 | quadForm p.1 = 0} := by
  ext p; constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := quot2_surjective q
    simp only [Set.mem_ofPred, cliffEmb, cliffVec_quot2, quadForm, vec4_0, vec4_1, vec4_2,
      vec4_3, mul_pow, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith [Real.sin_sq_add_cos_sq (x 0), Real.sin_sq_add_cos_sq (x 1)]
  · intro hq
    have hs := s3_sum_sq p
    simp only [Set.mem_ofPred, quadForm] at hq
    have h12 : p.1 0 ^ 2 + p.1 1 ^ 2 = 1 / 2 := by linarith
    have h34 : p.1 2 ^ 2 + p.1 3 ^ 2 = 1 / 2 := by linarith
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    obtain ⟨θ₁, hc₁, hs₁⟩ := exists_circle_of_sq_add_sq
      (a := Real.sqrt 2 * p.1 0) (b := Real.sqrt 2 * p.1 1) (by nlinarith)
    obtain ⟨θ₂, hc₂, hs₂⟩ := exists_circle_of_sq_add_sq
      (a := Real.sqrt 2 * p.1 2) (b := Real.sqrt 2 * p.1 3) (by nlinarith)
    have hr : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 :=
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
    refine ⟨(θ₁, θ₂), Subtype.ext ?_⟩
    ext i; fin_cases i <;>
      simp [cliffEmb, cliffVec, hc₁, hs₁, hc₂, hs₂]

lemma cliffEmb_isSmoothSurfaceEmbedding : IsSmoothSurfaceEmbedding T2 S3 cliffEmb := by
  refine ⟨contMDiff_cliffEmb, (contMDiff_cliffEmb.continuous.isClosedEmbedding cliffEmb_injective).isEmbedding, ?_⟩
  intro q
  obtain ⟨x, rfl⟩ := quot2_surjective q
  intro v₁ v₂ hv
  have hcomp : ∀ v : Euc 2,
      dInc (cliffEmb (quot2 x)) (mfderiv (𝓡 2) (𝓡 3) cliffEmb (quot2 x) v) =
        fderiv ℝ (cliffVec ∘ quot2) x v := by
    intro v
    have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) quot2 x :=
      contMDiff_quot2.mdifferentiableAt infty_ne_zero
    have h2 : MDifferentiableAt (𝓡 2) (𝓡 3) cliffEmb (quot2 x) :=
      contMDiff_cliffEmb.mdifferentiableAt infty_ne_zero
    have h3 : MDifferentiableAt (𝓡 3) (𝓡 4) incS3 (cliffEmb (quot2 x)) :=
      contMDiff_incS3.mdifferentiableAt infty_ne_zero
    have hq : mfderiv (𝓡 2) (𝓡 2) quot2 x v = v := by rw [mfderiv_quot2]; rfl
    have hc1 := congrArg (fun L => L v) (mfderiv_comp x (h3.comp (quot2 x) h2) h1)
    have hc2 := congrArg (fun L => L v) (mfderiv_comp (quot2 x) h3 h2)
    rw [mfderiv_eq_fderiv] at hc1
    change fderiv ℝ (cliffVec ∘ quot2) x v =
      mfderiv (𝓡 2) (𝓡 4) (incS3 ∘ cliffEmb) (quot2 x) (mfderiv (𝓡 2) (𝓡 2) quot2 x v) at hc1
    rw [hq] at hc1
    exact hc2.symm.trans hc1.symm
  let w : Euc 2 := v₁ - v₂
  have hfd0 : fderiv ℝ (cliffVec ∘ quot2) x w = 0 := by
    rw [show fderiv ℝ (cliffVec ∘ quot2) x w = fderiv ℝ (cliffVec ∘ quot2) x v₁ -
      fderiv ℝ (cliffVec ∘ quot2) x v₂ from (fderiv ℝ (cliffVec ∘ quot2) x).map_sub v₁ v₂,
      ← hcomp v₁, ← hcomp v₂, hv, sub_self]
  let r := (Real.sqrt 2)⁻¹
  have hr : r ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hpi : ∀ i : Fin 4, fderiv ℝ (fun y : Euc 2 => cliffVec (quot2 y) i) x w = 0 := fun i => by
    have hd : DifferentiableAt ℝ (cliffVec ∘ quot2) x :=
      contDiff_cliffVec_quot2.differentiable infty_ne_zero x
    have := (((EuclideanSpace.proj i).hasFDerivAt).comp x hd.hasFDerivAt).fderiv
    change fderiv ℝ ((EuclideanSpace.proj i) ∘ (cliffVec ∘ quot2)) x w = 0
    rw [this]; simp [hfd0]
  have hc0 : -r * Real.sin (x 0) * w 0 = 0 := by
    have hd : HasFDerivAt (fun y : Euc 2 => r * Real.cos (y 0))
        ((-r * Real.sin (x 0)) • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)) x := by
      exact ((hasFDerivAt_proj2 0 x).cos.const_mul r).congr_fderiv
        (ContinuousLinearMap.ext fun y => by
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)
    simpa using (congrArg (fun L => L w) hd.fderiv).symm.trans (hpi 0)
  have hs0 : r * Real.cos (x 0) * w 0 = 0 := by
    have hd : HasFDerivAt (fun y : Euc 2 => r * Real.sin (y 0))
        ((r * Real.cos (x 0)) • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)) x := by
      exact ((hasFDerivAt_proj2 0 x).sin.const_mul r).congr_fderiv
        (ContinuousLinearMap.ext fun y => by
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)
    simpa using (congrArg (fun L => L w) hd.fderiv).symm.trans (hpi 1)
  have hc1 : -r * Real.sin (x 1) * w 1 = 0 := by
    have hd : HasFDerivAt (fun y : Euc 2 => r * Real.cos (y 1))
        ((-r * Real.sin (x 1)) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ)) x := by
      exact ((hasFDerivAt_proj2 1 x).cos.const_mul r).congr_fderiv
        (ContinuousLinearMap.ext fun y => by
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)
    simpa using (congrArg (fun L => L w) hd.fderiv).symm.trans (hpi 2)
  have hs1 : r * Real.cos (x 1) * w 1 = 0 := by
    have hd : HasFDerivAt (fun y : Euc 2 => r * Real.sin (y 1))
        ((r * Real.cos (x 1)) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ)) x := by
      exact ((hasFDerivAt_proj2 1 x).sin.const_mul r).congr_fderiv
        (ContinuousLinearMap.ext fun y => by
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)
    simpa using (congrArg (fun L => L w) hd.fderiv).symm.trans (hpi 3)
  have hw0 : w 0 = 0 := by
    have : r ^ 2 * (Real.sin (x 0) ^ 2 + Real.cos (x 0) ^ 2) * w 0 ^ 2 = 0 := by
      nlinarith [sq_nonneg (-r * Real.sin (x 0) * w 0), sq_nonneg (r * Real.cos (x 0) * w 0)]
    rw [Real.sin_sq_add_cos_sq, mul_one] at this
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hr))
  have hw1 : w 1 = 0 := by
    have : r ^ 2 * (Real.sin (x 1) ^ 2 + Real.cos (x 1) ^ 2) * w 1 ^ 2 = 0 := by
      nlinarith [sq_nonneg (-r * Real.sin (x 1) * w 1), sq_nonneg (r * Real.cos (x 1) * w 1)]
    rw [Real.sin_sq_add_cos_sq, mul_one] at this
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hr))
  exact sub_eq_zero.mp (PiLp.ext fun i => by fin_cases i; exact hw0; exact hw1)

/-- Normal exponential map `(s, q) ↦ cos(s) ι(q) + sin(s) L(ι(q))` from the Clifford torus. -/
noncomputable def cliffExpVec (s : ℝ) (q : T2) : Euc 4 :=
  Real.cos s • cliffVec q + Real.sin s • cliffFlip (cliffVec q)

lemma cliffExpVec_mem_s3 (s : ℝ) (q : T2) : cliffExpVec s q ∈ Metric.sphere (0 : Euc 4) 1 := by
  have hp : quadForm (cliffVec q) = 0 := by
    have : cliffEmb q ∈ {p : S3 | quadForm p.1 = 0} := by
      rw [← range_cliffEmb]; exact ⟨q, rfl⟩
    exact this
  have hs := s3_sum_sq (cliffEmb q)
  change (cliffVec q 0) ^ 2 + (cliffVec q 1) ^ 2 - (cliffVec q 2) ^ 2 - (cliffVec q 3) ^ 2 = 0 at hp
  change (cliffVec q 0) ^ 2 + (cliffVec q 1) ^ 2 + (cliffVec q 2) ^ 2 + (cliffVec q 3) ^ 2 = 1 at hs
  apply mk_s3_mem
  simp only [cliffExpVec, cliffFlip_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    vec4_0, vec4_1, vec4_2, vec4_3]
  have hsc := Real.sin_sq_add_cos_sq s
  calc (Real.cos s * cliffVec q 0 + Real.sin s * -cliffVec q 0) ^ 2 +
        (Real.cos s * cliffVec q 1 + Real.sin s * -cliffVec q 1) ^ 2 +
        (Real.cos s * cliffVec q 2 + Real.sin s * cliffVec q 2) ^ 2 +
        (Real.cos s * cliffVec q 3 + Real.sin s * cliffVec q 3) ^ 2
      = (Real.sin s ^ 2 + Real.cos s ^ 2) *
          (cliffVec q 0 ^ 2 + cliffVec q 1 ^ 2 + cliffVec q 2 ^ 2 + cliffVec q 3 ^ 2) -
        2 * Real.sin s * Real.cos s *
          (cliffVec q 0 ^ 2 + cliffVec q 1 ^ 2 - cliffVec q 2 ^ 2 - cliffVec q 3 ^ 2) := by ring
    _ = 1 := by rw [hsc, hs, hp]; ring

noncomputable def cliffExp (sq : ℝ × T2) : S3 := ⟨cliffExpVec sq.1 sq.2, cliffExpVec_mem_s3 sq.1 sq.2⟩

lemma contMDiff_cliffExp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ cliffExp := by
  have hc : ContDiff ℝ ∞ (fun tx : ℝ × Euc 2 => cliffVec (quot2 tx.2)) :=
    contDiff_cliffVec_quot2.comp contDiff_snd
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 4) ∞
      (fun tx : ℝ × Euc 2 => cliffExpVec tx.1 (quot2 tx.2)) :=
    contMDiff_prod_of_contDiff (((Real.contDiff_cos.comp contDiff_fst).smul hc).add
      ((Real.contDiff_sin.comp contDiff_fst).smul (cliffFlip.contDiff.comp hc)))
  exact contMDiff_prod_t2 (contMDiff_toS3 hsm fun tx => cliffExpVec_mem_s3 tx.1 (quot2 tx.2))

lemma cliffExp_zero (q : T2) : cliffExp (0, q) = cliffEmb q :=
  Subtype.ext (by simp [cliffExp, cliffExpVec, cliffEmb])

noncomputable def cliffNormal (_ : ℝ) (q : T2) : TangentSpace (𝓡 3) (cliffEmb q) :=
  (cliffExp_zero q) ▸ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => cliffExp (s, q)) 0 (1 : ℝ)

lemma dInc_cliffNormal (t : ℝ) (q : T2) :
    dInc (cliffEmb q) (cliffNormal t q) = cliffFlip (cliffVec q) := by
  have h1 : dInc (cliffExp (0, q))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => cliffExp (s, q)) 0 (1 : ℝ)) =
      cliffFlip (cliffVec q) := by
    have hmd1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => cliffExp (s, q)) 0 :=
      (contMDiff_cliffExp.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt infty_ne_zero
    have hmd2 : MDifferentiableAt (𝓡 3) (𝓡 4) incS3 (cliffExp (0, q)) :=
      contMDiff_incS3.mdifferentiableAt infty_ne_zero
    have hcc := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp 0 hmd2 hmd1)
    rw [mfderiv_eq_fderiv] at hcc
    have hd : HasDerivAt (fun s => cliffExpVec s q) (cliffFlip (cliffVec q)) 0 := by
      exact (((Real.hasDerivAt_cos 0).smul_const (cliffVec q)).add
        ((Real.hasDerivAt_sin 0).smul_const (cliffFlip (cliffVec q)))).congr_deriv (by simp)
    exact hcc.symm.trans hd.deriv
  have h0 : cliffExp (0, q) = cliffEmb q := cliffExp_zero q
  have hgen : ∀ (p0 : S3) (hp : p0 = cliffEmb q) (w : TangentSpace (𝓡 3) p0),
      dInc p0 w = cliffFlip (cliffVec q) → dInc (cliffEmb q) (hp ▸ w) = cliffFlip (cliffVec q) := by
    rintro _ rfl w hw; exact hw
  exact hgen (cliffExp (0, q)) h0 _ h1

lemma norm_dInc_cliffNormal (t : ℝ) (q : T2) :
    ‖dInc (cliffEmb q) (cliffNormal t q)‖ = 1 := by
  rw [dInc_cliffNormal]
  have hs := s3_sum_sq (cliffEmb q)
  have h2 : ‖cliffFlip (cliffVec q)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_vec4]
    simp only [cliffFlip_apply, vec4_0, vec4_1, vec4_2, vec4_3]
    simp only [cliffEmb] at hs
    linarith
  nlinarith [norm_nonneg (cliffFlip (cliffVec q))]

lemma cliffNormal_isSmoothUnitNormal :
    IsSmoothUnitNormalFamily roundMetric cliffEmb cliffNormal := by
  refine ⟨?_, ?_, ?_⟩
  · intro t q
    change @inner ℝ (Euc 4) _ (dInc _ (cliffNormal t q)) (dInc _ (cliffNormal t q)) = 1
    rw [real_inner_self_eq_norm_sq, norm_dInc_cliffNormal, one_pow]
  · intro t q w
    change @inner ℝ (Euc 4) _ (dInc _ (cliffNormal t q))
      (dInc _ (mfderiv (𝓡 2) (𝓡 3) cliffEmb q w)) = 0
    rw [dInc_cliffNormal]
    have hq_zero : ∀ z : T2, quadForm (cliffVec z) = 0 := fun z => by
      have : cliffEmb z ∈ {p : S3 | quadForm p.1 = 0} := by
        rw [← range_cliffEmb]; exact ⟨z, rfl⟩
      exact this
    obtain ⟨x, rfl⟩ := quot2_surjective q
    have hfd : dInc (cliffEmb (quot2 x)) (mfderiv (𝓡 2) (𝓡 3) cliffEmb (quot2 x) w) =
        fderiv ℝ (cliffVec ∘ quot2) x w := by
      have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) quot2 x :=
        contMDiff_quot2.mdifferentiableAt infty_ne_zero
      have h2 : MDifferentiableAt (𝓡 2) (𝓡 3) cliffEmb (quot2 x) :=
        contMDiff_cliffEmb.mdifferentiableAt infty_ne_zero
      have h3 : MDifferentiableAt (𝓡 3) (𝓡 4) incS3 (cliffEmb (quot2 x)) :=
        contMDiff_incS3.mdifferentiableAt infty_ne_zero
      have hqw : mfderiv (𝓡 2) (𝓡 2) quot2 x w = w := by rw [mfderiv_quot2]; rfl
      have hc1 := congrArg (fun L => L w) (mfderiv_comp x (h3.comp (quot2 x) h2) h1)
      have hc2 := congrArg (fun L => L w) (mfderiv_comp (quot2 x) h3 h2)
      rw [mfderiv_eq_fderiv] at hc1
      change fderiv ℝ (cliffVec ∘ quot2) x w =
        mfderiv (𝓡 2) (𝓡 4) (incS3 ∘ cliffEmb) (quot2 x) (mfderiv (𝓡 2) (𝓡 2) quot2 x w) at hc1
      rw [hqw] at hc1
      exact hc2.symm.trans hc1.symm
    rw [hfd]
    -- Differentiate quadForm (cliffVec (quot2 y)) = 0 at y = x in direction w
    have hqd := hasFDerivAt_quadForm
    have hcomp := (hqd (cliffVec (quot2 x))).comp x
      (contDiff_cliffVec_quot2.differentiable infty_ne_zero x).hasFDerivAt
    have hconst : quadForm ∘ (cliffVec ∘ quot2) = fun _ => (0 : ℝ) :=
      funext fun y => hq_zero (quot2 y)
    rw [hconst] at hcomp
    have h0w : ((-2 : ℝ) • (innerSL ℝ (cliffFlip (cliffVec (quot2 x)))).comp
        (fderiv ℝ (cliffVec ∘ quot2) x)) w = 0 := by
      have := congrArg (fun L => L w) (hcomp.unique (hasFDerivAt_const (0 : ℝ) x))
      exact this
    change (-2 : ℝ) * @inner ℝ (Euc 4) _ (cliffFlip (cliffVec (quot2 x)))
      (fderiv ℝ (cliffVec ∘ quot2) x w) = 0 at h0w
    linarith
  · -- Smoothness of (t, q) ↦ ⟨cliffEmb q, cliffNormal t q⟩ into TangentBundle (𝓡 3) S3
    let sec : ℝ × T2 → TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × T2) :=
      fun tq => ⟨(0, tq.2), ((1 : ℝ), (0 : Euc 2))⟩
    have hsec : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)).tangent ∞ sec := by
      refine contMDiff_prod_t2 ?_
      let fQ : ℝ × Euc 2 → ℝ × T2 := fun sx => (sx.1, quot2 sx.2)
      have hfQ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ fQ :=
        contMDiff_fst.prodMk (contMDiff_quot2.comp contMDiff_snd)
      have htmQ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)).tangent (𝓘(ℝ, ℝ).prod (𝓡 2)).tangent ∞
          (tangentMap (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) fQ) :=
        hfQ.contMDiff_tangentMap infty_add_one_le
      let secE : ℝ × Euc 2 → TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × Euc 2) :=
        fun tx => ⟨((0 : ℝ), tx.2), ((1 : ℝ), (0 : Euc 2))⟩
      have hsecE : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)).tangent ∞ secE := by
        intro tx₀
        rw [contMDiffAt_iff]
        have hcd : ContDiff ℝ ∞ (fun tx : ℝ × Euc 2 => (((0 : ℝ), tx.2), ((1 : ℝ), (0 : Euc 2)))) :=
          (contDiff_const.prodMk contDiff_snd).prodMk contDiff_const
        let htriv := trivializationAt (ℝ × Euc 2) (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2))) (secE tx₀).proj
        have hbase_univ : htriv.baseSet = Set.univ := by
          ext p; simp [htriv, chartAt_self_eq]
        have htgt_univ : htriv.toOpenPartialHomeomorph.target = Set.univ := by
          rw [htriv.target_eq, hbase_univ, Set.univ_prod_univ]
        have hsrc_univ : htriv.toOpenPartialHomeomorph.source = Set.univ := by
          rw [htriv.source_eq, hbase_univ, Set.preimage_univ]
        have htriv_apply : ∀ tx : ℝ × Euc 2, htriv (secE tx) =
            (((0 : ℝ), tx.2), ((1 : ℝ), (0 : Euc 2))) := fun tx => by
          have h2 : (htriv (secE tx)).2 = ((1 : ℝ), (0 : Euc 2)) := by
            have hid : fderivWithin ℝ (fun z : ℝ × Euc 2 => z)
                (Set.range (𝓘(ℝ, ℝ).prod (𝓡 2))) ((0 : ℝ), tx.2) =
                ContinuousLinearMap.id ℝ (ℝ × Euc 2) := by
              have hr : Set.range (𝓘(ℝ, ℝ).prod (𝓡 2)) = Set.univ :=
                Set.eq_univ_of_forall fun z => ⟨z, rfl⟩
              rw [hr, fderivWithin_univ]; exact fderiv_fun_id
            exact congrArg (fun L => L ((1 : ℝ), (0 : Euc 2))) hid
          exact Prod.ext rfl h2
        refine ⟨?_, ?_⟩
        · have heq : secE = fun tx => htriv.toOpenPartialHomeomorph.symm
              (((0 : ℝ), tx.2), ((1 : ℝ), (0 : Euc 2))) := funext fun tx => by
            apply htriv.toOpenPartialHomeomorph.injOn
              (by rw [hsrc_univ]; trivial)
              (htriv.toOpenPartialHomeomorph.map_target (by rw [htgt_univ]; trivial))
            exact (htriv_apply tx).trans
              (htriv.toOpenPartialHomeomorph.right_inv (by rw [htgt_univ]; trivial)).symm
          rw [heq]
          exact (htriv.toOpenPartialHomeomorph.continuousOn_symm.continuousAt
            (by rw [htgt_univ]; exact Filter.univ_mem)).comp hcd.continuous.continuousAt
        · have hce : ContDiffAt ℝ ∞
              (fun tx : ℝ × Euc 2 => (((0 : ℝ), tx.2), ((1 : ℝ), (0 : Euc 2)))) tx₀ := hcd.contDiffAt
          exact hce.contDiffWithinAt.congr (fun tx _ => htriv_apply tx) (htriv_apply tx₀)
      refine (htmQ.comp hsecE).congr fun tx => ?_
      have hmf : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) fQ (0, tx.2)
          ((1 : ℝ), (0 : Euc 2)) = ((1 : ℝ), (0 : Euc 2)) := by
        have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) Prod.fst ((0 : ℝ), tx.2) :=
          contMDiff_fst.mdifferentiableAt infty_ne_zero
        have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2)
            (quot2 ∘ Prod.snd) ((0 : ℝ), tx.2) :=
          (contMDiff_quot2.comp contMDiff_snd).mdifferentiableAt infty_ne_zero
        have hmp := mfderiv_prodMk (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 2)
          (x := ((0 : ℝ), tx.2)) h1 h2
        change (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2))
          (fun sx : ℝ × Euc 2 => (Prod.fst sx, (quot2 ∘ Prod.snd) sx)) (0, tx.2))
          ((1 : ℝ), (0 : Euc 2)) = ((1 : ℝ), (0 : Euc 2))
        have hcomp2 := mfderiv_comp (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (I' := 𝓡 2) (I'' := 𝓡 2)
          ((0 : ℝ), tx.2) (contMDiff_quot2.mdifferentiableAt infty_ne_zero)
          (contMDiff_snd.mdifferentiableAt infty_ne_zero)
        have happ := congrArg (fun L => L ((1 : ℝ), (0 : Euc 2))) hmp
        refine happ.trans (Prod.ext ?_ ?_)
        · exact congrArg (fun L => L ((1 : ℝ), (0 : Euc 2)))
            (mfderiv_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (x := ((0 : ℝ), tx.2)))
        · have hsnd : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) Prod.snd ((0 : ℝ), tx.2)
              ((1 : ℝ), (0 : Euc 2)) = (0 : Euc 2) :=
            congrArg (fun L => L ((1 : ℝ), (0 : Euc 2)))
              (mfderiv_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (x := ((0 : ℝ), tx.2)))
          have hq0 : mfderiv (𝓡 2) (𝓡 2) quot2 tx.2 (0 : Euc 2) = 0 := map_zero _
          exact (congrArg (fun L => L ((1 : ℝ), (0 : Euc 2))) hcomp2).trans
            ((congrArg (mfderiv (𝓡 2) (𝓡 2) quot2 tx.2) hsnd).trans hq0)
      exact congrArg (Bundle.TotalSpace.mk' _ ((0 : ℝ), quot2 tx.2)) hmf.symm
    have htm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)).tangent (𝓡 3).tangent ∞
        (tangentMap (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) cliffExp) :=
      contMDiff_cliffExp.contMDiff_tangentMap infty_add_one_le
    refine (htm.comp hsec).congr fun ⟨t, q⟩ => ?_
    have hmap : tangentMap (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) cliffExp
        ⟨(0, q), ((1 : ℝ), (0 : Euc 2))⟩ =
        ⟨cliffExp (0, q), mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => cliffExp (s, q)) 0 (1 : ℝ)⟩ := by
      have hinj : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (fun s : ℝ => (s, q)) :=
        contMDiff_id.prodMk contMDiff_const
      have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) (fun s : ℝ => (s, q)) 0 (1 : ℝ) =
          ((1 : ℝ), (0 : Euc 2)) := by
        have hmp := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 2) (x := (0 : ℝ))
          (f := fun s : ℝ => s) (g := fun _ : ℝ => q)
          (contMDiff_id.mdifferentiableAt infty_ne_zero)
          (contMDiff_const.mdifferentiableAt infty_ne_zero)
        refine (congrArg (fun L => L (1 : ℝ)) hmp).trans (Prod.ext ?_ ?_)
        · exact congrArg (fun L => L (1 : ℝ)) (mfderiv_id (I := 𝓘(ℝ, ℝ)) (x := (0 : ℝ)))
        · exact congrArg (fun L => L (1 : ℝ))
            (mfderiv_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (x := (0 : ℝ)) (c := q))
      simp only [tangentMap, Bundle.TotalSpace.mk_inj]
      rw [← h1]
      exact (congrArg (fun L => L (1 : ℝ))
        (mfderiv_comp 0 (contMDiff_cliffExp.mdifferentiableAt infty_ne_zero)
          (hinj.mdifferentiableAt infty_ne_zero))).symm
    change (⟨cliffEmb q, cliffNormal t q⟩ : TangentBundle (𝓡 3) S3) =
      tangentMap (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) cliffExp ⟨(0, q), ((1 : ℝ), (0 : Euc 2))⟩
    rw [hmap]
    have hgen : ∀ (p0 : S3) (hp : p0 = cliffEmb q) (v : TangentSpace (𝓡 3) p0),
        (⟨cliffEmb q, hp ▸ v⟩ : TangentBundle (𝓡 3) S3) = ⟨p0, v⟩ := by
      rintro _ rfl v; rfl
    exact hgen (cliffExp (0, q)) (cliffExp_zero q) _

/-! ## Section 5: Minimality of the Clifford torus and its isometric images in `S³` -/

lemma areaDensity_s3_eq (t : ℝ) {φ : Euc 2 → S3} {u : Euc 2}
    (hφ : MDifferentiableAt (𝓡 2) (𝓡 3) φ u) :
    let v₀ := fderiv ℝ (incS3 ∘ φ) u (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    let v₁ := fderiv ℝ (incS3 ∘ φ) u (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    areaDensity (roundMetric.inner t) φ u =
      Real.sqrt (@inner ℝ (Euc 4) _ v₀ v₀ * @inner ℝ (Euc 4) _ v₁ v₁ -
        @inner ℝ (Euc 4) _ v₀ v₁ ^ 2) := by
  have hd : ∀ i : Fin 2, dInc (φ u) (mfderiv (𝓡 2) (𝓡 3) φ u (EuclideanSpace.single i 1)) =
      fderiv ℝ (incS3 ∘ φ) u (EuclideanSpace.single i 1) := fun i => by
    have h2 : MDifferentiableAt (𝓡 3) (𝓡 4) incS3 (φ u) :=
      contMDiff_incS3.mdifferentiableAt infty_ne_zero
    have hcomp := congrArg (fun L => L (EuclideanSpace.single i 1)) (mfderiv_comp u h2 hφ)
    rw [mfderiv_eq_fderiv] at hcomp
    exact hcomp.symm
  simp only [areaDensity]
  change Real.sqrt (@inner ℝ (Euc 4) _ (dInc _ _) (dInc _ _) *
    @inner ℝ (Euc 4) _ (dInc _ _) (dInc _ _) -
    @inner ℝ (Euc 4) _ (dInc _ _) (dInc _ _) ^ 2) = _
  rw [hd 0, hd 1]

/-- Integral over `Euc 2` of the coordinate derivative `∂_i Z` of a compactly supported `C¹` function
vanishes. -/
lemma integral_partial_eq_zero {Z : Euc 2 → ℝ} (i : Fin 2) (hZ : ContDiff ℝ 1 Z)
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ u : Euc 2, R ≤ ‖u‖ → Z u = 0) :
    ∫ u : Euc 2, fderiv ℝ Z u (EuclideanSpace.single i 1) = 0 := by
  let g : (Fin 2 → ℝ) → ℝ := fun x => Z ((WithLp.equiv 2 (Fin 2 → ℝ)).symm x)
  have heq_mp : MeasurePreserving ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm) volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have he2_mp : MeasurePreserving e2 volume volume := volume_preserving_finTwoArrow ℝ
  have hmp : MeasurePreserving (e2 ∘ (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm) volume volume :=
    he2_mp.comp heq_mp
  let h : ℝ × ℝ → ℝ := fun p => Z ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1, p.2])
  have h_sm : ContDiff ℝ 1 h := by
    have hlin : ContDiff ℝ 1 (fun p : ℝ × ℝ =>
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1, p.2] : Euc 2)) := by
      rw [contDiff_euclidean]
      intro j; fin_cases j
      · exact contDiff_fst
      · exact contDiff_snd
    exact hZ.comp hlin
  have h_zero : ∀ p : ℝ × ℝ, R ≤ |p.1| ∨ R ≤ |p.2| → h p = 0 := by
    intro p hp
    apply hsupp
    let u : Euc 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1, p.2]
    rcases hp with h1 | h2
    · exact h1.trans (coord_abs_le_norm2 u 0)
    · exact h2.trans (coord_abs_le_norm2 u 1)
  have h_supp_compact : HasCompactSupport h := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -R) (b := R) |>.prod (isCompact_Icc (a := -R) (b := R))) ?_
    intro p hp
    rw [Function.mem_support] at hp
    refine ⟨?_, ?_⟩
    · by_contra h1
      have : R ≤ |p.1| := by
        rw [Set.mem_Icc, not_and_or] at h1
        rw [le_abs]; rcases h1 with h1 | h1 <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
      exact hp (h_zero p (Or.inl this))
    · by_contra h2
      have : R ≤ |p.2| := by
        rw [Set.mem_Icc, not_and_or] at h2
        rw [le_abs]; rcases h2 with h2 | h2 <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
      exact hp (h_zero p (Or.inr this))
  have h1d_zero : ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → (∀ t : ℝ, R ≤ |t| → φ t = 0) →
      ∫ t : ℝ, deriv φ t = 0 := by
    intro φ hφ hφ0
    have hsub : Function.support (deriv φ) ⊆ Set.Ioc (-R - 1) (R + 1) := by
      intro t ht
      rw [Function.mem_support] at ht
      by_contra hout
      have hbig : R < |t| := by
        rw [Set.mem_Ioc, not_and_or] at hout
        rw [lt_abs]; rcases hout with ho | ho <;>
          [exact Or.inr (by linarith); exact Or.inl (by linarith)]
      have hev : ∀ᶠ s in nhds t, φ s = 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hbig] with s hs
        exact hφ0 s hs.le
      exact ht ((Filter.EventuallyEq.deriv_eq hev).trans (deriv_const t (0 : ℝ)))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-R - 1) (R + 1))
      (fun t ht => Function.notMem_support.mp fun h => ht (hsub h)),
      ← intervalIntegral.integral_of_le (by linarith : -R - 1 ≤ R + 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hφ.differentiable one_ne_zero t).hasDerivAt)
        ((hφ.continuous_deriv (by simp)).intervalIntegrable _ _),
      hφ0 (R + 1) (le_trans (by linarith) (le_abs_self _)),
      hφ0 (-R - 1) (by rw [show -R - 1 = -(R + 1) by ring, abs_neg]; exact le_trans (by linarith) (le_abs_self _)),
      sub_self]
  fin_cases i
  · let dh : ℝ × ℝ → ℝ := fun p => deriv (fun s => h (s, p.2)) p.1
    have hdh_eq : ∀ u : Euc 2, fderiv ℝ Z u (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
        dh ((e2 ∘ (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm) u) := by
      intro u
      have hin : HasDerivAt (fun s : ℝ => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s, u 1])
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (u 0) := by
        have h0s : HasDerivAt (fun s : ℝ => s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            (u 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (u 0) := by
          simpa using ((hasDerivAt_id (u 0)).smul_const
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
            ((u 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        refine h0s.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
        ext j; fin_cases j <;> simp
      have hu : (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u 0, u 1] = u := by
        ext j; fin_cases j <;> rfl
      have hZu : HasFDerivAt Z (fderiv ℝ Z u) ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u 0, u 1]) := by
        rw [hu]; exact (hZ.differentiable one_ne_zero u).hasFDerivAt
      have hcomp := hZu.comp_hasDerivAt (u 0) hin
      exact hcomp.deriv.symm
    have hdh_cont : Continuous dh := by
      have : dh = fun p => fderiv ℝ h p (1, 0) := funext fun p =>
        (hasDerivAt_fst_slice (h_sm.differentiable one_ne_zero p)).deriv
      rw [this]
      exact (h_sm.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdh_int : Integrable dh volume :=
      hdh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact h_supp_compact.isCompact fun p hp => by
        by_contra hout
        have hev : ∀ᶠ q in nhds p, h q = 0 :=
          Filter.eventually_of_mem ((isClosed_tsupport h).isOpen_compl.mem_nhds hout)
            fun q hq => image_eq_zero_of_notMem_tsupport hq
        have hev1 : ∀ᶠ s in nhds p.1, h (s, p.2) = 0 :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually hev
        exact hp ((Filter.EventuallyEq.deriv_eq hev1).trans (deriv_const p.1 0)))
    have hrew_i : (∫ u : Euc 2, fderiv ℝ Z u (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) =
        ∫ u : Euc 2, dh (((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans e2) u) :=
      integral_congr_ae (ae_of_all _ hdh_eq)
    change (∫ u : Euc 2, fderiv ℝ Z u (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) = 0
    rw [hrew_i, (show MeasurePreserving ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans e2) volume volume from he2_mp.comp heq_mp).integral_comp ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans e2).measurableEmbedding dh]
    exact (MeasureTheory.integral_prod_symm dh hdh_int).trans
      (integral_eq_zero_of_ae (ae_of_all _ fun y =>
        h1d_zero (fun s => h (s, y)) (h_sm.comp (contDiff_id.prodMk contDiff_const))
          fun s hs => h_zero (s, y) (Or.inl hs)))
  · let dh : ℝ × ℝ → ℝ := fun p => deriv (fun s => h (p.1, s)) p.2
    have hdh_eq : ∀ u : Euc 2, fderiv ℝ Z u (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
        dh ((e2 ∘ (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm) u) := by
      intro u
      have hin : HasDerivAt (fun s : ℝ => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u 0, s])
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (u 1) := by
        have h1s : HasDerivAt (fun s : ℝ => (u 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (u 1) := by
          simpa using ((hasDerivAt_id (u 1)).smul_const
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
            ((u 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        refine h1s.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
        ext j; fin_cases j <;> simp
      have hu : (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u 0, u 1] = u := by
        ext j; fin_cases j <;> rfl
      have hZu : HasFDerivAt Z (fderiv ℝ Z u) ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u 0, u 1]) := by
        rw [hu]; exact (hZ.differentiable one_ne_zero u).hasFDerivAt
      have hcomp := hZu.comp_hasDerivAt (u 1) hin
      exact hcomp.deriv.symm
    have hdh_cont : Continuous dh := by
      have : dh = fun p => fderiv ℝ h p (0, 1) := funext fun p =>
        (hasDerivAt_snd_slice (h_sm.differentiable one_ne_zero p)).deriv
      rw [this]
      exact (h_sm.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdh_supp : HasCompactSupport dh :=
      HasCompactSupport.of_support_subset_isCompact h_supp_compact.isCompact (fun p hp => by
          by_contra hout
          have hev : ∀ᶠ q in nhds p, h q = 0 :=
            Filter.eventually_of_mem ((isClosed_tsupport h).isOpen_compl.mem_nhds hout)
              fun q hq => image_eq_zero_of_notMem_tsupport hq
          have hev1 : ∀ᶠ s in nhds p.2, h (p.1, s) = 0 :=
            (continuous_const.prodMk continuous_id).continuousAt.eventually hev
          exact hp ((Filter.EventuallyEq.deriv_eq hev1).trans (deriv_const p.2 0)))
    have hdh_int : Integrable dh volume := hdh_cont.integrable_of_hasCompactSupport hdh_supp
    have hrew_i : (∫ u : Euc 2, fderiv ℝ Z u (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
        ∫ u : Euc 2, dh (((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans e2) u) :=
      integral_congr_ae (ae_of_all _ hdh_eq)
    change (∫ u : Euc 2, fderiv ℝ Z u (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) = 0
    rw [hrew_i, (show MeasurePreserving ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans e2) volume volume from he2_mp.comp heq_mp).integral_comp ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans e2).measurableEmbedding dh]
    exact (MeasureTheory.integral_prod dh hdh_int).trans
      (integral_eq_zero_of_ae (ae_of_all _ fun x =>
        h1d_zero (fun s => h (x, s)) (h_sm.comp (contDiff_const.prodMk contDiff_id))
          fun s hs => h_zero (x, s) (Or.inr hs)))

/-- Key algebraic identity: the Clifford torus has zero mean curvature in `S³`.
For any `z ∈ P` (`z₀² + z₁² = 1/2`, `z₂² + z₃² = 1/2`) and any two vectors `v₀, v₁ ∈ T_z P`
(orthogonal to both `z` and `cliffFlip z`),
`⟪v₁, v₁⟫ ⟪L v₀, v₀⟫ + ⟪v₀, v₀⟫ ⟪L v₁, v₁⟫ - 2 ⟪v₀, v₁⟫ ⟪L v₀, v₁⟫ = 0`. -/
lemma clifford_zero_mean_curvature {z v₀ v₁ : Euc 4}
    (h12 : z 0 ^ 2 + z 1 ^ 2 = 1 / 2) (h34 : z 2 ^ 2 + z 3 ^ 2 = 1 / 2)
    (hv₀_z : @inner ℝ (Euc 4) _ z v₀ = 0) (hv₀_n : @inner ℝ (Euc 4) _ (cliffFlip z) v₀ = 0)
    (hv₁_z : @inner ℝ (Euc 4) _ z v₁ = 0) (hv₁_n : @inner ℝ (Euc 4) _ (cliffFlip z) v₁ = 0) :
    @inner ℝ (Euc 4) _ v₁ v₁ * @inner ℝ (Euc 4) _ (cliffFlip v₀) v₀ +
      @inner ℝ (Euc 4) _ v₀ v₀ * @inner ℝ (Euc 4) _ (cliffFlip v₁) v₁ -
      2 * @inner ℝ (Euc 4) _ v₀ v₁ * @inner ℝ (Euc 4) _ (cliffFlip v₀) v₁ = 0 := by
  simp only [inner_vec4, cliffFlip_apply,
    vec4_0, vec4_1, vec4_2, vec4_3] at hv₀_z hv₀_n hv₁_z hv₁_n ⊢
  -- Express v₀, v₁ along the orthonormal basis e₁ = √2 (-z₁, z₀, 0, 0), e₂ = √2 (0, 0, -z₃, z₂)
  let a₀ := 2 * (-z 1 * v₀ 0 + z 0 * v₀ 1)
  let b₀ := 2 * (-z 3 * v₀ 2 + z 2 * v₀ 3)
  let a₁ := 2 * (-z 1 * v₁ 0 + z 0 * v₁ 1)
  let b₁ := 2 * (-z 3 * v₁ 2 + z 2 * v₁ 3)
  have h00 : z 0 * v₀ 0 + z 1 * v₀ 1 = 0 := by linarith
  have h01 : z 2 * v₀ 2 + z 3 * v₀ 3 = 0 := by linarith
  have h10 : z 0 * v₁ 0 + z 1 * v₁ 1 = 0 := by linarith
  have h11 : z 2 * v₁ 2 + z 3 * v₁ 3 = 0 := by linarith
  have hv₀0 : v₀ 0 = -z 1 * a₀ := by
    calc v₀ 0 = 2 * (z 0 ^ 2 + z 1 ^ 2) * v₀ 0 := by rw [h12]; ring
      _ = -z 1 * a₀ + 2 * z 0 * (z 0 * v₀ 0 + z 1 * v₀ 1) := by simp only [a₀]; ring
      _ = -z 1 * a₀ := by rw [h00]; ring
  have hv₀1 : v₀ 1 = z 0 * a₀ := by
    calc v₀ 1 = 2 * (z 0 ^ 2 + z 1 ^ 2) * v₀ 1 := by rw [h12]; ring
      _ = z 0 * a₀ + 2 * z 1 * (z 0 * v₀ 0 + z 1 * v₀ 1) := by simp only [a₀]; ring
      _ = z 0 * a₀ := by rw [h00]; ring
  have hv₀2 : v₀ 2 = -z 3 * b₀ := by
    calc v₀ 2 = 2 * (z 2 ^ 2 + z 3 ^ 2) * v₀ 2 := by rw [h34]; ring
      _ = -z 3 * b₀ + 2 * z 2 * (z 2 * v₀ 2 + z 3 * v₀ 3) := by simp only [b₀]; ring
      _ = -z 3 * b₀ := by rw [h01]; ring
  have hv₀3 : v₀ 3 = z 2 * b₀ := by
    calc v₀ 3 = 2 * (z 2 ^ 2 + z 3 ^ 2) * v₀ 3 := by rw [h34]; ring
      _ = z 2 * b₀ + 2 * z 3 * (z 2 * v₀ 2 + z 3 * v₀ 3) := by simp only [b₀]; ring
      _ = z 2 * b₀ := by rw [h01]; ring
  have hv₁0 : v₁ 0 = -z 1 * a₁ := by
    calc v₁ 0 = 2 * (z 0 ^ 2 + z 1 ^ 2) * v₁ 0 := by rw [h12]; ring
      _ = -z 1 * a₁ + 2 * z 0 * (z 0 * v₁ 0 + z 1 * v₁ 1) := by simp only [a₁]; ring
      _ = -z 1 * a₁ := by rw [h10]; ring
  have hv₁1 : v₁ 1 = z 0 * a₁ := by
    calc v₁ 1 = 2 * (z 0 ^ 2 + z 1 ^ 2) * v₁ 1 := by rw [h12]; ring
      _ = z 0 * a₁ + 2 * z 1 * (z 0 * v₁ 0 + z 1 * v₁ 1) := by simp only [a₁]; ring
      _ = z 0 * a₁ := by rw [h10]; ring
  have hv₁2 : v₁ 2 = -z 3 * b₁ := by
    calc v₁ 2 = 2 * (z 2 ^ 2 + z 3 ^ 2) * v₁ 2 := by rw [h34]; ring
      _ = -z 3 * b₁ + 2 * z 2 * (z 2 * v₁ 2 + z 3 * v₁ 3) := by simp only [b₁]; ring
      _ = -z 3 * b₁ := by rw [h11]; ring
  have hv₁3 : v₁ 3 = z 2 * b₁ := by
    calc v₁ 3 = 2 * (z 2 ^ 2 + z 3 ^ 2) * v₁ 3 := by rw [h34]; ring
      _ = z 2 * b₁ + 2 * z 3 * (z 2 * v₁ 2 + z 3 * v₁ 3) := by simp only [b₁]; ring
      _ = z 2 * b₁ := by rw [h11]; ring
  rw [hv₀0, hv₀1, hv₀2, hv₀3, hv₁0, hv₁1, hv₁2, hv₁3]
  calc _ = ((z 0 ^ 2 + z 1 ^ 2) * a₁ ^ 2 + (z 2 ^ 2 + z 3 ^ 2) * b₁ ^ 2) *
          (-(z 0 ^ 2 + z 1 ^ 2) * a₀ ^ 2 + (z 2 ^ 2 + z 3 ^ 2) * b₀ ^ 2) +
        ((z 0 ^ 2 + z 1 ^ 2) * a₀ ^ 2 + (z 2 ^ 2 + z 3 ^ 2) * b₀ ^ 2) *
          (-(z 0 ^ 2 + z 1 ^ 2) * a₁ ^ 2 + (z 2 ^ 2 + z 3 ^ 2) * b₁ ^ 2) -
        2 * ((z 0 ^ 2 + z 1 ^ 2) * (a₀ * a₁) + (z 2 ^ 2 + z 3 ^ 2) * (b₀ * b₁)) *
          (-(z 0 ^ 2 + z 1 ^ 2) * (a₀ * a₁) + (z 2 ^ 2 + z 3 ^ 2) * (b₀ * b₁)) := by ring
    _ = 0 := by rw [h12, h34]; ring

lemma hasFDerivAt_snd_slice {E₂ E₃ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] {X : ℝ × E₂ → E₃} {s : ℝ} {u : E₂}
    (hX : DifferentiableAt ℝ X (s, u)) :
    HasFDerivAt (fun y => X (s, y))
      ((fderiv ℝ X (s, u)).comp (ContinuousLinearMap.inr ℝ ℝ E₂)) u :=
  (hX.hasFDerivAt.comp u ((hasFDerivAt_const s u).prodMk (hasFDerivAt_id u))).congr_fderiv
    (ContinuousLinearMap.ext fun v => by simp)

lemma mixed_fderiv_euc2 {X : ℝ × Euc 2 → Euc 4} {u : Euc 2}
    (hX : ∀ᶠ p in nhds ((0 : ℝ), u), ContDiffAt ℝ ∞ X p) (e : Euc 2) :
    deriv (fun s => fderiv ℝ (fun y => X (s, y)) u e) 0 =
      fderiv ℝ (fun y => deriv (fun s => X (s, y)) 0) u e := by
  have hX0 : ContDiffAt ℝ ∞ X (0, u) := hX.self_of_nhds
  have hf2 : HasFDerivAt (fderiv ℝ X) (fderiv ℝ (fderiv ℝ X) (0, u)) (0, u) :=
    ((hX0.fderiv_right (m := ∞) infty_add_one_le).differentiableAt
      infty_ne_zero).hasFDerivAt
  have h1 : HasDerivAt (fun s => fderiv ℝ X (s, u) (0, e))
      ((fderiv ℝ (fderiv ℝ X) (0, u) (1, 0)) (0, e)) 0 :=
    (ContinuousLinearMap.apply ℝ (Euc 4) ((0 : ℝ), e)).hasFDerivAt.comp_hasDerivAt 0
      (hf2.comp_hasDerivAt 0
        (hasDerivAt_prodMk (hasDerivAt_id' 0) (hasDerivAt_const 0 u)))
  have h1' : deriv (fun s => fderiv ℝ (fun y => X (s, y)) u e) 0 =
      (fderiv ℝ (fderiv ℝ X) (0, u) (1, 0)) (0, e) := by
    refine (h1.congr_of_eventuallyEq ?_).deriv
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hX] with s hs
    exact congrArg (fun L => L e) (hasFDerivAt_snd_slice (hs.differentiableAt infty_ne_zero)).fderiv
  have h2 : HasFDerivAt (fun y => fderiv ℝ X (0, y) (1, 0))
      (((ContinuousLinearMap.apply ℝ (Euc 4) ((1 : ℝ), (0 : Euc 2))).comp
        (fderiv ℝ (fderiv ℝ X) (0, u))).comp (ContinuousLinearMap.inr ℝ ℝ (Euc 2))) u :=
    (ContinuousLinearMap.apply ℝ (Euc 4) ((1 : ℝ), (0 : Euc 2))).hasFDerivAt.comp u
      (hf2.comp u ((hasFDerivAt_const (0 : ℝ) u).prodMk (hasFDerivAt_id u)))
  have h2' : fderiv ℝ (fun y => deriv (fun s => X (s, y)) 0) u e =
      (fderiv ℝ (fderiv ℝ X) (0, u) (0, e)) (1, 0) := by
    have hev : (fun y => deriv (fun s => X (s, y)) 0) =ᶠ[nhds u]
        fun y => fderiv ℝ X (0, y) (1, 0) := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hX] with y hy
      exact (hasDerivAt_fst_slice (hy.differentiableAt infty_ne_zero)).deriv
    rw [hev.fderiv_eq, h2.fderiv]; rfl
  have hsym : (fderiv ℝ (fderiv ℝ X) (0, u) (1, 0)) (0, e) =
      (fderiv ℝ (fderiv ℝ X) (0, u) (0, e)) (1, 0) :=
    hX0.isSymmSndFDerivAt minSmooth_two_le_infty (1, 0) (0, e)
  rw [h1', h2', hsym]

lemma symm_fderiv_euc2 {Y : Euc 2 → Euc 4} {u : Euc 2}
    (hY : ContDiffAt ℝ ∞ Y u) (e₀ e₁ : Euc 2) :
    fderiv ℝ (fun y => fderiv ℝ Y y e₀) u e₁ =
      fderiv ℝ (fun y => fderiv ℝ Y y e₁) u e₀ := by
  have hd := ((hY.fderiv_right (m := ∞) infty_add_one_le).differentiableAt
    infty_ne_zero).hasFDerivAt
  have hfd : ∀ a b : Euc 2,
      fderiv ℝ (fun y => fderiv ℝ Y y a) u b = (fderiv ℝ (fderiv ℝ Y) u b) a := fun a b => by
    have h := ((ContinuousLinearMap.apply ℝ (Euc 4) a).hasFDerivAt.comp u hd).fderiv
    exact congrArg (fun L => L b) h
  rw [hfd e₀ e₁, hfd e₁ e₀]
  exact hY.isSymmSndFDerivAt minSmooth_two_le_infty e₁ e₀

lemma clifford_tangent_decomp {z Y₀ Y₁ V : Euc 4}
    (h12 : z 0 ^ 2 + z 1 ^ 2 = 1 / 2) (h34 : z 2 ^ 2 + z 3 ^ 2 = 1 / 2)
    (hY0_z : @inner ℝ (Euc 4) _ z Y₀ = 0) (hY0_n : @inner ℝ (Euc 4) _ (cliffFlip z) Y₀ = 0)
    (hY1_z : @inner ℝ (Euc 4) _ z Y₁ = 0) (hY1_n : @inner ℝ (Euc 4) _ (cliffFlip z) Y₁ = 0)
    (hV_z : @inner ℝ (Euc 4) _ z V = 0)
    (hD : 0 < @inner ℝ (Euc 4) _ Y₀ Y₀ * @inner ℝ (Euc 4) _ Y₁ Y₁ -
      @inner ℝ (Euc 4) _ Y₀ Y₁ ^ 2) :
    let E := @inner ℝ (Euc 4) _ Y₀ Y₀
    let F := @inner ℝ (Euc 4) _ Y₀ Y₁
    let G := @inner ℝ (Euc 4) _ Y₁ Y₁
    let D := E * G - F ^ 2
    let p₀ := @inner ℝ (Euc 4) _ V Y₀
    let p₁ := @inner ℝ (Euc 4) _ V Y₁
    V = ((G * p₀ - F * p₁) / D) • Y₀ + ((E * p₁ - F * p₀) / D) • Y₁ +
      (@inner ℝ (Euc 4) _ (cliffFlip z) V) • cliffFlip z := by
  intro E F G D p₀ p₁
  let N0 := cliffFlip z
  let a₀ := (G * p₀ - F * p₁) / D
  let a₁ := (E * p₁ - F * p₀) / D
  let R := V - (a₀ • Y₀ + a₁ • Y₁ + (@inner ℝ (Euc 4) _ N0 V) • N0)
  have hDne : D ≠ 0 := hD.ne'
  have hNz : @inner ℝ (Euc 4) _ z N0 = 0 := by
    simp only [N0, cliffFlip_apply, inner_vec4, vec4_0, vec4_1, vec4_2, vec4_3]; linarith
  have hNN : @inner ℝ (Euc 4) _ N0 N0 = 1 := by
    simp only [N0, cliffFlip_apply, inner_vec4, vec4_0, vec4_1, vec4_2, vec4_3]; linarith
  have hRz : @inner ℝ (Euc 4) _ z R = 0 := by
    simp only [R, inner_sub_right, inner_add_right, inner_smul_right, hV_z, hY0_z, hY1_z, hNz]
    ring
  have hRN : @inner ℝ (Euc 4) _ N0 R = 0 := by
    have h0n : @inner ℝ (Euc 4) _ N0 Y₀ = 0 := hY0_n
    have h1n : @inner ℝ (Euc 4) _ N0 Y₁ = 0 := hY1_n
    simp only [R, inner_sub_right, inner_add_right, inner_smul_right, h0n, h1n, hNN]
    ring
  have hR0 : @inner ℝ (Euc 4) _ Y₀ R = 0 := by
    have hN0' : @inner ℝ (Euc 4) _ Y₀ N0 = 0 := by rw [real_inner_comm]; exact hY0_n
    have hp0' : @inner ℝ (Euc 4) _ Y₀ V = p₀ := real_inner_comm _ _
    simp only [R, inner_sub_right, inner_add_right, inner_smul_right, hN0', hp0']
    change p₀ - (a₀ * E + a₁ * F + _ * 0) = 0
    simp only [a₀, a₁]; field_simp [hDne]; simp only [D]; ring
  have hR1 : @inner ℝ (Euc 4) _ Y₁ R = 0 := by
    have hN1' : @inner ℝ (Euc 4) _ Y₁ N0 = 0 := by rw [real_inner_comm]; exact hY1_n
    have hp1' : @inner ℝ (Euc 4) _ Y₁ V = p₁ := real_inner_comm _ _
    have hF' : @inner ℝ (Euc 4) _ Y₁ Y₀ = F := real_inner_comm _ _
    simp only [R, inner_sub_right, inner_add_right, inner_smul_right, hN1', hp1', hF']
    change p₁ - (a₀ * F + a₁ * G + _ * 0) = 0
    simp only [a₀, a₁]; field_simp [hDne]; simp only [D]; ring
  let ea : Euc 4 := vec4 (-z 1) (z 0) 0 0
  let eb : Euc 4 := vec4 0 0 (-z 3) (z 2)
  have hdec : ∀ w : Euc 4, @inner ℝ (Euc 4) _ z w = 0 → @inner ℝ (Euc 4) _ N0 w = 0 →
      w = (2 * @inner ℝ (Euc 4) _ ea w) • ea + (2 * @inner ℝ (Euc 4) _ eb w) • eb := by
    intro w hw1 hw2
    simp only [N0, cliffFlip_apply, inner_vec4, vec4_0, vec4_1, vec4_2, vec4_3, ea, eb] at hw1 hw2 ⊢
    have h01 : z 0 * w 0 + z 1 * w 1 = 0 := by linarith
    have h23 : z 2 * w 2 + z 3 * w 3 = 0 := by linarith
    ext j; fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, vec4_0, vec4_1, vec4_2, vec4_3]
    · linear_combination -2 * w 0 * h12 + 2 * z 0 * h01
    · linear_combination -2 * w 1 * h12 + 2 * z 1 * h01
    · linear_combination -2 * w 2 * h34 + 2 * z 2 * h23
    · linear_combination -2 * w 3 * h34 + 2 * z 3 * h23
  have hea_a : @inner ℝ (Euc 4) _ ea ea = 1 / 2 := by
    simp only [ea, inner_vec4, vec4_0, vec4_1, vec4_2, vec4_3]; linarith
  have heb_b : @inner ℝ (Euc 4) _ eb eb = 1 / 2 := by
    simp only [eb, inner_vec4, vec4_0, vec4_1, vec4_2, vec4_3]; linarith
  have hea_b : @inner ℝ (Euc 4) _ ea eb = 0 := by
    simp only [ea, eb, inner_vec4, vec4_0, vec4_1, vec4_2, vec4_3]; ring
  have heb_a : @inner ℝ (Euc 4) _ eb ea = 0 := by rw [real_inner_comm]; exact hea_b
  have hin2 : ∀ u v : Euc 4,
      @inner ℝ (Euc 4) _ z u = 0 → @inner ℝ (Euc 4) _ N0 u = 0 →
      @inner ℝ (Euc 4) _ z v = 0 → @inner ℝ (Euc 4) _ N0 v = 0 →
      @inner ℝ (Euc 4) _ u v =
        2 * (@inner ℝ (Euc 4) _ ea u * @inner ℝ (Euc 4) _ ea v +
          @inner ℝ (Euc 4) _ eb u * @inner ℝ (Euc 4) _ eb v) := by
    intro u v hu1 hu2 hv1 hv2
    conv_lhs => rw [hdec u hu1 hu2, hdec v hv1 hv2]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      hea_a, heb_b, hea_b, heb_a]
    ring
  let α₀ := @inner ℝ (Euc 4) _ ea Y₀; let β₀ := @inner ℝ (Euc 4) _ eb Y₀
  let α₁ := @inner ℝ (Euc 4) _ ea Y₁; let β₁ := @inner ℝ (Euc 4) _ eb Y₁
  let ρa := @inner ℝ (Euc 4) _ ea R; let ρb := @inner ℝ (Euc 4) _ eb R
  have hdet : 4 * (α₀ * β₁ - β₀ * α₁) ^ 2 = D := by
    have hE' : E = 2 * (α₀ ^ 2 + β₀ ^ 2) := by
      rw [sq, sq]; exact hin2 Y₀ Y₀ hY0_z hY0_n hY0_z hY0_n
    have hG' : G = 2 * (α₁ ^ 2 + β₁ ^ 2) := by
      rw [sq, sq]; exact hin2 Y₁ Y₁ hY1_z hY1_n hY1_z hY1_n
    have hF' : F = 2 * (α₀ * α₁ + β₀ * β₁) := hin2 Y₀ Y₁ hY0_z hY0_n hY1_z hY1_n
    simp only [D, hE', hG', hF']; ring
  have hdet_ne : α₀ * β₁ - β₀ * α₁ ≠ 0 := fun h0 => by rw [h0] at hdet; norm_num at hdet; linarith
  have heq0 : α₀ * ρa + β₀ * ρb = 0 := by
    have := (hin2 Y₀ R hY0_z hY0_n hRz hRN).symm.trans hR0; linarith
  have heq1 : α₁ * ρa + β₁ * ρb = 0 := by
    have := (hin2 Y₁ R hY1_z hY1_n hRz hRN).symm.trans hR1; linarith
  have hρa : ρa = 0 := (mul_eq_zero.mp (show (α₀ * β₁ - β₀ * α₁) * ρa = 0 by
    linear_combination β₁ * heq0 - β₀ * heq1)).resolve_left hdet_ne
  have hρb : ρb = 0 := (mul_eq_zero.mp (show (α₀ * β₁ - β₀ * α₁) * ρb = 0 by
    linear_combination -α₁ * heq0 + α₀ * heq1)).resolve_left hdet_ne
  have hRzero : R = 0 := by
    have hd := hdec R hRz hRN
    change R = (2 * ρa) • ea + (2 * ρb) • eb at hd
    simp [hd, hρa, hρb]
  exact sub_eq_zero.mp hRzero

lemma clifford_isMinimal (t : ℝ) : IsMinimalSurface (roundMetric.inner t) (Set.range cliffEmb) := by
  intro U K ψ Φ δ hU hK hKU hδ hψ_sm _ hψ_mem hΦ_sm hΦ0 hΦsupp
  let e₀ : Euc 2 := EuclideanSpace.single 0 1
  let e₁ : Euc 2 := EuclideanSpace.single 1 1
  let Dom : Set (ℝ × Euc 2) := Set.Ioo (-δ) δ ×ˢ U
  have hDom : IsOpen Dom := isOpen_Ioo.prod hU
  let X : ℝ × Euc 2 → Euc 4 := incS3 ∘ Φ
  have hX_sm : ∀ p ∈ Dom, ContDiffAt ℝ ∞ X p := fun p hp =>
    contDiffAt_of_prod_contMDiffAt ((contMDiff_incS3.comp_contMDiffOn hΦ_sm p hp).contMDiffAt (hDom.mem_nhds hp))
  let X₀ : ℝ × Euc 2 → Euc 4 := fun p => fderiv ℝ (fun u => X (p.1, u)) p.2 e₀
  let X₁ : ℝ × Euc 2 → Euc 4 := fun p => fderiv ℝ (fun u => X (p.1, u)) p.2 e₁
  have hXi_sm : ∀ (v : Euc 2), ∀ p ∈ Dom,
      ContDiffAt ℝ ∞ (fun q : ℝ × Euc 2 => fderiv ℝ (fun u => X (q.1, u)) q.2 v) p := by
    intro v p hp
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 2 => fderiv ℝ X q (0, v)) p :=
      ((hX_sm p hp).fderiv_right (m := ∞) infty_add_one_le).clm_apply contDiffAt_const
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hDom.mem_nhds hp] with q hq
    rcases q with ⟨qs, qu⟩
    have hd := hasFDerivAt_snd_slice (X := X) (s := qs) (u := qu)
      ((hX_sm (qs, qu) hq).differentiableAt infty_ne_zero)
    exact congrArg (fun L => L v) hd.fderiv
  let D : ℝ × Euc 2 → ℝ := fun p =>
    @inner ℝ (Euc 4) _ (X₀ p) (X₀ p) * @inner ℝ (Euc 4) _ (X₁ p) (X₁ p) -
      @inner ℝ (Euc 4) _ (X₀ p) (X₁ p) ^ 2
  have hD_sm : ∀ p ∈ Dom, ContDiffAt ℝ ∞ D p := fun p hp =>
    (((hXi_sm e₀ p hp).inner ℝ (hXi_sm e₀ p hp)).mul
      ((hXi_sm e₁ p hp).inner ℝ (hXi_sm e₁ p hp))).sub
      (((hXi_sm e₀ p hp).inner ℝ (hXi_sm e₁ p hp)).pow 2)
  -- Strictly positive D at s = 0 on U (since ψ is an immersion)
  have hD0_pos : ∀ u ∈ U, 0 < D (0, u) := by
    intro u hu
    have hX0_eq : ∀ v : Euc 2, fderiv ℝ (fun y => X (0, y)) u v =
        dInc (ψ u) (mfderiv (𝓡 2) (𝓡 3) ψ u v) := by
      intro v
      have hev : (fun y => X (0, y)) =ᶠ[nhds u] incS3 ∘ ψ := by
        filter_upwards [hU.mem_nhds hu] with y hy
        exact congrArg incS3 (hΦ0 y hy)
      rw [hev.fderiv_eq]
      have h1 : MDifferentiableAt (𝓡 2) (𝓡 3) ψ u :=
        ((hψ_sm u hu).contMDiffAt (hU.mem_nhds hu)).mdifferentiableAt infty_ne_zero
      have h2 : MDifferentiableAt (𝓡 3) (𝓡 4) incS3 (ψ u) :=
        contMDiff_incS3.mdifferentiableAt infty_ne_zero
      have hc := congrArg (fun L => L v) (mfderiv_comp u h2 h1)
      rwa [mfderiv_eq_fderiv] at hc
    have hv0_ne : X₀ (0, u) ≠ 0 := by
      intro h0
      have hlin := hX0_eq e₀
      change X₀ (0, u) = _ at hlin
      rw [h0] at hlin
      have hmf0 : mfderiv (𝓡 2) (𝓡 3) ψ u e₀ = mfderiv (𝓡 2) (𝓡 3) ψ u 0 := by
        apply dInc_injective (ψ u); simp [← hlin]
      have : e₀ = 0 := (hψ_mem u hu).2 hmf0
      have := congrArg (fun z : Euc 2 => z 0) this
      simp [e₀] at this
    -- Strict Cauchy-Schwarz since X₀(0, u) and X₁(0, u) are linearly independent
    have hnot_smul : ∀ c : ℝ, X₁ (0, u) ≠ c • X₀ (0, u) := by
      intro c hc
      have hmf : mfderiv (𝓡 2) (𝓡 3) ψ u e₁ = mfderiv (𝓡 2) (𝓡 3) ψ u (c • e₀) := by
        apply dInc_injective (ψ u)
        have hsm : mfderiv (𝓡 2) (𝓡 3) ψ u (c • e₀) = c • mfderiv (𝓡 2) (𝓡 3) ψ u e₀ :=
          (mfderiv (𝓡 2) (𝓡 3) ψ u).map_smul c e₀
        have hsm2 : dInc (ψ u) (c • mfderiv (𝓡 2) (𝓡 3) ψ u e₀) =
            c • dInc (ψ u) (mfderiv (𝓡 2) (𝓡 3) ψ u e₀) := (dInc (ψ u)).map_smul c _
        rw [hsm, hsm2, ← hX0_eq e₁, ← hX0_eq e₀]; exact hc
      have heq := congrArg (fun z : Euc 2 => z 1) ((hψ_mem u hu).2 hmf)
      simp [e₀, e₁] at heq
    let c : ℝ := @inner ℝ (Euc 4) _ (X₀ (0, u)) (X₁ (0, u)) /
      @inner ℝ (Euc 4) _ (X₀ (0, u)) (X₀ (0, u))
    have hEpos : 0 < @inner ℝ (Euc 4) _ (X₀ (0, u)) (X₀ (0, u)) :=
      real_inner_self_pos.mpr hv0_ne
    have hw_pos : 0 < @inner ℝ (Euc 4) _ (X₁ (0, u) - c • X₀ (0, u))
        (X₁ (0, u) - c • X₀ (0, u)) :=
      real_inner_self_pos.mpr (sub_ne_zero.mpr (hnot_smul c))
    have hmul : 0 < @inner ℝ (Euc 4) _ (X₀ (0, u)) (X₀ (0, u)) *
        @inner ℝ (Euc 4) _ (X₁ (0, u) - c • X₀ (0, u)) (X₁ (0, u) - c • X₀ (0, u)) :=
      mul_pos hEpos hw_pos
    have hsimp : @inner ℝ (Euc 4) _ (X₀ (0, u)) (X₀ (0, u)) *
        @inner ℝ (Euc 4) _ (X₁ (0, u) - c • X₀ (0, u)) (X₁ (0, u) - c • X₀ (0, u)) = D (0, u) := by
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
        real_inner_comm (X₁ (0, u)) (X₀ (0, u)), D, c]
      field_simp [hEpos.ne']; ring
    linarith
  -- By compactness of K, find ε ∈ (0, δ) with D > 0 on [-ε, ε] × K
  by_cases hKempty : K = ∅
  · subst hKempty; simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKempty
  have hD_open : IsOpen {p : ℝ × Euc 2 | p ∈ Dom ∧ 0 < D p} := by
    rw [Metric.isOpen_iff]
    intro p ⟨hp, hDp⟩
    exact Metric.isOpen_iff.mp hDom p hp |> fun _ => by
      have hev : ∀ᶠ q in nhds p, q ∈ Dom ∧ 0 < D q :=
        Filter.inter_mem (hDom.mem_nhds hp)
          ((hD_sm p hp).continuousAt.eventually (lt_mem_nhds hDp))
      exact Metric.mem_nhds_iff.mp hev
  have hslice : ({0} : Set ℝ) ×ˢ K ⊆ {p : ℝ × Euc 2 | p ∈ Dom ∧ 0 < D p} := by
    rintro ⟨_, u⟩ ⟨rfl, hu⟩
    exact ⟨⟨by simp [hδ], hKU hu⟩, hD0_pos u (hKU hu)⟩
  obtain ⟨V₁, V₂, hV₁, hV₂, h0V₁, hKV₂, hVsub⟩ :=
    generalized_tube_lemma isCompact_singleton hK hD_open hslice
  obtain ⟨ε₀, hε₀, hε₀sub⟩ := Metric.isOpen_iff.mp hV₁ 0 (h0V₁ rfl)
  let ε := min (ε₀ / 2) (δ / 2)
  have hε : 0 < ε := lt_min (half_pos hε₀) (half_pos hδ)
  have hbox_pos : ∀ p ∈ Set.Icc (-ε) ε ×ˢ K, p ∈ Dom ∧ 0 < D p := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    apply hVsub
    refine ⟨hε₀sub ?_, hKV₂ hu⟩
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt]
    have h1 : ε ≤ ε₀ / 2 := min_le_left _ _
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let A : ℝ × Euc 2 → ℝ := fun p => Real.sqrt (D p)
  have hA_sm : ∀ p ∈ Dom, 0 < D p → ContDiffAt ℝ ∞ A p := fun p hp hDp =>
    (hD_sm p hp).sqrt hDp.ne'
  let A' : ℝ × Euc 2 → ℝ := fun p => deriv (fun s => A (s, p.2)) p.1
  have hA'_cont : ContinuousOn A' (Set.Icc (-ε) ε ×ˢ K) := by
    intro p hp
    obtain ⟨hpD, hDp⟩ := hbox_pos p hp
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 2 => fderiv ℝ A q (1, 0)) p :=
      ((hA_sm p hpD hDp).fderiv_right (m := ∞) infty_add_one_le).clm_apply contDiffAt_const
    refine (h1.continuousAt.congr ?_).continuousWithinAt
    filter_upwards [hD_open.mem_nhds ⟨hpD, hDp⟩] with q ⟨hqD, hDq⟩
    exact (((hA_sm q hqD hDq).differentiableAt infty_ne_zero).hasFDerivAt.comp_hasDerivAt q.1
      (hasDerivAt_prodMk (hasDerivAt_id' q.1) (hasDerivAt_const q.1 q.2))).deriv.symm
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hA'_cont
  have hint : HasDerivAt (fun s => ∫ u in K, A (s, u)) (∫ u in K, A' (0, u)) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict K)
      (F := fun s u => A (s, u)) (F' := fun s u => A' (s, u)) (bound := fun _ : Euc 2 => B)
      (Metric.ball_mem_nhds 0 hε) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Metric.ball_mem_nhds 0 hε] with s hs
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt] at hs
      have hc : ContinuousOn (fun u => A (s, u)) K := fun u hu => by
        obtain ⟨hpD, hDp⟩ := hbox_pos (s, u) ⟨⟨hs.1.le, hs.2.le⟩, hu⟩
        exact (hA_sm (s, u) hpD hDp).continuousAt.comp_continuousWithinAt
          (continuous_const.prodMk continuous_id).continuousWithinAt
      exact hc.aestronglyMeasurable hK.measurableSet
    · have hc : ContinuousOn (fun u => A (0, u)) K := fun u hu => by
        obtain ⟨hpD, hDp⟩ := hbox_pos (0, u) ⟨⟨by linarith, by linarith⟩, hu⟩
        exact (hA_sm (0, u) hpD hDp).continuousAt.comp_continuousWithinAt
          (continuous_const.prodMk continuous_id).continuousWithinAt
      exact hc.integrableOn_compact hK
    · exact (hA'_cont.comp (Continuous.prodMk_right 0).continuousOn
        fun u hu => ⟨⟨by linarith, by linarith⟩, hu⟩).aestronglyMeasurable hK.measurableSet
    · refine ae_restrict_of_forall_mem hK.measurableSet fun u hu s hs => ?_
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt] at hs
      exact hB (s, u) ⟨⟨hs.1.le, hs.2.le⟩, hu⟩
    · exact integrableOn_const (hs := hK.measure_lt_top.ne)
    · refine ae_restrict_of_forall_mem hK.measurableSet fun u hu s hs => ?_
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt] at hs
      obtain ⟨hpD, hDp⟩ := hbox_pos (s, u) ⟨⟨hs.1.le, hs.2.le⟩, hu⟩
      have hd := ((hA_sm (s, u) hpD hDp).differentiableAt infty_ne_zero).hasFDerivAt.comp_hasDerivAt
        s (hasDerivAt_prodMk (hasDerivAt_id' s) (hasDerivAt_const s u))
      exact hd.congr_deriv hd.deriv.symm
  -- Identify A' (0, u) = ∂₀ Z₀ u + ∂₁ Z₁ u on U for compactly supported smooth Z₀, Z₁
  let Y : Euc 2 → Euc 4 := fun u => X (0, u)
  let Y₀ : Euc 2 → Euc 4 := fun u => X₀ (0, u)
  let Y₁ : Euc 2 → Euc 4 := fun u => X₁ (0, u)
  let V : Euc 2 → Euc 4 := fun u => deriv (fun s => X (s, u)) 0
  let E0 : Euc 2 → ℝ := fun u => @inner ℝ (Euc 4) _ (Y₀ u) (Y₀ u)
  let F0 : Euc 2 → ℝ := fun u => @inner ℝ (Euc 4) _ (Y₀ u) (Y₁ u)
  let G0 : Euc 2 → ℝ := fun u => @inner ℝ (Euc 4) _ (Y₁ u) (Y₁ u)
  let D0 : Euc 2 → ℝ := fun u => D (0, u)
  let a₀ : Euc 2 → ℝ := fun u =>
    (G0 u * @inner ℝ (Euc 4) _ (V u) (Y₀ u) - F0 u * @inner ℝ (Euc 4) _ (V u) (Y₁ u)) / D0 u
  let a₁ : Euc 2 → ℝ := fun u =>
    (E0 u * @inner ℝ (Euc 4) _ (V u) (Y₁ u) - F0 u * @inner ℝ (Euc 4) _ (V u) (Y₀ u)) / D0 u
  classical
  let Z₀ : Euc 2 → ℝ := fun u => if u ∈ U then a₀ u * Real.sqrt (D0 u) else 0
  let Z₁ : Euc 2 → ℝ := fun u => if u ∈ U then a₁ u * Real.sqrt (D0 u) else 0
  have hV_sm : ∀ u ∈ U, ContDiffAt ℝ ∞ V u := fun u hu => by
    have hp : ((0 : ℝ), u) ∈ Dom := ⟨by simp [hδ], hu⟩
    have h1 : ContDiffAt ℝ ∞ (fun y : Euc 2 => fderiv ℝ X (0, y) (1, 0)) u :=
      (((hX_sm (0, u) hp).fderiv_right (m := ∞) infty_add_one_le).clm_apply contDiffAt_const).comp u
        (contDiffAt_const.prodMk contDiffAt_id)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hu] with y hy
    exact (hasDerivAt_fst_slice (f := X) (r := 0) (y := y)
      ((hX_sm (0, y) ⟨by simp [hδ], hy⟩).differentiableAt infty_ne_zero)).deriv
  have hV_supp : ∀ u ∈ U, u ∉ K → V u = 0 := fun u hu huK => by
    refine (Filter.EventuallyEq.deriv_eq ?_).trans (deriv_const (0 : ℝ) (incS3 (ψ u)))
    filter_upwards [isOpen_Ioo.mem_nhds (by simp [hδ] : (0 : ℝ) ∈ Set.Ioo (-δ) δ)] with s hs
    exact congrArg incS3 (hΦsupp s hs u hu huK)
  have hZ_zero : ∀ u, u ∉ K → Z₀ u = 0 ∧ Z₁ u = 0 := fun u huK => by
    by_cases hu : u ∈ U
    · simp [Z₀, Z₁, hu, a₀, a₁, hV_supp u hu huK]
    · simp [Z₀, Z₁, hu]
  have hY0_sm : ∀ u ∈ U, ContDiffAt ℝ ∞ Y₀ u := fun u hu =>
    (hXi_sm e₀ (0, u) ⟨by simp [hδ], hu⟩).comp u (contDiffAt_const.prodMk contDiffAt_id)
  have hY1_sm : ∀ u ∈ U, ContDiffAt ℝ ∞ Y₁ u := fun u hu =>
    (hXi_sm e₁ (0, u) ⟨by simp [hδ], hu⟩).comp u (contDiffAt_const.prodMk contDiffAt_id)
  have hD0_sm : ∀ u ∈ U, ContDiffAt ℝ ∞ D0 u := fun u hu =>
    (hD_sm (0, u) ⟨by simp [hδ], hu⟩).comp u (contDiffAt_const.prodMk contDiffAt_id)
  have hZ0_sm : ContDiff ℝ 1 Z₀ := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ U
    · have ha : ContDiffAt ℝ ∞ (fun y => a₀ y * Real.sqrt (D0 y)) u :=
        ((((((hY1_sm u hu).inner ℝ (hY1_sm u hu)).mul ((hV_sm u hu).inner ℝ (hY0_sm u hu))).sub
          (((hY0_sm u hu).inner ℝ (hY1_sm u hu)).mul ((hV_sm u hu).inner ℝ (hY1_sm u hu)))).div
          (hD0_sm u hu) (hD0_pos u hu).ne').mul ((hD0_sm u hu).sqrt (hD0_pos u hu).ne'))
      exact (ha.of_le one_le_infty).congr_of_eventuallyEq (by
        filter_upwards [hU.mem_nhds hu] with y hy; simp [Z₀, hy])
    · have huK : u ∉ K := fun h => hu (hKU h)
      exact contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds huK] with y hy
        exact (hZ_zero y hy).1)
  have hZ1_sm : ContDiff ℝ 1 Z₁ := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ U
    · have ha : ContDiffAt ℝ ∞ (fun y => a₁ y * Real.sqrt (D0 y)) u :=
        ((((((hY0_sm u hu).inner ℝ (hY0_sm u hu)).mul ((hV_sm u hu).inner ℝ (hY1_sm u hu))).sub
          (((hY0_sm u hu).inner ℝ (hY1_sm u hu)).mul ((hV_sm u hu).inner ℝ (hY0_sm u hu)))).div
          (hD0_sm u hu) (hD0_pos u hu).ne').mul ((hD0_sm u hu).sqrt (hD0_pos u hu).ne'))
      exact (ha.of_le one_le_infty).congr_of_eventuallyEq (by
        filter_upwards [hU.mem_nhds hu] with y hy; simp [Z₁, hy])
    · have huK : u ∉ K := fun h => hu (hKU h)
      exact contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds huK] with y hy
        exact (hZ_zero y hy).2)
  -- Pointwise first variation identity on U: A' (0, u) = ∂₀ Z₀ u + ∂₁ Z₁ u
  have hdiv : ∀ u ∈ U, A' (0, u) =
      fderiv ℝ Z₀ u e₀ + fderiv ℝ Z₁ u e₁ := by
    intro u hu
    have hp : ((0 : ℝ), u) ∈ Dom := ⟨by simp [hδ], hu⟩
    have hX0 := hX_sm (0, u) hp
    -- Mixed partials: ∂_s X_i(0, u) = fderiv V u e_i
    have hmix : ∀ e : Euc 2,
        deriv (fun s => fderiv ℝ (fun y => X (s, y)) u e) 0 = fderiv ℝ V u e := by
      intro e
      exact mixed_fderiv_euc2 (Filter.eventually_of_mem (hDom.mem_nhds ⟨by simp [hδ], hu⟩) hX_sm) e
    -- Second spatial derivatives symmetric: Y_{ij} = fderiv Y_i u e_j
    have hY_sm : ContDiffAt ℝ ∞ Y u :=
      hX0.comp u (contDiffAt_const.prodMk contDiffAt_id)
    have hY_symm : fderiv ℝ Y₀ u e₁ = fderiv ℝ Y₁ u e₀ := symm_fderiv_euc2 hY_sm e₀ e₁
    -- Compute A' (0, u)
    have hX0d : HasDerivAt (fun s => X₀ (s, u)) (fderiv ℝ V u e₀) 0 := by
      have hd := ((hXi_sm e₀ (0, u) hp).differentiableAt infty_ne_zero).hasFDerivAt.comp_hasDerivAt
        0 (hasDerivAt_prodMk (hasDerivAt_id' 0) (hasDerivAt_const 0 u))
      exact hd.congr_deriv (hd.deriv.symm.trans (hmix e₀))
    have hX1d : HasDerivAt (fun s => X₁ (s, u)) (fderiv ℝ V u e₁) 0 := by
      have hd := ((hXi_sm e₁ (0, u) hp).differentiableAt infty_ne_zero).hasFDerivAt.comp_hasDerivAt
        0 (hasDerivAt_prodMk (hasDerivAt_id' 0) (hasDerivAt_const 0 u))
      exact hd.congr_deriv (hd.deriv.symm.trans (hmix e₁))
    have hEd : HasDerivAt (fun s => @inner ℝ (Euc 4) _ (X₀ (s, u)) (X₀ (s, u)))
        (2 * @inner ℝ (Euc 4) _ (fderiv ℝ V u e₀) (Y₀ u)) 0 := by
      refine (hX0d.inner ℝ hX0d).congr_deriv ?_
      have h0e : X₀ (0, u) = Y₀ u := rfl
      rw [h0e, real_inner_comm (Y₀ u)]; ring
    have hGd : HasDerivAt (fun s => @inner ℝ (Euc 4) _ (X₁ (s, u)) (X₁ (s, u)))
        (2 * @inner ℝ (Euc 4) _ (fderiv ℝ V u e₁) (Y₁ u)) 0 := by
      refine (hX1d.inner ℝ hX1d).congr_deriv ?_
      have h1e : X₁ (0, u) = Y₁ u := rfl
      rw [h1e, real_inner_comm (Y₁ u)]; ring
    have hFd : HasDerivAt (fun s => @inner ℝ (Euc 4) _ (X₀ (s, u)) (X₁ (s, u)))
        (@inner ℝ (Euc 4) _ (fderiv ℝ V u e₀) (Y₁ u) +
          @inner ℝ (Euc 4) _ (Y₀ u) (fderiv ℝ V u e₁)) 0 :=
      (hX0d.inner ℝ hX1d).congr_deriv (by
        change @inner ℝ (Euc 4) _ (Y₀ u) (fderiv ℝ V u e₁) +
          @inner ℝ (Euc 4) _ (fderiv ℝ V u e₀) (Y₁ u) = _; ring)
    have hA'val : A' (0, u) =
        (G0 u * @inner ℝ (Euc 4) _ (fderiv ℝ V u e₀) (Y₀ u) +
          E0 u * @inner ℝ (Euc 4) _ (fderiv ℝ V u e₁) (Y₁ u) -
          F0 u * (@inner ℝ (Euc 4) _ (fderiv ℝ V u e₀) (Y₁ u) +
            @inner ℝ (Euc 4) _ (fderiv ℝ V u e₁) (Y₀ u))) / Real.sqrt (D0 u) := by
      have hDd : HasDerivAt (fun s => A (s, u)) _ 0 :=
        ((hEd.mul hGd).sub (hFd.pow 2)).sqrt (hD0_pos u hu).ne'
      have hAeq : A' (0, u) = deriv (fun s => A (s, u)) 0 := rfl
      rw [hAeq, hDd.deriv]
      have hrc1 : @inner ℝ (Euc 4) _ (fderiv ℝ V u e₁) (Y₀ u) =
          @inner ℝ (Euc 4) _ (Y₀ u) (fderiv ℝ V u e₁) := real_inner_comm _ _
      rw [hrc1]
      have hpos : Real.sqrt (D0 u) ≠ 0 := (Real.sqrt_pos.mpr (hD0_pos u hu)).ne'
      change (_ / (2 * Real.sqrt (D0 u))) = _ / Real.sqrt (D0 u)
      field_simp [hpos]
      simp only [Nat.cast_ofNat, E0, F0, G0, Y₀, Y₁]; ring
    -- Apply product rule: ⟪∂_i V, Y_j⟫ = ∂_i ⟪V, Y_j⟫ - ⟪V, ∂_i Y_j⟫
    let p₀ : Euc 2 → ℝ := fun y => @inner ℝ (Euc 4) _ (V y) (Y₀ y)
    let p₁ : Euc 2 → ℝ := fun y => @inner ℝ (Euc 4) _ (V y) (Y₁ y)
    have hp_d : ∀ (e : Euc 2),
        fderiv ℝ p₀ u e = @inner ℝ (Euc 4) _ (fderiv ℝ V u e) (Y₀ u) +
          @inner ℝ (Euc 4) _ (V u) (fderiv ℝ Y₀ u e) ∧
        fderiv ℝ p₁ u e = @inner ℝ (Euc 4) _ (fderiv ℝ V u e) (Y₁ u) +
          @inner ℝ (Euc 4) _ (V u) (fderiv ℝ Y₁ u e) := fun e => by
      have hVd := ((hV_sm u hu).differentiableAt infty_ne_zero).hasFDerivAt
      have hY0d := ((hY0_sm u hu).differentiableAt infty_ne_zero).hasFDerivAt
      have hY1d := ((hY1_sm u hu).differentiableAt infty_ne_zero).hasFDerivAt
      refine ⟨(congrArg (fun L => L e) (hVd.inner ℝ hY0d).fderiv).trans (add_comm _ _),
        (congrArg (fun L => L e) (hVd.inner ℝ hY1d).fderiv).trans (add_comm _ _)⟩
    -- Decompose V u = a₀ u • Y₀ u + a₁ u • Y₁ u + η • cliffFlip (Y u) (since V u ⊥ Y u)
    have hY_mem : ψ u ∈ Set.range cliffEmb := (hψ_mem u hu).1
    have hYu_eq : Y u = (ψ u).1 := congrArg incS3 (hΦ0 u hu)
    have hY_quad : quadForm (Y u) = 0 := by
      rw [range_cliffEmb] at hY_mem; rw [hYu_eq]; exact hY_mem
    have hY_sq : Y u 0 ^ 2 + Y u 1 ^ 2 + Y u 2 ^ 2 + Y u 3 ^ 2 = 1 := by
      rw [hYu_eq]; exact s3_sum_sq (ψ u)
    have h12 : Y u 0 ^ 2 + Y u 1 ^ 2 = 1 / 2 := by simp only [quadForm] at hY_quad; linarith
    have h34 : Y u 2 ^ 2 + Y u 3 ^ 2 = 1 / 2 := by simp only [quadForm] at hY_quad; linarith
    have hY_orth : ∀ (e : Euc 2),
        @inner ℝ (Euc 4) _ (Y u) (fderiv ℝ Y u e) = 0 ∧
        @inner ℝ (Euc 4) _ (cliffFlip (Y u)) (fderiv ℝ Y u e) = 0 := fun e => by
      have hYd := ((hY_sm).differentiableAt infty_ne_zero).hasFDerivAt
      have hn : HasFDerivAt (fun y => @inner ℝ (Euc 4) _ (Y y) (Y y)) _ u := hYd.inner ℝ hYd
      have hn_c : (fun y => @inner ℝ (Euc 4) _ (Y y) (Y y)) = fun _ => (1 : ℝ) :=
        funext fun y => s3_inner_self (Φ (0, y))
      rw [hn_c] at hn
      have h1 : @inner ℝ (Euc 4) _ (Y u) (fderiv ℝ Y u e) +
          @inner ℝ (Euc 4) _ (fderiv ℝ Y u e) (Y u) = 0 :=
        congrArg (fun L => L e) (hn.unique (hasFDerivAt_const (1 : ℝ) u))
      have h1' : @inner ℝ (Euc 4) _ (Y u) (fderiv ℝ Y u e) = 0 := by
        have hrc : @inner ℝ (Euc 4) _ (fderiv ℝ Y u e) (Y u) =
          @inner ℝ (Euc 4) _ (Y u) (fderiv ℝ Y u e) := real_inner_comm _ _
        linarith
      have hqd := hasFDerivAt_quadForm (Y u)
      have hqc := hqd.comp u hYd
      have hqev : (fun _ => (0 : ℝ)) =ᶠ[nhds u] quadForm ∘ Y := by
        filter_upwards [hU.mem_nhds hu] with y hy
        have hm : quadForm (ψ y).1 = 0 := by
          have h := (hψ_mem y hy).1; rwa [range_cliffEmb] at h
        have hy0 : Y y = (ψ y).1 := congrArg Subtype.val (hΦ0 y hy)
        change 0 = quadForm (Y y); rw [hy0]; exact hm.symm
      have h2 : (-2 : ℝ) * @inner ℝ (Euc 4) _ (cliffFlip (Y u)) (fderiv ℝ Y u e) = 0 :=
        congrArg (fun L => L e) (hqc.unique ((hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq hqev.symm))
      exact ⟨h1', by linarith⟩
    have hV_orthY : @inner ℝ (Euc 4) _ (Y u) (V u) = 0 := by
      have hX_d : HasDerivAt (fun s => X (s, u)) (V u) 0 := by
        have hd := hasDerivAt_fst_slice (f := X) (r := 0) (y := u)
          (hX0.differentiableAt infty_ne_zero)
        exact hd.congr_deriv hd.deriv.symm
      have hin := hX_d.inner ℝ hX_d
      have hc : (fun s => @inner ℝ (Euc 4) _ (X (s, u)) (X (s, u))) = fun _ => (1 : ℝ) :=
        funext fun s => s3_inner_self (Φ (s, u))
      rw [hc] at hin
      have h : @inner ℝ (Euc 4) _ (Y u) (V u) + @inner ℝ (Euc 4) _ (V u) (Y u) = 0 :=
        hin.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
      have hrc : @inner ℝ (Euc 4) _ (V u) (Y u) = @inner ℝ (Euc 4) _ (Y u) (V u) :=
        real_inner_comm _ _
      linarith
    let N0 : Euc 4 := cliffFlip (Y u)
    let η : ℝ := @inner ℝ (Euc 4) _ N0 (V u)
    have hdecomp : V u = a₀ u • Y₀ u + a₁ u • Y₁ u + η • N0 :=
      clifford_tangent_decomp h12 h34 (hY_orth e₀).1 (hY_orth e₀).2
        (hY_orth e₁).1 (hY_orth e₁).2 hV_orthY (hD0_pos u hu)
    -- Normal second fundamental form ⟪N0, ∂_i Y_j⟫ = -⟪cliffFlip Y_i, Y_j⟫
    have hN_sff : ∀ (Yi : Euc 2 → Euc 4) (hYi : ContDiffAt ℝ ∞ Yi u) (Yj : Euc 4)
        (horth : ∀ y ∈ U, @inner ℝ (Euc 4) _ (cliffFlip (Y y)) (Yi y) = 0) (e : Euc 2),
        @inner ℝ (Euc 4) _ N0 (fderiv ℝ Yi u e) =
          -@inner ℝ (Euc 4) _ (cliffFlip (fderiv ℝ Y u e)) (Yi u) := by
      intro Yi hYi _ horth e
      have h1 := (cliffFlip.hasFDerivAt.comp u (hY_sm.differentiableAt infty_ne_zero).hasFDerivAt)
        |>.inner ℝ (hYi.differentiableAt infty_ne_zero).hasFDerivAt
      have hev : (fun y => @inner ℝ (Euc 4) _ (cliffFlip (Y y)) (Yi y)) =ᶠ[nhds u] fun _ => (0 : ℝ) := by
        filter_upwards [hU.mem_nhds hu] with y hy; exact horth y hy
      have h0 : @inner ℝ (Euc 4) _ N0 (fderiv ℝ Yi u e) +
          @inner ℝ (Euc 4) _ (cliffFlip (fderiv ℝ Y u e)) (Yi u) = 0 :=
        congrArg (fun L => L e) (h1.unique ((hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq hev))
      linarith
    have horth_all : ∀ y ∈ U,
        @inner ℝ (Euc 4) _ (cliffFlip (Y y)) (Y₀ y) = 0 ∧
        @inner ℝ (Euc 4) _ (cliffFlip (Y y)) (Y₁ y) = 0 := by
      intro y hy
      have hYy : ContDiffAt ℝ ∞ Y y :=
        (hX_sm (0, y) ⟨by simp [hδ], hy⟩).comp y (contDiffAt_const.prodMk contDiffAt_id)
      have hqd := hasFDerivAt_quadForm (Y y)
      have hqc := hqd.comp y (hYy.differentiableAt infty_ne_zero).hasFDerivAt
      have hqev : quadForm ∘ Y =ᶠ[nhds y] fun _ => (0 : ℝ) := by
        filter_upwards [hU.mem_nhds hy] with z hz
        have hm : quadForm (ψ z).1 = 0 := by
          have h := (hψ_mem z hz).1; rwa [range_cliffEmb] at h
        have hz0 : Y z = (ψ z).1 := congrArg Subtype.val (hΦ0 z hz)
        change quadForm (Y z) = 0; rw [hz0]; exact hm
      have hfd := hqc.unique ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hqev)
      have h0 : (-2 : ℝ) * @inner ℝ (Euc 4) _ (cliffFlip (Y y)) (fderiv ℝ Y y e₀) = 0 :=
        congrArg (fun L => L e₀) hfd
      have h1 : (-2 : ℝ) * @inner ℝ (Euc 4) _ (cliffFlip (Y y)) (fderiv ℝ Y y e₁) = 0 :=
        congrArg (fun L => L e₁) hfd
      exact ⟨by linarith, by linarith⟩
    have hsff00 := hN_sff Y₀ (hY0_sm u hu) (Y₀ u) (fun y hy => (horth_all y hy).1) e₀
    have hsff11 := hN_sff Y₁ (hY1_sm u hu) (Y₁ u) (fun y hy => (horth_all y hy).2) e₁
    have hsff01 := hN_sff Y₁ (hY1_sm u hu) (Y₁ u) (fun y hy => (horth_all y hy).2) e₀
    have hmc := clifford_zero_mean_curvature h12 h34 (hY_orth e₀).1 (hY_orth e₀).2
      (hY_orth e₁).1 (hY_orth e₁).2
    -- Derivatives of E0, F0, G0, D0 and Z₀, Z₁
    have hEFG_d : ∀ e : Euc 2,
        fderiv ℝ E0 u e = 2 * @inner ℝ (Euc 4) _ (Y₀ u) (fderiv ℝ Y₀ u e) ∧
        fderiv ℝ G0 u e = 2 * @inner ℝ (Euc 4) _ (Y₁ u) (fderiv ℝ Y₁ u e) ∧
        fderiv ℝ F0 u e = @inner ℝ (Euc 4) _ (Y₀ u) (fderiv ℝ Y₁ u e) +
          @inner ℝ (Euc 4) _ (fderiv ℝ Y₀ u e) (Y₁ u) := fun e => by
      have d0 := ((hY0_sm u hu).differentiableAt infty_ne_zero).hasFDerivAt
      have d1 := ((hY1_sm u hu).differentiableAt infty_ne_zero).hasFDerivAt
      refine ⟨?_, ?_, congrArg (fun L => L e) (d0.inner ℝ d1).fderiv⟩
      · have := congrArg (fun L => L e) (d0.inner ℝ d0).fderiv
        change fderiv ℝ E0 u e = @inner ℝ (Euc 4) _ (Y₀ u) (fderiv ℝ Y₀ u e) +
          @inner ℝ (Euc 4) _ (fderiv ℝ Y₀ u e) (Y₀ u) at this
        rw [this, real_inner_comm (fderiv ℝ Y₀ u e)]; ring
      · have := congrArg (fun L => L e) (d1.inner ℝ d1).fderiv
        change fderiv ℝ G0 u e = @inner ℝ (Euc 4) _ (Y₁ u) (fderiv ℝ Y₁ u e) +
          @inner ℝ (Euc 4) _ (fderiv ℝ Y₁ u e) (Y₁ u) at this
        rw [this, real_inner_comm (fderiv ℝ Y₁ u e)]; ring
    have hZ0_d : fderiv ℝ Z₀ u e₀ =
        ((fderiv ℝ G0 u e₀ * p₀ u + G0 u * fderiv ℝ p₀ u e₀ -
          (fderiv ℝ F0 u e₀ * p₁ u + F0 u * fderiv ℝ p₁ u e₀)) * D0 u -
          (G0 u * p₀ u - F0 u * p₁ u) *
            (fderiv ℝ E0 u e₀ * G0 u + E0 u * fderiv ℝ G0 u e₀ - 2 * F0 u * fderiv ℝ F0 u e₀) / 2) /
          (D0 u * Real.sqrt (D0 u)) := by
      have hDne : D0 u ≠ 0 := (hD0_pos u hu).ne'
      have hsne : Real.sqrt (D0 u) ≠ 0 := (Real.sqrt_pos.mpr (hD0_pos u hu)).ne'
      have hsq : Real.sqrt (D0 u) ^ 2 = D0 u := Real.sq_sqrt (hD0_pos u hu).le
      have hev : Z₀ =ᶠ[nhds u] fun y => (G0 y * p₀ y - F0 y * p₁ y) / Real.sqrt (D0 y) := by
        filter_upwards [hU.mem_nhds hu] with y hy
        have hsy : Real.sqrt (D0 y) ≠ 0 := (Real.sqrt_pos.mpr (hD0_pos y hy)).ne'
        have hsqy : Real.sqrt (D0 y) ^ 2 = D0 y := Real.sq_sqrt (hD0_pos y hy).le
        have hdy : D0 y ≠ 0 := (hD0_pos y hy).ne'
        simp only [Z₀, hy, ↓reduceIte, a₀, p₀, p₁]
        field_simp [hdy, hsy]; rw [hsqy]
      rw [hev.fderiv_eq]
      have dE : HasFDerivAt E0 (fderiv ℝ E0 u) u :=
        (((hY0_sm u hu).inner ℝ (hY0_sm u hu)).differentiableAt infty_ne_zero).hasFDerivAt
      have dG : HasFDerivAt G0 (fderiv ℝ G0 u) u :=
        (((hY1_sm u hu).inner ℝ (hY1_sm u hu)).differentiableAt infty_ne_zero).hasFDerivAt
      have dF : HasFDerivAt F0 (fderiv ℝ F0 u) u :=
        (((hY0_sm u hu).inner ℝ (hY1_sm u hu)).differentiableAt infty_ne_zero).hasFDerivAt
      have dp0 : HasFDerivAt p₀ (fderiv ℝ p₀ u) u :=
        (((hV_sm u hu).inner ℝ (hY0_sm u hu)).differentiableAt infty_ne_zero).hasFDerivAt
      have dp1 : HasFDerivAt p₁ (fderiv ℝ p₁ u) u :=
        (((hV_sm u hu).inner ℝ (hY1_sm u hu)).differentiableAt infty_ne_zero).hasFDerivAt
      have dNum : HasFDerivAt (fun y => G0 y * p₀ y - F0 y * p₁ y) _ u :=
        (dG.mul dp0).sub (dF.mul dp1)
      have dDen : HasFDerivAt (fun y => Real.sqrt (D0 y)) _ u :=
        ((dE.mul dG).sub (dF.pow 2)).sqrt hDne
      have hdq : HasFDerivAt (fun y => (G0 y * p₀ y - F0 y * p₁ y) * (Real.sqrt (D0 y))⁻¹) _ u :=
        dNum.mul ((hasDerivAt_inv hsne).comp_hasFDerivAt u dDen)
      have := congrArg (fun L => L e₀) hdq.fderiv
      simp only [← div_eq_mul_inv] at this
      change fderiv ℝ (fun y => (G0 y * p₀ y - F0 y * p₁ y) / Real.sqrt (D0 y)) u e₀ = _ at this
      rw [this]
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      change ((G0 u * p₀ u - F0 u * p₁ u) * (-(Real.sqrt (D0 u) ^ 2)⁻¹ *
          (1 / (2 * Real.sqrt (D0 u)) *
            (E0 u * fderiv ℝ G0 u e₀ + G0 u * fderiv ℝ E0 u e₀ -
              2 * F0 u ^ 1 * fderiv ℝ F0 u e₀))) +
        (Real.sqrt (D0 u))⁻¹ *
          (G0 u * fderiv ℝ p₀ u e₀ + p₀ u * fderiv ℝ G0 u e₀ -
            (F0 u * fderiv ℝ p₁ u e₀ + p₁ u * fderiv ℝ F0 u e₀))) = _
      field_simp [hDne, hsne]
      rw [hsq]; ring
    have hZ1_d : fderiv ℝ Z₁ u e₁ =
        ((fderiv ℝ E0 u e₁ * p₁ u + E0 u * fderiv ℝ p₁ u e₁ -
          (fderiv ℝ F0 u e₁ * p₀ u + F0 u * fderiv ℝ p₀ u e₁)) * D0 u -
          (E0 u * p₁ u - F0 u * p₀ u) *
            (fderiv ℝ E0 u e₁ * G0 u + E0 u * fderiv ℝ G0 u e₁ - 2 * F0 u * fderiv ℝ F0 u e₁) / 2) /
          (D0 u * Real.sqrt (D0 u)) := by
      have hDne : D0 u ≠ 0 := (hD0_pos u hu).ne'
      have hsne : Real.sqrt (D0 u) ≠ 0 := (Real.sqrt_pos.mpr (hD0_pos u hu)).ne'
      have hsq : Real.sqrt (D0 u) ^ 2 = D0 u := Real.sq_sqrt (hD0_pos u hu).le
      have hev : Z₁ =ᶠ[nhds u] fun y => (E0 y * p₁ y - F0 y * p₀ y) / Real.sqrt (D0 y) := by
        filter_upwards [hU.mem_nhds hu] with y hy
        have hsy : Real.sqrt (D0 y) ≠ 0 := (Real.sqrt_pos.mpr (hD0_pos y hy)).ne'
        have hsqy : Real.sqrt (D0 y) ^ 2 = D0 y := Real.sq_sqrt (hD0_pos y hy).le
        have hdy : D0 y ≠ 0 := (hD0_pos y hy).ne'
        simp only [Z₁, hy, ↓reduceIte, a₁, p₀, p₁]
        field_simp [hdy, hsy]; rw [hsqy]
      rw [hev.fderiv_eq]
      have dE : HasFDerivAt E0 (fderiv ℝ E0 u) u :=
        (((hY0_sm u hu).inner ℝ (hY0_sm u hu)).differentiableAt infty_ne_zero).hasFDerivAt
      have dG : HasFDerivAt G0 (fderiv ℝ G0 u) u :=
        (((hY1_sm u hu).inner ℝ (hY1_sm u hu)).differentiableAt infty_ne_zero).hasFDerivAt
      have dF : HasFDerivAt F0 (fderiv ℝ F0 u) u :=
        (((hY0_sm u hu).inner ℝ (hY1_sm u hu)).differentiableAt infty_ne_zero).hasFDerivAt
      have dp0 : HasFDerivAt p₀ (fderiv ℝ p₀ u) u :=
        (((hV_sm u hu).inner ℝ (hY0_sm u hu)).differentiableAt infty_ne_zero).hasFDerivAt
      have dp1 : HasFDerivAt p₁ (fderiv ℝ p₁ u) u :=
        (((hV_sm u hu).inner ℝ (hY1_sm u hu)).differentiableAt infty_ne_zero).hasFDerivAt
      have dNum : HasFDerivAt (fun y => E0 y * p₁ y - F0 y * p₀ y) _ u :=
        (dE.mul dp1).sub (dF.mul dp0)
      have dDen : HasFDerivAt (fun y => Real.sqrt (D0 y)) _ u :=
        ((dE.mul dG).sub (dF.pow 2)).sqrt hDne
      have hdq : HasFDerivAt (fun y => (E0 y * p₁ y - F0 y * p₀ y) * (Real.sqrt (D0 y))⁻¹) _ u :=
        dNum.mul ((hasDerivAt_inv hsne).comp_hasFDerivAt u dDen)
      have := congrArg (fun L => L e₁) hdq.fderiv
      simp only [← div_eq_mul_inv] at this
      change fderiv ℝ (fun y => (E0 y * p₁ y - F0 y * p₀ y) / Real.sqrt (D0 y)) u e₁ = _ at this
      rw [this]
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      change ((E0 u * p₁ u - F0 u * p₀ u) * (-(Real.sqrt (D0 u) ^ 2)⁻¹ *
          (1 / (2 * Real.sqrt (D0 u)) *
            (E0 u * fderiv ℝ G0 u e₁ + G0 u * fderiv ℝ E0 u e₁ -
              2 * F0 u ^ 1 * fderiv ℝ F0 u e₁))) +
        (Real.sqrt (D0 u))⁻¹ *
          (E0 u * fderiv ℝ p₁ u e₁ + p₁ u * fderiv ℝ E0 u e₁ -
            (F0 u * fderiv ℝ p₀ u e₁ + p₀ u * fderiv ℝ F0 u e₁))) = _
      field_simp [hDne, hsne]
      rw [hsq]; ring
    -- Combine: pure polynomial algebra + zero mean curvature hmc!
    rw [hA'val, hZ0_d, hZ1_d]
    have hDne : D0 u ≠ 0 := (hD0_pos u hu).ne'
    have hsne : Real.sqrt (D0 u) ≠ 0 := (Real.sqrt_pos.mpr (hD0_pos u hu)).ne'
    have hV00 : @inner ℝ (Euc 4) _ (V u) (fderiv ℝ Y₀ u e₀) =
        a₀ u * @inner ℝ (Euc 4) _ (Y₀ u) (fderiv ℝ Y₀ u e₀) +
        a₁ u * @inner ℝ (Euc 4) _ (Y₁ u) (fderiv ℝ Y₀ u e₀) -
        η * @inner ℝ (Euc 4) _ (cliffFlip (Y₀ u)) (Y₀ u) := by
      rw [hdecomp]
      simp only [inner_add_left, inner_smul_left, conj_trivial, hsff00]; ring
    have hV11 : @inner ℝ (Euc 4) _ (V u) (fderiv ℝ Y₁ u e₁) =
        a₀ u * @inner ℝ (Euc 4) _ (Y₀ u) (fderiv ℝ Y₁ u e₁) +
        a₁ u * @inner ℝ (Euc 4) _ (Y₁ u) (fderiv ℝ Y₁ u e₁) -
        η * @inner ℝ (Euc 4) _ (cliffFlip (Y₁ u)) (Y₁ u) := by
      rw [hdecomp]
      simp only [inner_add_left, inner_smul_left, conj_trivial, hsff11]; ring
    have hV01 : @inner ℝ (Euc 4) _ (V u) (fderiv ℝ Y₁ u e₀) =
        a₀ u * @inner ℝ (Euc 4) _ (Y₀ u) (fderiv ℝ Y₁ u e₀) +
        a₁ u * @inner ℝ (Euc 4) _ (Y₁ u) (fderiv ℝ Y₁ u e₀) -
        η * @inner ℝ (Euc 4) _ (cliffFlip (Y₀ u)) (Y₁ u) := by
      rw [hdecomp]
      simp only [inner_add_left, inner_smul_left, conj_trivial, hsff01]; ring
    have hV10 : @inner ℝ (Euc 4) _ (V u) (fderiv ℝ Y₀ u e₁) =
        @inner ℝ (Euc 4) _ (V u) (fderiv ℝ Y₁ u e₀) := by rw [hY_symm]
    have hp00 := (hp_d e₀).1; have hp10 := (hp_d e₀).2
    have hp01 := (hp_d e₁).1; have hp11 := (hp_d e₁).2
    rw [show @inner ℝ (Euc 4) _ (fderiv ℝ V u e₀) (Y₀ u) =
          fderiv ℝ p₀ u e₀ - @inner ℝ (Euc 4) _ (V u) (fderiv ℝ Y₀ u e₀) by linarith,
        show @inner ℝ (Euc 4) _ (fderiv ℝ V u e₁) (Y₁ u) =
          fderiv ℝ p₁ u e₁ - @inner ℝ (Euc 4) _ (V u) (fderiv ℝ Y₁ u e₁) by linarith,
        show @inner ℝ (Euc 4) _ (fderiv ℝ V u e₀) (Y₁ u) =
          fderiv ℝ p₁ u e₀ - @inner ℝ (Euc 4) _ (V u) (fderiv ℝ Y₁ u e₀) by linarith,
        show @inner ℝ (Euc 4) _ (fderiv ℝ V u e₁) (Y₀ u) =
          fderiv ℝ p₀ u e₁ - @inner ℝ (Euc 4) _ (V u) (fderiv ℝ Y₁ u e₀) by linarith,
        hV00, hV11, hV01,
        (hEFG_d e₀).1, (hEFG_d e₀).2.1, (hEFG_d e₀).2.2,
        (hEFG_d e₁).1, (hEFG_d e₁).2.1, (hEFG_d e₁).2.2,
        hY_symm, real_inner_comm (fderiv ℝ Y₁ u e₀) (Y₁ u),
        real_inner_comm (fderiv ℝ Y₀ u e₀) (Y₁ u)]
    have hDdef : D0 u = E0 u * G0 u - F0 u ^ 2 := rfl
    have hmc' : G0 u * @inner ℝ (Euc 4) _ (cliffFlip (Y₀ u)) (Y₀ u) +
        E0 u * @inner ℝ (Euc 4) _ (cliffFlip (Y₁ u)) (Y₁ u) -
        2 * F0 u * @inner ℝ (Euc 4) _ (cliffFlip (Y₀ u)) (Y₁ u) = 0 := hmc
    simp only [a₀, a₁]
    field_simp [hDne, hsne]
    rw [hDdef]
    linear_combination η * (E0 u * G0 u - F0 u ^ 2) * hmc'
  -- Integrate divergence over K = integral over Euc 2 = 0
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball (0 : Euc 2)
  let R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKR : ∀ u : Euc 2, R ≤ ‖u‖ → u ∉ K := fun u hu hmem => by
    have := hR₀ hmem; rw [Metric.mem_ball, dist_zero_right] at this
    linarith [le_max_left R₀ 1]
  have hdZ_zero : ∀ u : Euc 2, u ∉ K →
      fderiv ℝ Z₀ u e₀ = 0 ∧ fderiv ℝ Z₁ u e₁ = 0 := fun u huK => by
    have hev0 : Z₀ =ᶠ[nhds u] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds huK] with y hy
      exact (hZ_zero y hy).1
    have hev1 : Z₁ =ᶠ[nhds u] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds huK] with y hy
      exact (hZ_zero y hy).2
    simp [hev0.fderiv_eq, hev1.fderiv_eq]
  have hint_zero : ∫ u in K, A' (0, u) = 0 := by
    have hcongr : ∫ u in K, A' (0, u) =
        ∫ u in K, (fderiv ℝ Z₀ u e₀ + fderiv ℝ Z₁ u e₁) :=
      setIntegral_congr_fun hK.measurableSet fun u hu => hdiv u (hKU hu)
    rw [hcongr, setIntegral_eq_integral_of_forall_compl_eq_zero fun u huK => by
      simp [(hdZ_zero u huK).1, (hdZ_zero u huK).2]]
    have hi0 : Integrable (fun u => fderiv ℝ Z₀ u e₀) volume :=
      ((hZ0_sm.continuous_fderiv (by simp)).clm_apply continuous_const)
        |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hK fun u hu => by
          by_contra huK; exact hu (hdZ_zero u huK).1)
    have hi1 : Integrable (fun u => fderiv ℝ Z₁ u e₁) volume :=
      ((hZ1_sm.continuous_fderiv (by simp)).clm_apply continuous_const)
        |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hK fun u hu => by
          by_contra huK; exact hu (hdZ_zero u huK).2)
    rw [integral_add hi0 hi1,
      integral_partial_eq_zero 0 hZ0_sm hR (fun u hu => (hZ_zero u (hKR u hu)).1),
      integral_partial_eq_zero 1 hZ1_sm hR (fun u hu => (hZ_zero u (hKR u hu)).2), add_zero]
  rw [hint_zero] at hint
  refine hint.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds 0 hε] with s hs
  rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt] at hs
  have hsδ : s ∈ Set.Ioo (-δ) δ := by
    have : ε ≤ δ / 2 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  refine setIntegral_congr_fun hK.measurableSet fun u hu => ?_
  have hmd : MDifferentiableAt (𝓡 2) (𝓡 3) (fun y => Φ (s, y)) u :=
    (((hΦ_sm (s, u) ⟨hsδ, hKU hu⟩).contMDiffAt (hDom.mem_nhds ⟨hsδ, hKU hu⟩)).comp u
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt infty_ne_zero
  exact areaDensity_s3_eq t hmd

/-- Any linear isometry of `ℝ⁴` preserves minimal surfaces in `(S³, roundMetric)`. -/
noncomputable def isoS3 (R : Euc 4 ≃ₗᵢ[ℝ] Euc 4) (p : S3) : S3 :=
  ⟨R p.1, by simp [s3_norm p]⟩

lemma contMDiff_isoS3 (R : Euc 4 ≃ₗᵢ[ℝ] Euc 4) : ContMDiff (𝓡 3) (𝓡 3) ∞ (isoS3 R) :=
  contMDiff_toS3 (R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff.comp
    contMDiff_incS3) fun p => (isoS3 R p).2

lemma isMinimalSurface_isoS3 (t : ℝ) (R : Euc 4 ≃ₗᵢ[ℝ] Euc 4) {Sigma : Set S3}
    (hmin : IsMinimalSurface (roundMetric.inner t) Sigma) :
    IsMinimalSurface (roundMetric.inner t) (isoS3 R '' Sigma) := by
  intro U K ψ Φ δ hU hK hKU hδ hψ_sm hψ_inj hψ_mem hΦ_sm hΦ0 hΦsupp
  let ψ' : Euc 2 → S3 := isoS3 R.symm ∘ ψ
  let Φ' : ℝ × Euc 2 → S3 := isoS3 R.symm ∘ Φ
  have hlinv : ∀ p : S3, isoS3 R (isoS3 R.symm p) = p := fun p => Subtype.ext (R.apply_symm_apply p.1)
  have hrinv : ∀ p : S3, isoS3 R.symm (isoS3 R p) = p := fun p => Subtype.ext (R.symm_apply_apply p.1)
  have hvar := hmin U K ψ' Φ' δ hU hK hKU hδ
    ((contMDiff_isoS3 R.symm).comp_contMDiffOn hψ_sm)
    (fun x hx y hy h => hψ_inj hx hy (by simpa [ψ', hlinv] using congrArg (isoS3 R) h))
    (fun u hu => ⟨by
        obtain ⟨q, hq, hqeq⟩ := (hψ_mem u hu).1
        simpa [ψ', ← hqeq, hrinv] using hq,
      fun v₁ v₂ hv => by
        have h1 : MDifferentiableAt (𝓡 2) (𝓡 3) ψ u :=
          ((hψ_sm u hu).contMDiffAt (hU.mem_nhds hu)).mdifferentiableAt infty_ne_zero
        have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) (isoS3 R.symm) (ψ u) :=
          (contMDiff_isoS3 R.symm).mdifferentiableAt infty_ne_zero
        have h3 : MDifferentiableAt (𝓡 3) (𝓡 3) (isoS3 R) (ψ' u) :=
          (contMDiff_isoS3 R).mdifferentiableAt infty_ne_zero
        have hc : mfderiv (𝓡 2) (𝓡 3) ψ u =
            (mfderiv (𝓡 3) (𝓡 3) (isoS3 R) (ψ' u)).comp (mfderiv (𝓡 2) (𝓡 3) ψ' u) := by
          rw [← mfderiv_comp u h3 (h2.comp u h1)]
          have : isoS3 R ∘ ψ' = ψ := funext fun y => hlinv (ψ y)
          rw [this]
        apply (hψ_mem u hu).2
        exact (congrArg (fun L => L v₁) hc).trans
          ((congrArg (mfderiv (𝓡 3) (𝓡 3) (isoS3 R) (ψ' u)) hv).trans
            (congrArg (fun L => L v₂) hc).symm)⟩)
    ((contMDiff_isoS3 R.symm).comp_contMDiffOn hΦ_sm)
    (fun u hu => congrArg (isoS3 R.symm) (hΦ0 u hu))
    (fun s hs u hu huK => congrArg (isoS3 R.symm) (hΦsupp s hs u hu huK))
  refine hvar.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds (by simp [hδ] : (0 : ℝ) ∈ Set.Ioo (-δ) δ)] with s hs
  refine setIntegral_congr_fun hK.measurableSet fun u hu => ?_
  have hmd : MDifferentiableAt (𝓡 2) (𝓡 3) (fun y => Φ (s, y)) u :=
    (((hΦ_sm (s, u) ⟨hs, hKU hu⟩).contMDiffAt
      ((isOpen_Ioo.prod hU).mem_nhds ⟨hs, hKU hu⟩)).comp u
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt infty_ne_zero
  have hmd' : MDifferentiableAt (𝓡 2) (𝓡 3) (fun y => Φ' (s, y)) u :=
    ((contMDiff_isoS3 R.symm).mdifferentiableAt infty_ne_zero).comp u hmd
  rw [areaDensity_s3_eq t hmd, areaDensity_s3_eq t hmd']
  have hfd : ∀ v : Euc 2, fderiv ℝ (incS3 ∘ fun y => Φ' (s, y)) u v =
      R.symm (fderiv ℝ (incS3 ∘ fun y => Φ (s, y)) u v) := fun v => by
    have hd : DifferentiableAt ℝ (incS3 ∘ fun y => Φ (s, y)) u :=
      ((contMDiff_incS3.mdifferentiableAt infty_ne_zero).comp u hmd).differentiableAt
    have hL := R.symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt (x := (Φ (s, u)).1)
    exact congrArg (fun L => L v) (hL.comp u hd.hasFDerivAt).fderiv
  simp only [hfd, LinearIsometryEquiv.inner_map_map]

/-! ## Section 6: Smooth `1`-parameter family of rotated Clifford tori -/

noncomputable def rotAB (a b : ℝ) : Euc 4 ≃ₗᵢ[ℝ] Euc 4 where
  toFun := fun x => vec4
    (x 0 * Real.cos a - x 2 * Real.sin a)
    (x 1 * Real.cos b - x 3 * Real.sin b)
    (x 0 * Real.sin a + x 2 * Real.cos a)
    (x 1 * Real.sin b + x 3 * Real.cos b)
  invFun := fun x => vec4
    (x 0 * Real.cos a + x 2 * Real.sin a)
    (x 1 * Real.cos b + x 3 * Real.sin b)
    (-x 0 * Real.sin a + x 2 * Real.cos a)
    (-x 1 * Real.sin b + x 3 * Real.cos b)
  map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
  map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring
  left_inv := fun x => by
    have ha := Real.sin_sq_add_cos_sq a
    have hb := Real.sin_sq_add_cos_sq b
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vec4_0, vec4_1, vec4_2, vec4_3]
    · linear_combination x 0 * ha
    · linear_combination x 1 * hb
    · linear_combination x 2 * ha
    · linear_combination x 3 * hb
  right_inv := fun x => by
    have ha := Real.sin_sq_add_cos_sq a
    have hb := Real.sin_sq_add_cos_sq b
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vec4_0, vec4_1, vec4_2, vec4_3]
    · linear_combination x 0 * ha
    · linear_combination x 1 * hb
    · linear_combination x 2 * ha
    · linear_combination x 3 * hb
  norm_map' := fun x => by
    have ha := Real.sin_sq_add_cos_sq a
    have hb := Real.sin_sq_add_cos_sq b
    have hsq : ∀ z : Euc 4, ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := fun z => by
      rw [← real_inner_self_eq_norm_sq, inner_vec4]; ring
    let w := vec4 (x 0 * Real.cos a - x 2 * Real.sin a) (x 1 * Real.cos b - x 3 * Real.sin b)
      (x 0 * Real.sin a + x 2 * Real.cos a) (x 1 * Real.sin b + x 3 * Real.cos b)
    change ‖w‖ = ‖x‖
    have h : ‖w‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hsq, hsq]; simp only [w, vec4_0, vec4_1, vec4_2, vec4_3]
      calc _ = (x 0 ^ 2 + x 2 ^ 2) * (Real.sin a ^ 2 + Real.cos a ^ 2) +
            (x 1 ^ 2 + x 3 ^ 2) * (Real.sin b ^ 2 + Real.cos b ^ 2) := by ring
        _ = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by rw [ha, hb]; ring
    nlinarith [norm_nonneg x, norm_nonneg w]

@[simp] lemma rotAB_apply (a b : ℝ) (x : Euc 4) :
    rotAB a b x = vec4 (x 0 * Real.cos a - x 2 * Real.sin a)
      (x 1 * Real.cos b - x 3 * Real.sin b)
      (x 0 * Real.sin a + x 2 * Real.cos a)
      (x 1 * Real.sin b + x 3 * Real.cos b) := rfl

@[simp] lemma rotAB_symm_apply (a b : ℝ) (x : Euc 4) :
    (rotAB a b).symm x = vec4 (x 0 * Real.cos a + x 2 * Real.sin a)
      (x 1 * Real.cos b + x 3 * Real.sin b)
      (-x 0 * Real.sin a + x 2 * Real.cos a)
      (-x 1 * Real.sin b + x 3 * Real.cos b) := rfl

noncomputable def alphaFn (t : ℝ) : ℝ := t / (10 * Real.sqrt (1 + t ^ 2))

noncomputable def betaFn (t : ℝ) : ℝ := alphaFn t * Real.cos (Real.pi / 2 * t)

lemma alphaFn_abs_lt (t : ℝ) : |alphaFn t| < 1 / 10 := by
  have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hlt : |t| < Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
  rw [alphaFn, abs_div, abs_of_pos (by positivity : 0 < 10 * Real.sqrt (1 + t ^ 2)),
    div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma betaFn_abs_lt (t : ℝ) : |betaFn t| < 1 / 10 := by
  rw [betaFn, abs_mul]
  calc |alphaFn t| * |Real.cos (Real.pi / 2 * t)|
      ≤ |alphaFn t| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
    _ = |alphaFn t| := mul_one _
    _ < 1 / 10 := alphaFn_abs_lt t

lemma alphaFn_zero : alphaFn 0 = 0 := by simp [alphaFn]
lemma betaFn_zero : betaFn 0 = 0 := by simp [betaFn, alphaFn_zero]

lemma alphaFn_ne_zero {t : ℝ} (ht : t ≠ 0) : alphaFn t ≠ 0 :=
  div_ne_zero ht (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by positivity)).ne')

lemma contDiff_alphaFn : ContDiff ℝ ∞ alphaFn :=
  contDiff_id.div (contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).sqrt
    fun t => by positivity)) fun t => by positivity

lemma contDiff_betaFn : ContDiff ℝ ∞ betaFn :=
  contDiff_alphaFn.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

noncomputable def coeffA (t : ℝ) (q : T2) : ℝ :=
  Real.sin (2 * alphaFn t) * cosCircle q.1 * cosCircle q.2 +
    Real.sin (2 * betaFn t) * sinCircle q.1 * sinCircle q.2

noncomputable def coeffB (t : ℝ) (q : T2) : ℝ :=
  Real.cos (2 * alphaFn t) * (cosCircle q.1 ^ 2 + cosCircle q.2 ^ 2) / 2 +
    Real.cos (2 * betaFn t) * (sinCircle q.1 ^ 2 + sinCircle q.2 ^ 2) / 2

noncomputable def coeffC (t : ℝ) (q : T2) : ℝ :=
  (Real.cos (2 * alphaFn t) - Real.cos (2 * betaFn t)) *
    (cosCircle q.1 ^ 2 - cosCircle q.2 ^ 2) / 2

lemma quadForm_rotAB_cliffExp (t s : ℝ) (q : T2) :
    quadForm ((rotAB (alphaFn t) (betaFn t)).symm (cliffExpVec s q)) =
      coeffC t q + coeffA t q * Real.cos (2 * s) - coeffB t q * Real.sin (2 * s) := by
  obtain ⟨x, rfl⟩ := quot2_surjective q
  have hca := Real.cos_two_mul (alphaFn t)
  have hcb := Real.cos_two_mul (betaFn t)
  have hsa := Real.sin_two_mul (alphaFn t)
  have hsb := Real.sin_two_mul (betaFn t)
  have hcs := Real.cos_two_mul s
  have hss := Real.sin_two_mul s
  have hsc := Real.sin_sq_add_cos_sq s
  have hca2 := Real.sin_sq_add_cos_sq (alphaFn t)
  have hcb2 := Real.sin_sq_add_cos_sq (betaFn t)
  have hx0 := Real.sin_sq_add_cos_sq (x 0)
  have hx1 := Real.sin_sq_add_cos_sq (x 1)
  have hr2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring
  simp only [quadForm, rotAB_symm_apply, cliffExpVec, cliffFlip_apply,
    coeffA, coeffB, coeffC, quot2, cosCircle_coe, sinCircle_coe, cliffVec,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec4_0, vec4_1, vec4_2, vec4_3]
  rw [hsa, hsb, hss, hca, hcb, hcs]
  have h0' : Real.sin (x 0) ^ 2 = 1 - Real.cos (x 0) ^ 2 := by linarith [hx0]
  have h1' : Real.sin (x 1) ^ 2 = 1 - Real.cos (x 1) ^ 2 := by linarith [hx1]
  have hsc_s : Real.sin s ^ 2 = 1 - Real.cos s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
  have hsc_a : Real.sin (alphaFn t) ^ 2 = 1 - Real.cos (alphaFn t) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (alphaFn t)]
  have hsc_b : Real.sin (betaFn t) ^ 2 = 1 - Real.cos (betaFn t) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (betaFn t)]
  set r := (Real.sqrt 2)⁻¹
  have hr2' : r ^ 2 = 1 / 2 := hr2
  have hrepl : ∀ k : ℕ, r ^ (2 + k) = (1 / 2) * r ^ k := fun k => by rw [pow_add, hr2']
  ring_nf
  simp only [hr2', h0', h1', hsc_s, hsc_a, hsc_b]
  ring

lemma cos_small_gt {y : ℝ} (hy : |y| ≤ 1 / 5) : 9 / 10 < Real.cos y := by
  have h1 : 1 - y ^ 2 / 2 ≤ Real.cos y := by
    have := Real.one_sub_sq_div_two_le_cos (x := y)
    exact this
  have h2 : y ^ 2 ≤ 1 / 25 := by
    have := abs_le.mp hy; nlinarith
  linarith

lemma sin_abs_le_abs (y : ℝ) : |Real.sin y| ≤ |y| := Real.abs_sin_le_abs

lemma coeffB_gt (t : ℝ) (q : T2) : 9 / 10 < coeffB t q := by
  obtain ⟨x, rfl⟩ := quot2_surjective q
  have ha : 9 / 10 < Real.cos (2 * alphaFn t) :=
    cos_small_gt (by have := alphaFn_abs_lt t; rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
  have hb : 9 / 10 < Real.cos (2 * betaFn t) :=
    cos_small_gt (by have := betaFn_abs_lt t; rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
  have hw1 : 0 ≤ (Real.cos (x 0) ^ 2 + Real.cos (x 1) ^ 2) / 2 := by positivity
  have hw2 : 0 ≤ (Real.sin (x 0) ^ 2 + Real.sin (x 1) ^ 2) / 2 := by positivity
  have hsum : (Real.cos (x 0) ^ 2 + Real.cos (x 1) ^ 2) / 2 +
      (Real.sin (x 0) ^ 2 + Real.sin (x 1) ^ 2) / 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq (x 0), Real.sin_sq_add_cos_sq (x 1)]
  simp only [coeffB, quot2, cosCircle_coe, sinCircle_coe]
  have h1 : 9 / 10 * ((Real.cos (x 0) ^ 2 + Real.cos (x 1) ^ 2) / 2) ≤
      Real.cos (2 * alphaFn t) * ((Real.cos (x 0) ^ 2 + Real.cos (x 1) ^ 2) / 2) :=
    mul_le_mul_of_nonneg_right ha.le hw1
  have h2 : 9 / 10 * ((Real.sin (x 0) ^ 2 + Real.sin (x 1) ^ 2) / 2) ≤
      Real.cos (2 * betaFn t) * ((Real.sin (x 0) ^ 2 + Real.sin (x 1) ^ 2) / 2) :=
    mul_le_mul_of_nonneg_right hb.le hw2
  rcases eq_or_lt_of_le hw1 with h0 | hpos
  · have hw2' : (Real.sin (x 0) ^ 2 + Real.sin (x 1) ^ 2) / 2 = 1 := by linarith
    have : 9 / 10 * 1 < Real.cos (2 * betaFn t) * 1 := by linarith
    rw [← hw2'] at this; linarith
  · have : 9 / 10 * ((Real.cos (x 0) ^ 2 + Real.cos (x 1) ^ 2) / 2) <
        Real.cos (2 * alphaFn t) * ((Real.cos (x 0) ^ 2 + Real.cos (x 1) ^ 2) / 2) :=
      mul_lt_mul_of_pos_right ha hpos
    linarith

lemma coeffA_abs_le (t : ℝ) (q : T2) : |coeffA t q| ≤ 2 / 5 := by
  obtain ⟨x, rfl⟩ := quot2_surjective q
  have ha : |Real.sin (2 * alphaFn t)| ≤ 1 / 5 :=
    (Real.abs_sin_le_abs).trans (by
      have := alphaFn_abs_lt t; rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
  have hb : |Real.sin (2 * betaFn t)| ≤ 1 / 5 :=
    (Real.abs_sin_le_abs).trans (by
      have := betaFn_abs_lt t; rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
  have hc0 : |Real.cos (x 0) * Real.cos (x 1)| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have hs0 : |Real.sin (x 0) * Real.sin (x 1)| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  simp only [coeffA, quot2, cosCircle_coe, sinCircle_coe]
  refine (abs_add_le _ _).trans ?_
  have hmul1 : Real.sin (2 * alphaFn t) * Real.cos (x 0) * Real.cos (x 1) =
      Real.sin (2 * alphaFn t) * (Real.cos (x 0) * Real.cos (x 1)) := by ring
  have hmul2 : Real.sin (2 * betaFn t) * Real.sin (x 0) * Real.sin (x 1) =
      Real.sin (2 * betaFn t) * (Real.sin (x 0) * Real.sin (x 1)) := by ring
  have h1 : |Real.sin (2 * alphaFn t) * Real.cos (x 0) * Real.cos (x 1)| ≤ 1 / 5 * 1 := by
    rw [hmul1, abs_mul]; exact mul_le_mul ha hc0 (abs_nonneg _) (by norm_num)
  have h2 : |Real.sin (2 * betaFn t) * Real.sin (x 0) * Real.sin (x 1)| ≤ 1 / 5 * 1 := by
    rw [hmul2, abs_mul]; exact mul_le_mul hb hs0 (abs_nonneg _) (by norm_num)
  exact (add_le_add h1 h2).trans (by norm_num : (1 / 5 : ℝ) * 1 + 1 / 5 * 1 ≤ 2 / 5)

lemma coeffC_abs_le (t : ℝ) (q : T2) : |coeffC t q| ≤ 1 / 10 := by
  obtain ⟨x, rfl⟩ := quot2_surjective q
  have ha1 : 9 / 10 < Real.cos (2 * alphaFn t) :=
    cos_small_gt (by have := alphaFn_abs_lt t; rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
  have ha2 : Real.cos (2 * alphaFn t) ≤ 1 := Real.cos_le_one _
  have hb1 : 9 / 10 < Real.cos (2 * betaFn t) :=
    cos_small_gt (by have := betaFn_abs_lt t; rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
  have hb2 : Real.cos (2 * betaFn t) ≤ 1 := Real.cos_le_one _
  have hcd : |Real.cos (x 0) ^ 2 - Real.cos (x 1) ^ 2| ≤ 1 := by
    rw [abs_le]
    have c0 : 0 ≤ Real.cos (x 0) ^ 2 ∧ Real.cos (x 0) ^ 2 ≤ 1 :=
      ⟨sq_nonneg _, Real.cos_sq_le_one _⟩
    have c1 : 0 ≤ Real.cos (x 1) ^ 2 ∧ Real.cos (x 1) ^ 2 ≤ 1 :=
      ⟨sq_nonneg _, Real.cos_sq_le_one _⟩
    constructor <;> linarith
  have hdiff : |Real.cos (2 * alphaFn t) - Real.cos (2 * betaFn t)| ≤ 1 / 10 := by
    rw [abs_le]; constructor <;> linarith
  simp only [coeffC, quot2, cosCircle_coe]
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [abs_nonneg (Real.cos (2 * alphaFn t) - Real.cos (2 * betaFn t)),
    abs_nonneg (Real.cos (x 0) ^ 2 - Real.cos (x 1) ^ 2)]

noncomputable def heightFn (tq : ℝ × T2) : ℝ :=
  let A := coeffA tq.1 tq.2
  let B := coeffB tq.1 tq.2
  let C := coeffC tq.1 tq.2
  (Real.arctan (A / B) + Real.arcsin (C / Real.sqrt (A ^ 2 + B ^ 2))) / 2

lemma sqrt_AB_gt (t : ℝ) (q : T2) : 9 / 10 < Real.sqrt (coeffA t q ^ 2 + coeffB t q ^ 2) := by
  have hB := coeffB_gt t q
  calc (9 / 10 : ℝ) < coeffB t q := hB
    _ = Real.sqrt (coeffB t q ^ 2) := (Real.sqrt_sq (by linarith)).symm
    _ ≤ Real.sqrt (coeffA t q ^ 2 + coeffB t q ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg (coeffA t q)])

lemma contMDiff_heightFn : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ heightFn := by
  refine contMDiff_prod_t2 ?_
  have hc0 : ContDiff ℝ ∞ (fun tx : ℝ × Euc 2 => Real.cos (tx.2 0)) :=
    Real.contDiff_cos.comp ((EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  have hs0 : ContDiff ℝ ∞ (fun tx : ℝ × Euc 2 => Real.sin (tx.2 0)) :=
    Real.contDiff_sin.comp ((EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  have hc1 : ContDiff ℝ ∞ (fun tx : ℝ × Euc 2 => Real.cos (tx.2 1)) :=
    Real.contDiff_cos.comp ((EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  have hs1 : ContDiff ℝ ∞ (fun tx : ℝ × Euc 2 => Real.sin (tx.2 1)) :=
    Real.contDiff_sin.comp ((EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  have h2a : ContDiff ℝ ∞ (fun tx : ℝ × Euc 2 => 2 * alphaFn tx.1) :=
    contDiff_const.mul (contDiff_alphaFn.comp contDiff_fst)
  have h2b : ContDiff ℝ ∞ (fun tx : ℝ × Euc 2 => 2 * betaFn tx.1) :=
    contDiff_const.mul (contDiff_betaFn.comp contDiff_fst)
  have hA : ContDiff ℝ ∞ (fun tx : ℝ × Euc 2 => coeffA tx.1 (quot2 tx.2)) :=
    (((Real.contDiff_sin.comp h2a).mul hc0).mul hc1).add
      (((Real.contDiff_sin.comp h2b).mul hs0).mul hs1)
  have hB : ContDiff ℝ ∞ (fun tx : ℝ × Euc 2 => coeffB tx.1 (quot2 tx.2)) :=
    (((Real.contDiff_cos.comp h2a).mul ((hc0.pow 2).add (hc1.pow 2))).div_const 2).add
      (((Real.contDiff_cos.comp h2b).mul ((hs0.pow 2).add (hs1.pow 2))).div_const 2)
  have hC : ContDiff ℝ ∞ (fun tx : ℝ × Euc 2 => coeffC tx.1 (quot2 tx.2)) :=
    (((Real.contDiff_cos.comp h2a).sub (Real.contDiff_cos.comp h2b)).mul
      ((hc0.pow 2).sub (hc1.pow 2))).div_const 2
  have hR : ContDiff ℝ ∞ (fun tx : ℝ × Euc 2 =>
      Real.sqrt (coeffA tx.1 (quot2 tx.2) ^ 2 + coeffB tx.1 (quot2 tx.2) ^ 2)) :=
    ((hA.pow 2).add (hB.pow 2)).sqrt fun tx => by
      have := coeffB_gt tx.1 (quot2 tx.2); nlinarith [sq_nonneg (coeffA tx.1 (quot2 tx.2))]
  have hrat1 : ContDiff ℝ ∞ (fun tx : ℝ × Euc 2 =>
      Real.arctan (coeffA tx.1 (quot2 tx.2) / coeffB tx.1 (quot2 tx.2))) :=
    Real.contDiff_arctan.comp (hA.div hB fun tx => by linarith [coeffB_gt tx.1 (quot2 tx.2)])
  have hrat2 : ContDiff ℝ ∞ (fun tx : ℝ × Euc 2 =>
      Real.arcsin (coeffC tx.1 (quot2 tx.2) /
        Real.sqrt (coeffA tx.1 (quot2 tx.2) ^ 2 + coeffB tx.1 (quot2 tx.2) ^ 2))) := by
    rw [contDiff_iff_contDiffAt]
    intro tx
    have harg := (hC.div hR fun z => by linarith [sqrt_AB_gt z.1 (quot2 z.2)]).contDiffAt (x := tx)
    have hlt1 : |coeffC tx.1 (quot2 tx.2) /
        Real.sqrt (coeffA tx.1 (quot2 tx.2) ^ 2 + coeffB tx.1 (quot2 tx.2) ^ 2)| < 1 := by
      have hspos : 9 / 10 < Real.sqrt (coeffA tx.1 (quot2 tx.2) ^ 2 + coeffB tx.1 (quot2 tx.2) ^ 2) :=
        sqrt_AB_gt tx.1 (quot2 tx.2)
      have hcabs : |coeffC tx.1 (quot2 tx.2)| ≤ 1 / 10 := coeffC_abs_le tx.1 (quot2 tx.2)
      have hsp : 0 < Real.sqrt (coeffA tx.1 (quot2 tx.2) ^ 2 + coeffB tx.1 (quot2 tx.2) ^ 2) :=
        by linarith
      rw [abs_div, (abs_of_pos hsp : |Real.sqrt _| = _), div_lt_one hsp]
      linarith
    have hne : coeffC tx.1 (quot2 tx.2) /
        Real.sqrt (coeffA tx.1 (quot2 tx.2) ^ 2 + coeffB tx.1 (quot2 tx.2) ^ 2) ∈
        Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hlt1
    let g : ℝ × Euc 2 → ℝ := fun z => coeffC z.1 (quot2 z.2) /
      Real.sqrt (coeffA z.1 (quot2 z.2) ^ 2 + coeffB z.1 (quot2 z.2) ^ 2)
    have hg : ContDiffAt ℝ ∞ g tx := harg
    have hasin : ContDiffAt ℝ ∞ Real.arcsin (g tx) :=
      Real.contDiffAt_arcsin_iff.mpr (Or.inr ⟨hne.1.ne', hne.2.ne⟩)
    exact hasin.comp tx hg
  exact contMDiff_prod_of_contDiff ((hrat1.add hrat2).div_const 2)

lemma abs_arctan_le (y : ℝ) : |Real.arctan y| ≤ |y| := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → Real.arctan u ≤ u := fun u hu => by
    have h := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 u)
      Real.continuous_arctan.continuousOn
      (fun x _ => (Real.hasDerivAt_arctan x).differentiableAt.differentiableWithinAt)
      (fun x _ => by
        rw [(Real.hasDerivAt_arctan x).deriv, one_div]
        exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg x)))
      0 (by simp [hu]) u (by simp [hu]) hu
    simpa using h
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonneg (Real.arctan_nonneg.mpr hy)]
    exact hnonneg y hy
  · rw [← abs_neg y, ← abs_neg (Real.arctan y), ← Real.arctan_neg,
      abs_of_nonneg (neg_nonneg.mpr hy),
      abs_of_nonneg (Real.arctan_nonneg.mpr (neg_nonneg.mpr hy))]
    exact hnonneg (-y) (neg_nonneg.mpr hy)

lemma heightFn_abs_lt (t : ℝ) (q : T2) : |heightFn (t, q)| < 1 / 2 := by
  have hA := coeffA_abs_le t q
  have hB := coeffB_gt t q
  have hC := coeffC_abs_le t q
  have hR := sqrt_AB_gt t q
  have h1 : |Real.arctan (coeffA t q / coeffB t q)| < 1 / 2 := by
    refine (abs_arctan_le _).trans_lt ?_
    have hBp : 0 < coeffB t q := by linarith
    rw [abs_div, (abs_of_pos hBp : |coeffB t q| = _), div_lt_div_iff₀ hBp (by norm_num)]
    linarith
  have h2 : |Real.arcsin (coeffC t q / Real.sqrt (coeffA t q ^ 2 + coeffB t q ^ 2))| < 1 / 2 := by
    have hsin : (1 / 5 : ℝ) < Real.sin (1 / 2) := by
      have hsc := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 2 by norm_num)
      linarith
    have hrat : |coeffC t q / Real.sqrt (coeffA t q ^ 2 + coeffB t q ^ 2)| < Real.sin (1 / 2) := by
      have : |coeffC t q / Real.sqrt (coeffA t q ^ 2 + coeffB t q ^ 2)| < 1 / 5 := by
        have hRp : 0 < Real.sqrt (coeffA t q ^ 2 + coeffB t q ^ 2) := by linarith
        rw [abs_div, (abs_of_pos hRp : |Real.sqrt _| = _), div_lt_div_iff₀ hRp (by norm_num)]
        linarith
      linarith
    rw [abs_lt] at hrat ⊢
    have hpi : (1 / 2 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have := Real.pi_gt_three; constructor <;> linarith
    have hmpi : (-1 / 2 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have := Real.pi_gt_three; constructor <;> linarith
    constructor
    · calc -(1 / 2 : ℝ) = Real.arcsin (Real.sin (-(1 / 2))) :=
            (Real.arcsin_sin (by linarith [hmpi.1]) (by linarith [hmpi.2])).symm
        _ < Real.arcsin _ := Real.arcsin_lt_arcsin (Real.neg_one_le_sin _)
            (by rw [Real.sin_neg]; exact hrat.1)
            (by linarith [hrat.2, Real.sin_le_one (1 / 2)])
    · calc Real.arcsin _ < Real.arcsin (Real.sin (1 / 2)) :=
            Real.arcsin_lt_arcsin (by linarith [hrat.1, Real.sin_le_one (1 / 2)]) hrat.2
              (Real.sin_le_one _)
        _ = 1 / 2 := Real.arcsin_sin hpi.1 hpi.2
  simp only [heightFn]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have := abs_add_le (Real.arctan (coeffA t q / coeffB t q))
    (Real.arcsin (coeffC t q / Real.sqrt (coeffA t q ^ 2 + coeffB t q ^ 2)))
  linarith

lemma sin_two_s_sub_arctan (t s : ℝ) (q : T2) :
    let A := coeffA t q
    let B := coeffB t q
    let R := Real.sqrt (A ^ 2 + B ^ 2)
    B * Real.sin (2 * s) - A * Real.cos (2 * s) = R * Real.sin (2 * s - Real.arctan (A / B)) := by
  intro A B R
  have hB : 0 < B := by linarith [coeffB_gt t q]
  have hR : 0 < R := by linarith [sqrt_AB_gt t q]
  have h1 : Real.sqrt (1 + (A / B) ^ 2) = R / B := by
    have : 1 + (A / B) ^ 2 = (A ^ 2 + B ^ 2) / B ^ 2 := by field_simp; ring
    rw [this, Real.sqrt_div (by positivity), Real.sqrt_sq hB.le]
  rw [Real.sin_sub, Real.cos_arctan, Real.sin_arctan, h1]
  field_simp

lemma quadForm_heightFn_eq_zero (t : ℝ) (q : T2) :
    quadForm ((rotAB (alphaFn t) (betaFn t)).symm (cliffExpVec (heightFn (t, q)) q)) = 0 := by
  rw [quadForm_rotAB_cliffExp]
  have hid := sin_two_s_sub_arctan t (heightFn (t, q)) q
  have hR : 0 < Real.sqrt (coeffA t q ^ 2 + coeffB t q ^ 2) := by linarith [sqrt_AB_gt t q]
  have hC := coeffC_abs_le t q
  have harg : coeffC t q / Real.sqrt (coeffA t q ^ 2 + coeffB t q ^ 2) ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hR, div_le_one hR]
    linarith [sqrt_AB_gt t q]
  have hsub : 2 * heightFn (t, q) - Real.arctan (coeffA t q / coeffB t q) =
      Real.arcsin (coeffC t q / Real.sqrt (coeffA t q ^ 2 + coeffB t q ^ 2)) := by
    simp only [heightFn]; ring
  have hsin : coeffB t q * Real.sin (2 * heightFn (t, q)) -
      coeffA t q * Real.cos (2 * heightFn (t, q)) = coeffC t q := by
    rw [hid, hsub, Real.sin_arcsin harg.1 harg.2, mul_div_cancel₀ _ hR.ne']
  linarith

noncomputable def graphMap (tq : ℝ × T2) : S3 := cliffExp (heightFn tq, tq.2)

lemma contMDiff_graphMap : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ graphMap :=
  contMDiff_cliffExp.comp (contMDiff_heightFn.prodMk contMDiff_snd)

lemma graphMap_isExp (t : ℝ) (q : T2) :
    IsExpMapTo (roundMetric.inner t) (cliffEmb q) (heightFn (t, q) • cliffNormal t q)
      (graphMap (t, q)) := by
  rw [isExpMapTo_s3_iff t (cliffEmb q) (cliffNormal t q) (norm_dInc_cliffNormal t q),
    dInc_cliffNormal]
  rfl

noncomputable def sigmaSet (t : ℝ) : Set S3 :=
  {y : S3 | ∃ q : T2,
    IsExpMapTo (roundMetric.inner t) (cliffEmb q) (heightFn (t, q) • cliffNormal t q) y}

lemma sigmaSet_eq_range (t : ℝ) : sigmaSet t = Set.range (fun q => graphMap (t, q)) := by
  ext y; constructor
  · rintro ⟨q, hq⟩
    rw [isExpMapTo_s3_iff t (cliffEmb q) (cliffNormal t q) (norm_dInc_cliffNormal t q),
      dInc_cliffNormal] at hq
    exact ⟨q, Subtype.ext hq.symm⟩
  · rintro ⟨q, rfl⟩; exact ⟨q, graphMap_isExp t q⟩

lemma range_graphMap_eq_rot (t : ℝ) :
    Set.range (fun q => graphMap (t, q)) =
      isoS3 (rotAB (alphaFn t) (betaFn t)) '' Set.range cliffEmb := by
  let R := rotAB (alphaFn t) (betaFn t)
  ext y; constructor
  · rintro ⟨q, rfl⟩
    have hq0 := quadForm_heightFn_eq_zero t q
    have hmem : isoS3 R.symm (graphMap (t, q)) ∈ Set.range cliffEmb := by
      rw [range_cliffEmb]; exact hq0
    exact ⟨isoS3 R.symm (graphMap (t, q)), hmem, Subtype.ext (R.apply_symm_apply _)⟩
  · rintro ⟨p, hp, rfl⟩
    have hp0 : quadForm p.1 = 0 := by rw [range_cliffEmb] at hp; exact hp
    have hps := s3_sum_sq p
    have hp12 : p.1 0 ^ 2 + p.1 1 ^ 2 = 1 / 2 := by simp only [quadForm] at hp0; linarith
    have hp34 : p.1 2 ^ 2 + p.1 3 ^ 2 = 1 / 2 := by simp only [quadForm] at hp0; linarith
    -- Express R p.1 in Clifford polar coordinates (cos θ cos u, cos θ sin u, sin θ cos v, sin θ sin v)
    let z : Euc 4 := R p.1
    have hzs : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 1 := s3_sum_sq (isoS3 R p)
    have hsa : |Real.sin (alphaFn t)| ≤ 1 / 10 :=
      Real.abs_sin_le_abs.trans (alphaFn_abs_lt t).le
    have hsb : |Real.sin (betaFn t)| ≤ 1 / 10 :=
      Real.abs_sin_le_abs.trans (betaFn_abs_lt t).le
    have hca : |Real.cos (alphaFn t)| ≤ 1 := Real.abs_cos_le_one _
    have hcb : |Real.cos (betaFn t)| ≤ 1 := Real.abs_cos_le_one _
    have hdiff_bound : |z 0 ^ 2 + z 1 ^ 2 - 1 / 2| ≤ 3 / 10 := by
      have hid : z 0 ^ 2 + z 1 ^ 2 - 1 / 2 =
          Real.sin (alphaFn t) ^ 2 * (p.1 2 ^ 2 - p.1 0 ^ 2) +
          Real.sin (betaFn t) ^ 2 * (p.1 3 ^ 2 - p.1 1 ^ 2) -
          2 * Real.sin (alphaFn t) * Real.cos (alphaFn t) * (p.1 0 * p.1 2) -
          2 * Real.sin (betaFn t) * Real.cos (betaFn t) * (p.1 1 * p.1 3) := by
        have ra := Real.sin_sq_add_cos_sq (alphaFn t)
        have rb := Real.sin_sq_add_cos_sq (betaFn t)
        simp only [z, R, rotAB_apply, vec4_0, vec4_1]
        have ha' : Real.cos (alphaFn t) ^ 2 = 1 - Real.sin (alphaFn t) ^ 2 := by linarith [ra]
        have hb' : Real.cos (betaFn t) ^ 2 = 1 - Real.sin (betaFn t) ^ 2 := by linarith [rb]
        rw [show (p.1 0 * Real.cos (alphaFn t) - p.1 2 * Real.sin (alphaFn t)) ^ 2 +
          (p.1 1 * Real.cos (betaFn t) - p.1 3 * Real.sin (betaFn t)) ^ 2 - 1 / 2 =
          p.1 0 ^ 2 * Real.cos (alphaFn t) ^ 2 + p.1 2 ^ 2 * Real.sin (alphaFn t) ^ 2 +
          p.1 1 ^ 2 * Real.cos (betaFn t) ^ 2 + p.1 3 ^ 2 * Real.sin (betaFn t) ^ 2 - 1 / 2 -
          2 * Real.sin (alphaFn t) * Real.cos (alphaFn t) * (p.1 0 * p.1 2) -
          2 * Real.sin (betaFn t) * Real.cos (betaFn t) * (p.1 1 * p.1 3) by ring, ha', hb']
        linear_combination hp12
      have hs0 := sq_nonneg (p.1 0); have hs1 := sq_nonneg (p.1 1)
      have hs2 := sq_nonneg (p.1 2); have hs3 := sq_nonneg (p.1 3)
      have h1 : |p.1 2 ^ 2 - p.1 0 ^ 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |p.1 3 ^ 2 - p.1 1 ^ 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h3 : |p.1 0 * p.1 2| ≤ 1 / 2 := abs_le.mpr
        ⟨by linarith [sq_nonneg (p.1 0 + p.1 2)], by linarith [sq_nonneg (p.1 0 - p.1 2)]⟩
      have h4 : |p.1 1 * p.1 3| ≤ 1 / 2 := abs_le.mpr
        ⟨by linarith [sq_nonneg (p.1 1 + p.1 3)], by linarith [sq_nonneg (p.1 1 - p.1 3)]⟩
      have t1 : |Real.sin (alphaFn t) ^ 2 * (p.1 2 ^ 2 - p.1 0 ^ 2)| ≤ 1 / 200 := by
        rw [abs_mul, abs_pow]
        have hsa2 : |Real.sin (alphaFn t)| ^ 2 ≤ 1 / 100 := by
          calc |Real.sin (alphaFn t)| ^ 2 = |Real.sin (alphaFn t)| * |Real.sin (alphaFn t)| := sq _
            _ ≤ (1 / 10) * (1 / 10) := mul_le_mul hsa hsa (abs_nonneg _) (by norm_num)
            _ = 1 / 100 := by norm_num
        have hm : |Real.sin (alphaFn t)| ^ 2 * |p.1 2 ^ 2 - p.1 0 ^ 2| ≤ (1 / 100) * (1 / 2) :=
          mul_le_mul hsa2 h1 (abs_nonneg _) (by norm_num)
        exact hm.trans (by norm_num : (1 / 100 : ℝ) * (1 / 2) ≤ 1 / 200)
      have t2 : |Real.sin (betaFn t) ^ 2 * (p.1 3 ^ 2 - p.1 1 ^ 2)| ≤ 1 / 200 := by
        rw [abs_mul, abs_pow]
        have hsb2 : |Real.sin (betaFn t)| ^ 2 ≤ 1 / 100 := by
          calc |Real.sin (betaFn t)| ^ 2 = |Real.sin (betaFn t)| * |Real.sin (betaFn t)| := sq _
            _ ≤ (1 / 10) * (1 / 10) := mul_le_mul hsb hsb (abs_nonneg _) (by norm_num)
            _ = 1 / 100 := by norm_num
        have hm : |Real.sin (betaFn t)| ^ 2 * |p.1 3 ^ 2 - p.1 1 ^ 2| ≤ (1 / 100) * (1 / 2) :=
          mul_le_mul hsb2 h2 (abs_nonneg _) (by norm_num)
        exact hm.trans (by norm_num : (1 / 100 : ℝ) * (1 / 2) ≤ 1 / 200)
      have t3 : |2 * Real.sin (alphaFn t) * Real.cos (alphaFn t) * (p.1 0 * p.1 2)| ≤ 1 / 10 := by
        rw [show 2 * Real.sin (alphaFn t) * Real.cos (alphaFn t) * (p.1 0 * p.1 2) =
          2 * ((Real.sin (alphaFn t) * Real.cos (alphaFn t)) * (p.1 0 * p.1 2)) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul]
        have hac : |Real.sin (alphaFn t)| * |Real.cos (alphaFn t)| ≤ 1 / 10 :=
          (mul_le_of_le_one_right (abs_nonneg _) hca).trans hsa
        have := mul_le_mul hac h3 (abs_nonneg _) (by norm_num)
        linarith
      have t4 : |2 * Real.sin (betaFn t) * Real.cos (betaFn t) * (p.1 1 * p.1 3)| ≤ 1 / 10 := by
        rw [show 2 * Real.sin (betaFn t) * Real.cos (betaFn t) * (p.1 1 * p.1 3) =
          2 * ((Real.sin (betaFn t) * Real.cos (betaFn t)) * (p.1 1 * p.1 3)) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul]
        have hbc : |Real.sin (betaFn t)| * |Real.cos (betaFn t)| ≤ 1 / 10 :=
          (mul_le_of_le_one_right (abs_nonneg _) hcb).trans hsb
        have := mul_le_mul hbc h4 (abs_nonneg _) (by norm_num)
        linarith
      rw [hid]
      have a1 := abs_sub (Real.sin (alphaFn t) ^ 2 * (p.1 2 ^ 2 - p.1 0 ^ 2) +
        Real.sin (betaFn t) ^ 2 * (p.1 3 ^ 2 - p.1 1 ^ 2) -
        2 * Real.sin (alphaFn t) * Real.cos (alphaFn t) * (p.1 0 * p.1 2))
        (2 * Real.sin (betaFn t) * Real.cos (betaFn t) * (p.1 1 * p.1 3))
      have a2 := abs_sub (Real.sin (alphaFn t) ^ 2 * (p.1 2 ^ 2 - p.1 0 ^ 2) +
        Real.sin (betaFn t) ^ 2 * (p.1 3 ^ 2 - p.1 1 ^ 2))
        (2 * Real.sin (alphaFn t) * Real.cos (alphaFn t) * (p.1 0 * p.1 2))
      have a3 := abs_add_le (Real.sin (alphaFn t) ^ 2 * (p.1 2 ^ 2 - p.1 0 ^ 2))
        (Real.sin (betaFn t) ^ 2 * (p.1 3 ^ 2 - p.1 1 ^ 2))
      linarith
    have hr1_pos : 0 < Real.sqrt (z 0 ^ 2 + z 1 ^ 2) :=
      Real.sqrt_pos.mpr (by have := abs_le.mp hdiff_bound; linarith)
    have hr2_pos : 0 < Real.sqrt (z 2 ^ 2 + z 3 ^ 2) :=
      Real.sqrt_pos.mpr (by have := abs_le.mp hdiff_bound; linarith)
    let r₁ := Real.sqrt (z 0 ^ 2 + z 1 ^ 2)
    let r₂ := Real.sqrt (z 2 ^ 2 + z 3 ^ 2)
    have hr1_sq : r₁ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := Real.sq_sqrt (by positivity)
    have hr2_sq : r₂ ^ 2 = z 2 ^ 2 + z 3 ^ 2 := Real.sq_sqrt (by positivity)
    have hr12 : r₁ ^ 2 + r₂ ^ 2 = 1 := by linarith
    obtain ⟨θ₁, hc₁, hs₁⟩ := exists_circle_of_sq_add_sq (a := z 0 / r₁) (b := z 1 / r₁)
      (by have hne : r₁ ^ 2 ≠ 0 := (sq_pos_of_pos hr1_pos).ne'; rw [div_pow, div_pow, ← add_div, ← hr1_sq, div_self hne])
    obtain ⟨θ₂, hc₂, hs₂⟩ := exists_circle_of_sq_add_sq (a := z 2 / r₂) (b := z 3 / r₂)
      (by have hne : r₂ ^ 2 ≠ 0 := (sq_pos_of_pos hr2_pos).ne'; rw [div_pow, div_pow, ← add_div, ← hr2_sq, div_self hne])
    let q : T2 := (θ₁, θ₂)
    -- Let s = arcsin ((r₂ - r₁) / √2)
    let s : ℝ := Real.arcsin ((r₂ - r₁) / Real.sqrt 2)
    have hsq_arg : ((r₂ - r₁) / Real.sqrt 2) ^ 2 ≤ 1 / 10 := by
      have ha := abs_le.mp hdiff_bound
      have h1s : r₁ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := Real.sq_sqrt (by positivity)
      have h2s : r₂ ^ 2 = 1 - r₁ ^ 2 := by linarith
      have hdiff_abs : |r₁ ^ 2 - r₂ ^ 2| ≤ 3 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hrr : (r₁ ^ 2 - r₂ ^ 2) ^ 2 ≤ 9 / 25 := by
        rw [← sq_abs, sq]
        exact (mul_le_mul hdiff_abs hdiff_abs (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have hprod2 : (2 / 5 : ℝ) ^ 2 ≤ (r₁ * r₂) ^ 2 := by
        have hpos1 : 0 ≤ r₁ ^ 2 - 1 / 5 := by linarith
        have hpos2 : 0 ≤ 4 / 5 - r₁ ^ 2 := by linarith
        have := mul_nonneg hpos1 hpos2
        rw [mul_pow, h2s]; linarith
      have hr1r2 : 2 / 5 ≤ r₁ * r₂ :=
        (abs_le_of_sq_le_sq' hprod2 (mul_pos hr1_pos hr2_pos).le).2
      have hsum2 : 9 / 5 ≤ (r₁ + r₂) ^ 2 := by
        have : (r₁ + r₂) ^ 2 = r₁ ^ 2 + r₂ ^ 2 + 2 * (r₁ * r₂) := by ring
        linarith
      have hsub2 : (r₂ - r₁) ^ 2 ≤ 1 / 5 := by
        have : (r₂ - r₁) ^ 2 * (9 / 5) ≤ (r₂ - r₁) ^ 2 * (r₁ + r₂) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum2 (sq_nonneg _)
        have hfac : (r₂ - r₁) ^ 2 * (r₁ + r₂) ^ 2 = (r₁ ^ 2 - r₂ ^ 2) ^ 2 := by ring
        linarith
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have harg_le : |(r₂ - r₁) / Real.sqrt 2| ≤ 2 / 5 := by
      have : ((r₂ - r₁) / Real.sqrt 2) ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := by linarith
      exact abs_le_of_sq_le_sq this (by norm_num)
    have hs_abs : |s| < 1 / 2 := by
      have hsin : (2 / 5 : ℝ) < Real.sin (1 / 2) := by
        have : 1 / 2 - (1 / 2 : ℝ) ^ 3 / 6 < Real.sin (1 / 2) :=
          Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 2 by norm_num)
        linarith
      have hlt : |(r₂ - r₁) / Real.sqrt 2| < Real.sin (1 / 2) := harg_le.trans_lt hsin
      rw [abs_lt] at hlt ⊢
      have hpi := Real.pi_gt_three
      constructor
      · calc -(1 / 2 : ℝ) = Real.arcsin (Real.sin (-(1 / 2))) :=
              (Real.arcsin_sin (by linarith) (by linarith)).symm
          _ < s := Real.arcsin_lt_arcsin (Real.neg_one_le_sin _)
              (by rw [Real.sin_neg]; exact hlt.1)
              (by linarith [hlt.2, Real.sin_le_one (1 / 2)])
      · calc s < Real.arcsin (Real.sin (1 / 2)) :=
              Real.arcsin_lt_arcsin (by linarith [hlt.1, Real.sin_le_one (1 / 2)]) hlt.2
                (Real.sin_le_one _)
          _ = 1 / 2 := Real.arcsin_sin (by linarith) (by linarith)
    have hsin_s : Real.sin s = (r₂ - r₁) / Real.sqrt 2 := by
      have := abs_le.mp harg_le
      exact Real.sin_arcsin (by linarith) (by linarith)
    have hcos_s : Real.cos s = (r₁ + r₂) / Real.sqrt 2 := by
      have hcpos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo (by
        have := abs_lt.mp hs_abs; have := Real.pi_gt_three; constructor <;> linarith)
      have hcsq : Real.cos s ^ 2 = ((r₁ + r₂) / Real.sqrt 2) ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq s
        rw [hsin_s, div_pow, Real.sq_sqrt (by norm_num)] at hsc
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        linarith
      have hpos2 : 0 < (r₁ + r₂) / Real.sqrt 2 := by positivity
      have hfac' : (Real.cos s - (r₁ + r₂) / Real.sqrt 2) *
          (Real.cos s + (r₁ + r₂) / Real.sqrt 2) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac').resolve_right (by linarith))
    have hexp_eq : cliffExpVec s q = z := by
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have h2p : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hc_sub : (Real.cos s - Real.sin s) * (Real.sqrt 2)⁻¹ = r₁ := by
        rw [hcos_s, hsin_s]; field_simp [hs2]; linear_combination -r₁ * h2p
      have hc_add : (Real.cos s + Real.sin s) * (Real.sqrt 2)⁻¹ = r₂ := by
        rw [hcos_s, hsin_s]; field_simp [hs2]; linear_combination -r₂ * h2p
      ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cliffExpVec, cliffFlip_apply,
          cliffVec, q, hc₁, hs₁, hc₂, hs₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          vec4_0, vec4_1, vec4_2, vec4_3]
      · calc Real.cos s * ((Real.sqrt 2)⁻¹ * (z 0 / r₁)) +
              Real.sin s * -((Real.sqrt 2)⁻¹ * (z 0 / r₁))
            = (Real.cos s - Real.sin s) * (Real.sqrt 2)⁻¹ * (z 0 / r₁) := by ring
          _ = r₁ * (z 0 / r₁) := by rw [hc_sub]
          _ = z 0 := mul_div_cancel₀ _ hr1_pos.ne'
      · calc Real.cos s * ((Real.sqrt 2)⁻¹ * (z 1 / r₁)) +
              Real.sin s * -((Real.sqrt 2)⁻¹ * (z 1 / r₁))
            = (Real.cos s - Real.sin s) * (Real.sqrt 2)⁻¹ * (z 1 / r₁) := by ring
          _ = r₁ * (z 1 / r₁) := by rw [hc_sub]
          _ = z 1 := mul_div_cancel₀ _ hr1_pos.ne'
      · calc Real.cos s * ((Real.sqrt 2)⁻¹ * (z 2 / r₂)) +
              Real.sin s * ((Real.sqrt 2)⁻¹ * (z 2 / r₂))
            = (Real.cos s + Real.sin s) * (Real.sqrt 2)⁻¹ * (z 2 / r₂) := by ring
          _ = r₂ * (z 2 / r₂) := by rw [hc_add]
          _ = z 2 := mul_div_cancel₀ _ hr2_pos.ne'
      · calc Real.cos s * ((Real.sqrt 2)⁻¹ * (z 3 / r₂)) +
              Real.sin s * ((Real.sqrt 2)⁻¹ * (z 3 / r₂))
            = (Real.cos s + Real.sin s) * (Real.sqrt 2)⁻¹ * (z 3 / r₂) := by ring
          _ = r₂ * (z 3 / r₂) := by rw [hc_add]
          _ = z 3 := mul_div_cancel₀ _ hr2_pos.ne'
    -- Uniqueness of s = heightFn (t, q) on (-1/2, 1/2)
    have hs_eq : s = heightFn (t, q) := by
      have hq1 : quadForm (R.symm (cliffExpVec s q)) = 0 := by
        rw [hexp_eq]; simp [z, hp0]
      have hq2 : quadForm (R.symm (cliffExpVec (heightFn (t, q)) q)) = 0 :=
        quadForm_heightFn_eq_zero t q
      rw [quadForm_rotAB_cliffExp] at hq1 hq2
      have hid1 := sin_two_s_sub_arctan t s q
      have hid2 := sin_two_s_sub_arctan t (heightFn (t, q)) q
      have hRpos : 0 < Real.sqrt (coeffA t q ^ 2 + coeffB t q ^ 2) := by
        linarith [sqrt_AB_gt t q]
      have hsin_eq : Real.sin (2 * s - Real.arctan (coeffA t q / coeffB t q)) =
          Real.sin (2 * heightFn (t, q) - Real.arctan (coeffA t q / coeffB t q)) :=
        mul_left_cancel₀ hRpos.ne' (by linarith)
      have hatan : |Real.arctan (coeffA t q / coeffB t q)| < 1 / 2 := by
        refine (abs_arctan_le _).trans_lt ?_
        have hB9 := coeffB_gt t q
        have hA2 := coeffA_abs_le t q
        have hBp : 0 < coeffB t q := by linarith
        rw [abs_div, (abs_of_pos hBp : |coeffB t q| = _), div_lt_div_iff₀ hBp (by norm_num)]
        linarith
      have hpi := Real.pi_gt_three
      have hmem1 : 2 * s - Real.arctan (coeffA t q / coeffB t q) ∈
          Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        have := abs_lt.mp hs_abs; have := abs_lt.mp hatan; constructor <;> linarith
      have hmem2 : 2 * heightFn (t, q) - Real.arctan (coeffA t q / coeffB t q) ∈
          Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        have := abs_lt.mp (heightFn_abs_lt t q); have := abs_lt.mp hatan; constructor <;> linarith
      have := Real.injOn_sin hmem1 hmem2 hsin_eq
      linarith
    exact ⟨q, Subtype.ext (by change cliffExpVec (heightFn (t, q)) q = z; rw [← hs_eq, hexp_eq])⟩

lemma graphMap_isSmoothSurfaceEmbedding (t : ℝ) :
    IsSmoothSurfaceEmbedding T2 S3 (fun q => graphMap (t, q)) := by
  have hsm : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun q => graphMap (t, q)) :=
    contMDiff_graphMap.comp (contMDiff_const.prodMk contMDiff_id)
  have hpos_cs : ∀ s : ℝ, |s| < 1 / 2 →
      0 < Real.cos s - Real.sin s ∧ 0 < Real.cos s + Real.sin s := fun s hs => by
    have hc : 1 - s ^ 2 / 2 ≤ Real.cos s := Real.one_sub_sq_div_two_le_cos
    have hs1 := abs_le.mp (Real.abs_sin_le_abs (x := s))
    have hs2 := abs_lt.mp hs
    constructor <;> nlinarith
  have hinj : Function.Injective (fun q => graphMap (t, q)) := by
    intro q₁ q₂ h
    have hv := congrArg Subtype.val h
    let s₁ := heightFn (t, q₁); let s₂ := heightFn (t, q₂)
    obtain ⟨hm₁, hp₁⟩ := hpos_cs s₁ (heightFn_abs_lt t q₁)
    obtain ⟨hm₂, hp₂⟩ := hpos_cs s₂ (heightFn_abs_lt t q₂)
    have hr : 0 < (Real.sqrt 2)⁻¹ := by positivity
    let a₁ := (Real.cos s₁ - Real.sin s₁) * (Real.sqrt 2)⁻¹
    let a₂ := (Real.cos s₂ - Real.sin s₂) * (Real.sqrt 2)⁻¹
    let b₁ := (Real.cos s₁ + Real.sin s₁) * (Real.sqrt 2)⁻¹
    let b₂ := (Real.cos s₂ + Real.sin s₂) * (Real.sqrt 2)⁻¹
    have h0 : a₁ * cosCircle q₁.1 = a₂ * cosCircle q₂.1 := by
      have := congrArg (fun z : Euc 4 => z 0) hv
      simp only [graphMap, cliffExp, cliffExpVec, cliffFlip_apply, cliffVec, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul,
        vec4_0] at this
      change Real.cos s₁ * _ + Real.sin s₁ * _ = Real.cos s₂ * _ + Real.sin s₂ * _ at this
      simp only [a₁, a₂]; linear_combination this
    have h1 : a₁ * sinCircle q₁.1 = a₂ * sinCircle q₂.1 := by
      have := congrArg (fun z : Euc 4 => z 1) hv
      simp only [graphMap, cliffExp, cliffExpVec, cliffFlip_apply, cliffVec, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul,
        vec4_1] at this
      change Real.cos s₁ * _ + Real.sin s₁ * _ = Real.cos s₂ * _ + Real.sin s₂ * _ at this
      simp only [a₁, a₂]; linear_combination this
    have h2 : b₁ * cosCircle q₁.2 = b₂ * cosCircle q₂.2 := by
      have := congrArg (fun z : Euc 4 => z 2) hv
      simp only [graphMap, cliffExp, cliffExpVec, cliffFlip_apply, cliffVec, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul,
        vec4_2] at this
      change Real.cos s₁ * _ + Real.sin s₁ * _ = Real.cos s₂ * _ + Real.sin s₂ * _ at this
      simp only [b₁, b₂]; linear_combination this
    have h3 : b₁ * sinCircle q₁.2 = b₂ * sinCircle q₂.2 := by
      have := congrArg (fun z : Euc 4 => z 3) hv
      simp only [graphMap, cliffExp, cliffExpVec, cliffFlip_apply, cliffVec, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul,
        vec4_3] at this
      change Real.cos s₁ * _ + Real.sin s₁ * _ = Real.cos s₂ * _ + Real.sin s₂ * _ at this
      simp only [b₁, b₂]; linear_combination this
    have hsc_circle : ∀ θ : AddCircle twoPi, cosCircle θ ^ 2 + sinCircle θ ^ 2 = 1 := fun θ => by
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective θ
      rw [cosCircle_coe, sinCircle_coe]; linarith [Real.sin_sq_add_cos_sq u]
    have ha_eq : a₁ = a₂ := by
      have hsq : a₁ ^ 2 = a₂ ^ 2 := by
        calc a₁ ^ 2 = a₁ ^ 2 * (cosCircle q₁.1 ^ 2 + sinCircle q₁.1 ^ 2) := by
              rw [hsc_circle, mul_one]
          _ = (a₁ * cosCircle q₁.1) ^ 2 + (a₁ * sinCircle q₁.1) ^ 2 := by ring
          _ = (a₂ * cosCircle q₂.1) ^ 2 + (a₂ * sinCircle q₂.1) ^ 2 := by rw [h0, h1]
          _ = a₂ ^ 2 * (cosCircle q₂.1 ^ 2 + sinCircle q₂.1 ^ 2) := by ring
          _ = a₂ ^ 2 := by rw [hsc_circle, mul_one]
      have ha1 : 0 < a₁ := mul_pos hm₁ hr
      have ha2 : 0 < a₂ := mul_pos hm₂ hr
      nlinarith
    have hb_eq : b₁ = b₂ := by
      have hsq : b₁ ^ 2 = b₂ ^ 2 := by
        calc b₁ ^ 2 = b₁ ^ 2 * (cosCircle q₁.2 ^ 2 + sinCircle q₁.2 ^ 2) := by
              rw [hsc_circle, mul_one]
          _ = (b₁ * cosCircle q₁.2) ^ 2 + (b₁ * sinCircle q₁.2) ^ 2 := by ring
          _ = (b₂ * cosCircle q₂.2) ^ 2 + (b₂ * sinCircle q₂.2) ^ 2 := by rw [h2, h3]
          _ = b₂ ^ 2 * (cosCircle q₂.2 ^ 2 + sinCircle q₂.2 ^ 2) := by ring
          _ = b₂ ^ 2 := by rw [hsc_circle, mul_one]
      have hb1 : 0 < b₁ := mul_pos hp₁ hr
      have hb2 : 0 < b₂ := mul_pos hp₂ hr
      nlinarith
    have ha1 : a₁ ≠ 0 := (mul_pos hm₁ hr).ne'
    have hb1 : b₁ ≠ 0 := (mul_pos hp₁ hr).ne'
    rw [← ha_eq] at h0 h1; rw [← hb_eq] at h2 h3
    exact Prod.ext
      (cosCircle_eq_sinCircle_inj (mul_left_cancel₀ ha1 h0) (mul_left_cancel₀ ha1 h1))
      (cosCircle_eq_sinCircle_inj (mul_left_cancel₀ hb1 h2) (mul_left_cancel₀ hb1 h3))
  refine ⟨hsm, (hsm.continuous.isClosedEmbedding hinj).isEmbedding, ?_⟩
  -- Immersion: differentiate G(x) = cliffExpVec (h x) (quot2 x) in ℝ⁴
  intro q
  obtain ⟨x, rfl⟩ := quot2_surjective q
  intro v₁ v₂ hv
  let w : Euc 2 := v₁ - v₂
  let h : Euc 2 → ℝ := fun y => heightFn (t, quot2 y)
  let G : Euc 2 → Euc 4 := fun y => cliffExpVec (h y) (quot2 y)
  have hh_sm : ContDiff ℝ ∞ h :=
    (contMDiff_heightFn.comp (contMDiff_const.prodMk contMDiff_quot2)).contDiff
  have hfd0 : fderiv ℝ G x w = 0 := by
    have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) quot2 x :=
      contMDiff_quot2.mdifferentiableAt infty_ne_zero
    have h2 : MDifferentiableAt (𝓡 2) (𝓡 3) (fun z => graphMap (t, z)) (quot2 x) :=
      hsm.mdifferentiableAt infty_ne_zero
    have h3 : MDifferentiableAt (𝓡 3) (𝓡 4) incS3 (graphMap (t, quot2 x)) :=
      contMDiff_incS3.mdifferentiableAt infty_ne_zero
    have hq1 : ∀ u : Euc 2, mfderiv (𝓡 2) (𝓡 2) quot2 x u = u := fun u => by
      rw [mfderiv_quot2]; rfl
    have hc : ∀ u : Euc 2, fderiv ℝ G x u =
        dInc (graphMap (t, quot2 x))
          (mfderiv (𝓡 2) (𝓡 3) (fun z => graphMap (t, z)) (quot2 x) u) := fun u => by
      have c1 := congrArg (fun L => L u) (mfderiv_comp x (h3.comp (quot2 x) h2) h1)
      have c2 := congrArg (fun L => L u) (mfderiv_comp (quot2 x) h3 h2)
      rw [mfderiv_eq_fderiv] at c1
      change fderiv ℝ G x u =
        mfderiv (𝓡 2) (𝓡 4) (incS3 ∘ fun z => graphMap (t, z)) (quot2 x)
          (mfderiv (𝓡 2) (𝓡 2) quot2 x u) at c1
      rw [hq1 u] at c1
      exact c1.trans c2
    rw [show fderiv ℝ G x w = fderiv ℝ G x v₁ - fderiv ℝ G x v₂ from
      (fderiv ℝ G x).map_sub v₁ v₂, hc v₁, hc v₂, hv, sub_self]
  -- Project fderiv G x w onto the orthogonal tangent directions (-sin x₀, cos x₀, 0, 0) and (0, 0, -sin x₁, cos x₁)
  let s := h x
  let ds := fderiv ℝ h x w
  let r := (Real.sqrt 2)⁻¹
  have hr : 0 < r := by positivity
  obtain ⟨hms, hps⟩ := hpos_cs s (heightFn_abs_lt t (quot2 x))
  have hd_h := (hh_sm.differentiable infty_ne_zero x).hasFDerivAt
  have hd_pi : ∀ i : Fin 4, fderiv ℝ (fun y => G y i) x w = 0 := fun i => by
    have hGsm : ContDiff ℝ ∞ G :=
      (contMDiff_incS3.comp (hsm.comp contMDiff_quot2)).contDiff
    have := ((EuclideanSpace.proj i).hasFDerivAt.comp x
      (hGsm.differentiable infty_ne_zero x).hasFDerivAt).fderiv
    change fderiv ℝ ((EuclideanSpace.proj i) ∘ G) x w = 0
    rw [this]; simp [hfd0]
  have hd0 : (-(Real.sin s + Real.cos s) * ds * Real.cos (x 0) -
      (Real.cos s - Real.sin s) * Real.sin (x 0) * w 0) * r = 0 := by
    have hfun : (fun y => G y 0) = fun y =>
        (Real.cos (h y) - Real.sin (h y)) * Real.cos (y 0) * r := by
      ext y; simp [G, cliffExpVec, cliffFlip_apply, cliffVec_quot2, r]; ring
    have hda : HasFDerivAt (fun y => Real.cos (h y) - Real.sin (h y))
        ((-Real.sin s) • fderiv ℝ h x - (Real.cos s) • fderiv ℝ h x) x :=
      (hd_h.cos).sub (hd_h.sin)
    have hdb : HasFDerivAt (fun y : Euc 2 => Real.cos (y 0))
        ((-Real.sin (x 0)) • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)) x :=
      (hasFDerivAt_proj2 0 x).cos
    have htot : HasFDerivAt (fun y => (Real.cos (h y) - Real.sin (h y)) * Real.cos (y 0) * r) _ x :=
      (hda.mul hdb).mul_const r
    have hk0 := hd_pi 0; rw [hfun] at hk0
    have hval := (congrArg (fun L => L w) htot.fderiv).symm.trans hk0
    simp only [FunLike.coe_smul, Pi.smul_apply, add_apply, sub_apply, smul_eq_mul] at hval
    have hv' : r * ((Real.cos s - Real.sin s) * (-Real.sin (x 0) * w 0) +
        Real.cos (x 0) * (-Real.sin s * ds - Real.cos s * ds)) = 0 := hval
    linarith
  have hd1 : (-(Real.sin s + Real.cos s) * ds * Real.sin (x 0) +
      (Real.cos s - Real.sin s) * Real.cos (x 0) * w 0) * r = 0 := by
    have hfun : (fun y => G y 1) = fun y =>
        (Real.cos (h y) - Real.sin (h y)) * Real.sin (y 0) * r := by
      ext y; simp [G, cliffExpVec, cliffFlip_apply, cliffVec_quot2, r]; ring
    have hda : HasFDerivAt (fun y => Real.cos (h y) - Real.sin (h y))
        ((-Real.sin s) • fderiv ℝ h x - (Real.cos s) • fderiv ℝ h x) x :=
      (hd_h.cos).sub (hd_h.sin)
    have hdb : HasFDerivAt (fun y : Euc 2 => Real.sin (y 0))
        ((Real.cos (x 0)) • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)) x :=
      (hasFDerivAt_proj2 0 x).sin
    have htot : HasFDerivAt (fun y => (Real.cos (h y) - Real.sin (h y)) * Real.sin (y 0) * r) _ x :=
      (hda.mul hdb).mul_const r
    have hk0 := hd_pi 1; rw [hfun] at hk0
    have hval := (congrArg (fun L => L w) htot.fderiv).symm.trans hk0
    simp only [FunLike.coe_smul, Pi.smul_apply, add_apply, sub_apply, smul_eq_mul] at hval
    have hv' : r * ((Real.cos s - Real.sin s) * (Real.cos (x 0) * w 0) +
        Real.sin (x 0) * (-Real.sin s * ds - Real.cos s * ds)) = 0 := hval
    linarith
  have hd2 : ((Real.cos s - Real.sin s) * ds * Real.cos (x 1) -
      (Real.cos s + Real.sin s) * Real.sin (x 1) * w 1) * r = 0 := by
    have hfun : (fun y => G y 2) = fun y =>
        (Real.cos (h y) + Real.sin (h y)) * Real.cos (y 1) * r := by
      ext y; simp [G, cliffExpVec, cliffFlip_apply, cliffVec_quot2, r]; ring
    have hda : HasFDerivAt (fun y => Real.cos (h y) + Real.sin (h y))
        ((-Real.sin s) • fderiv ℝ h x + (Real.cos s) • fderiv ℝ h x) x :=
      (hd_h.cos).add (hd_h.sin)
    have hdb : HasFDerivAt (fun y : Euc 2 => Real.cos (y 1))
        ((-Real.sin (x 1)) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ)) x :=
      (hasFDerivAt_proj2 1 x).cos
    have htot : HasFDerivAt (fun y => (Real.cos (h y) + Real.sin (h y)) * Real.cos (y 1) * r) _ x :=
      (hda.mul hdb).mul_const r
    have hk0 := hd_pi 2; rw [hfun] at hk0
    have hval := (congrArg (fun L => L w) htot.fderiv).symm.trans hk0
    simp only [FunLike.coe_smul, Pi.smul_apply, add_apply, smul_eq_mul] at hval
    have hv' : r * ((Real.cos s + Real.sin s) * (-Real.sin (x 1) * w 1) +
        Real.cos (x 1) * (-Real.sin s * ds + Real.cos s * ds)) = 0 := hval
    linarith
  have hd3 : ((Real.cos s - Real.sin s) * ds * Real.sin (x 1) +
      (Real.cos s + Real.sin s) * Real.cos (x 1) * w 1) * r = 0 := by
    have hfun : (fun y => G y 3) = fun y =>
        (Real.cos (h y) + Real.sin (h y)) * Real.sin (y 1) * r := by
      ext y; simp [G, cliffExpVec, cliffFlip_apply, cliffVec_quot2, r]; ring
    have hda : HasFDerivAt (fun y => Real.cos (h y) + Real.sin (h y))
        ((-Real.sin s) • fderiv ℝ h x + (Real.cos s) • fderiv ℝ h x) x :=
      (hd_h.cos).add (hd_h.sin)
    have hdb : HasFDerivAt (fun y : Euc 2 => Real.sin (y 1))
        ((Real.cos (x 1)) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ)) x :=
      (hasFDerivAt_proj2 1 x).sin
    have htot : HasFDerivAt (fun y => (Real.cos (h y) + Real.sin (h y)) * Real.sin (y 1) * r) _ x :=
      (hda.mul hdb).mul_const r
    have hk0 := hd_pi 3; rw [hfun] at hk0
    have hval := (congrArg (fun L => L w) htot.fderiv).symm.trans hk0
    simp only [FunLike.coe_smul, Pi.smul_apply, add_apply, smul_eq_mul] at hval
    have hv' : r * ((Real.cos s + Real.sin s) * (Real.cos (x 1) * w 1) +
        Real.sin (x 1) * (-Real.sin s * ds + Real.cos s * ds)) = 0 := hval
    linarith
  have hw0 : w 0 = 0 := by
    have hcomb : (Real.cos s - Real.sin s) * (Real.sin (x 0) ^ 2 + Real.cos (x 0) ^ 2) * w 0 * r =
        0 := by linear_combination -Real.sin (x 0) * hd0 + Real.cos (x 0) * hd1
    rw [Real.sin_sq_add_cos_sq, mul_one] at hcomb
    have hcoef : (Real.cos s - Real.sin s) * r ≠ 0 := (mul_pos hms hr).ne'
    exact mul_left_cancel₀ hcoef (by linarith)
  have hw1 : w 1 = 0 := by
    have hcomb : (Real.cos s + Real.sin s) * (Real.sin (x 1) ^ 2 + Real.cos (x 1) ^ 2) * w 1 * r =
        0 := by linear_combination -Real.sin (x 1) * hd2 + Real.cos (x 1) * hd3
    rw [Real.sin_sq_add_cos_sq, mul_one] at hcomb
    have hcoef : (Real.cos s + Real.sin s) * r ≠ 0 := (mul_pos hps hr).ne'
    exact mul_left_cancel₀ hcoef (by linarith)
  exact sub_eq_zero.mp (PiLp.ext fun i => by fin_cases i; exact hw0; exact hw1)

lemma sigmaSet_isNormalGraphFamily :
    IsMinimalNormalGraphFamily roundMetric cliffEmb sigmaSet := by
  refine ⟨cliffNormal, heightFn, graphMap, cliffNormal_isSmoothUnitNormal, contMDiff_heightFn,
    contMDiff_graphMap, graphMap_isExp, graphMap_isSmoothSurfaceEmbedding, fun _ => rfl, ?_⟩
  intro t
  refine ⟨?_, ?_⟩
  · exact ⟨T2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      t2_chartedSpace, t2_isManifold, fun q => graphMap (t, q), t2_orientable,
      graphMap_isSmoothSurfaceEmbedding t, (sigmaSet_eq_range t).symm⟩
  · rw [sigmaSet_eq_range, range_graphMap_eq_rot]
    exact isMinimalSurface_isoS3 t (rotAB (alphaFn t) (betaFn t)) (clifford_isMinimal t)

lemma sigmaSet_zero : sigmaSet 0 = Set.range cliffEmb := by
  rw [sigmaSet_eq_range, range_graphMap_eq_rot, alphaFn_zero, betaFn_zero]
  have hid : isoS3 (rotAB 0 0) = id := by
    ext p i; fin_cases i <;> simp [isoS3, rotAB]
  simp [hid]

lemma cliffEmb_mem_sigmaSet_iff (t : ℝ) (q : T2) :
    cliffEmb q ∈ sigmaSet t ↔ coeffC t q + coeffA t q = 0 := by
  rw [sigmaSet_eq_range, range_graphMap_eq_rot]
  let R := rotAB (alphaFn t) (betaFn t)
  constructor
  · rintro ⟨p, hp, hpeq⟩
    have hsymm : R.symm (cliffVec q) = p.1 := by
      have := congrArg (fun z : S3 => R.symm z.1) hpeq
      simp only [isoS3, cliffEmb] at this
      rw [R.symm_apply_apply] at this; exact this.symm
    have h0 := quadForm_rotAB_cliffExp t 0 q
    have hp0 : quadForm p.1 = 0 := by rw [range_cliffEmb] at hp; exact hp
    simp only [cliffExpVec, Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero,
      mul_zero, mul_one, sub_zero] at h0
    rw [← h0, hsymm, hp0]
  · intro h0
    have hq := quadForm_rotAB_cliffExp t 0 q
    simp only [cliffExpVec, Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero,
      mul_zero, mul_one, sub_zero] at hq
    have hmem : isoS3 R.symm (cliffEmb q) ∈ Set.range cliffEmb := by
      rw [range_cliffEmb]; change quadForm (R.symm (cliffVec q)) = 0; rw [hq, h0]
    exact ⟨isoS3 R.symm (cliffEmb q), hmem, Subtype.ext (R.apply_symm_apply _)⟩

lemma sigmaSet_ne_of_ne_zero {t : ℝ} (ht : t ≠ 0) : sigmaSet t ≠ Set.range cliffEmb := by
  intro heq
  have hmem : cliffEmb (quot2 0) ∈ sigmaSet t := by rw [heq]; exact ⟨quot2 0, rfl⟩
  rw [cliffEmb_mem_sigmaSet_iff] at hmem
  simp only [coeffC, coeffA, quot2, PiLp.zero_apply, cosCircle_coe, sinCircle_coe, Real.cos_zero,
    Real.sin_zero, one_pow, sub_self, mul_zero, zero_div, mul_one, add_zero, zero_add] at hmem
  have hne : 2 * alphaFn t ≠ 0 := mul_ne_zero (by norm_num) (alphaFn_ne_zero ht)
  have habs : |2 * alphaFn t| < Real.pi := by
    have := alphaFn_abs_lt t; have := Real.pi_gt_three
    rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [(abs_lt.mp habs).1])
    linarith
  · have := Real.sin_pos_of_pos_of_lt_pi hgt (abs_lt.mp habs).2
    linarith

/-! ## Section 7: Jump in number of connected components between `t₁ = 1` and `t₂ = 2` -/

lemma continuous_cosCircle : Continuous cosCircle := by
  rw [continuous_coinduced_dom]; exact Real.continuous_cos

lemma continuous_sinCircle : Continuous sinCircle := by
  rw [continuous_coinduced_dom]; exact Real.continuous_sin

noncomputable def complementHomeo (t : ℝ) :
    ↥(Set.range cliffEmb \ sigmaSet t) ≃ₜ ↥{q : T2 | coeffC t q + coeffA t q ≠ 0} := by
  let S_sub : Set T2 := {q : T2 | coeffC t q + coeffA t q ≠ 0}
  have hemb : Topology.IsEmbedding cliffEmb := cliffEmb_isSmoothSurfaceEmbedding.2.1
  have hmem : ∀ q : T2, q ∈ S_sub → cliffEmb q ∈ Set.range cliffEmb \ sigmaSet t := fun q hq =>
    ⟨⟨q, rfl⟩, fun hm => hq ((cliffEmb_mem_sigmaSet_iff t q).mp hm)⟩
  let f : ↥S_sub → ↥(Set.range cliffEmb \ sigmaSet t) := fun q => ⟨cliffEmb q.1, hmem q.1 q.2⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (cliffEmb_injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, ⟨q, rfl⟩, hnot⟩
    exact ⟨⟨q, fun h0 => hnot ((cliffEmb_mem_sigmaSet_iff t q).mpr h0)⟩, rfl⟩
  let e : ↥S_sub ≃ ↥(Set.range cliffEmb \ sigmaSet t) := Equiv.ofBijective f hbij
  have hfc : Continuous f := (hemb.continuous.comp continuous_subtype_val).subtype_mk _
  have hopen_f : ∀ U : Set ↥S_sub, IsOpen U → IsOpen (e.symm ⁻¹' U) := by
    intro U hU
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hV, rfl⟩ := hU
    rw [hemb.isInducing.isOpen_iff] at hV
    obtain ⟨W, hW, rfl⟩ := hV
    refine ⟨W, hW, ?_⟩
    ext y
    have hfy : f (e.symm y) = y := e.apply_symm_apply y
    have hval : cliffEmb (e.symm y).1 = y.1 := congrArg Subtype.val hfy
    simp only [Set.mem_preimage, ← hval]
  have hfinv : Continuous e.symm := continuous_def.mpr hopen_f
  exact (Homeomorph.mk e hfc hfinv).symm

lemma homeomorph_card_connectedComponents {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) :
    Cardinal.mk (ConnectedComponents X) = Cardinal.mk (ConnectedComponents Y) := by
  have hle : ∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B),
      Cardinal.mk (ConnectedComponents A) ≤ Cardinal.mk (ConnectedComponents B) := fun A B _ _ e => by
    let φ : ConnectedComponents B → ConnectedComponents A :=
      Quotient.lift (fun b : B => ConnectedComponents.mk (e.symm b)) fun b₁ b₂ hrel =>
        ConnectedComponents.coe_eq_coe.mpr <|
          connectedComponent_eq <|
            (isPreconnected_connectedComponent.image e.symm
              e.symm.continuous.continuousOn).subset_connectedComponent
              ⟨b₁, mem_connectedComponent, rfl⟩
              ⟨b₂, by
                have hc : connectedComponent b₁ = connectedComponent b₂ :=
                  ConnectedComponents.coe_eq_coe.mp (Quotient.sound hrel)
                rw [hc]; exact mem_connectedComponent, rfl⟩
    refine Cardinal.mk_le_of_surjective (f := φ) fun c => ?_
    obtain ⟨a, rfl⟩ := Quotient.exists_rep c
    exact ⟨ConnectedComponents.mk (e a), congrArg ConnectedComponents.mk (e.symm_apply_apply a)⟩
  exact le_antisymm (hle X Y h) (hle Y X h.symm)

lemma card_components_t1_ge_four :
    (4 : Cardinal) ≤ Cardinal.mk (ConnectedComponents ↥(Set.range cliffEmb \ sigmaSet 1)) := by
  let Q1 : Type := ↥{q : T2 | coeffC 1 q + coeffA 1 q ≠ 0}
  have heq_card : Cardinal.mk (ConnectedComponents ↥(Set.range cliffEmb \ sigmaSet 1)) =
      Cardinal.mk (ConnectedComponents Q1) :=
    homeomorph_card_connectedComponents (complementHomeo 1)
  rw [heq_card]
  have hbeta1 : betaFn 1 = 0 := by simp [betaFn, Real.cos_pi_div_two]
  let a := alphaFn 1
  have ha_pos : 0 < a := by unfold a alphaFn; positivity
  have ha_lt : a < 1 / 10 := (abs_lt.mp (alphaFn_abs_lt 1)).2
  let c := Real.cos (a / 2)
  let s := Real.sin (a / 2)
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi (half_pos ha_pos)
    (by have := Real.pi_gt_three; linarith)
  have hs_lt_c : s < c := by
    have hs1 : s ≤ a / 2 := by
      have := Real.abs_sin_le_abs (x := a / 2)
      rwa [abs_of_pos hs_pos, abs_of_pos (half_pos ha_pos)] at this
    have hc1 : 9 / 10 < c :=
      cos_small_gt (by rw [abs_of_pos (half_pos ha_pos)]; linarith)
    linarith
  let L₁ : T2 → ℝ := fun q => c * cosCircle q.1 + s * cosCircle q.2
  let L₂ : T2 → ℝ := fun q => c * cosCircle q.2 - s * cosCircle q.1
  have hL1_cont : Continuous L₁ :=
    (continuous_const.mul (continuous_cosCircle.comp continuous_fst)).add
      (continuous_const.mul (continuous_cosCircle.comp continuous_snd))
  have hL2_cont : Continuous L₂ :=
    (continuous_const.mul (continuous_cosCircle.comp continuous_snd)).sub
      (continuous_const.mul (continuous_cosCircle.comp continuous_fst))
  have hfac : ∀ q : T2, coeffC 1 q + coeffA 1 q = 2 * Real.sin a * L₁ q * L₂ q := fun q => by
    have hca : Real.cos (2 * a) - 1 = -2 * Real.sin a ^ 2 := by
      linarith [Real.cos_two_mul a, Real.sin_sq_add_cos_sq a]
    have hsa : Real.sin (2 * a) = 2 * Real.sin a * Real.cos a := Real.sin_two_mul a
    have hca2 : c ^ 2 - s ^ 2 = Real.cos a := by
      have h := Real.cos_two_mul (a / 2)
      have hs2 := Real.sin_sq_add_cos_sq (a / 2)
      rw [show 2 * (a / 2) = a by ring] at h
      simp only [c, s]; linarith
    have hsa2 : 2 * s * c = Real.sin a := by
      have h := Real.sin_two_mul (a / 2)
      rw [show 2 * (a / 2) = a by ring] at h
      simp only [c, s]; linarith
    simp only [coeffC, coeffA, hbeta1, mul_zero, Real.cos_zero, Real.sin_zero, zero_mul, add_zero]
    change (Real.cos (2 * a) - 1) * (cosCircle q.1 ^ 2 - cosCircle q.2 ^ 2) / 2 +
      Real.sin (2 * a) * cosCircle q.1 * cosCircle q.2 = 2 * Real.sin a * L₁ q * L₂ q
    rw [hca, hsa, ← hca2, ← hsa2]
    simp only [L₁, L₂]; ring
  have hsina_pos : 0 < Real.sin a :=
    Real.sin_pos_of_pos_of_lt_pi ha_pos (by have := Real.pi_gt_three; linarith)
  have hL_ne : ∀ x : Q1, L₁ x.1 ≠ 0 ∧ L₂ x.1 ≠ 0 := fun x => by
    have hx : 2 * Real.sin a * L₁ x.1 * L₂ x.1 ≠ 0 := by rw [← hfac]; exact x.2
    exact ⟨fun h0 => hx (by simp [h0]), fun h0 => hx (by simp [h0])⟩
  classical
  let idx : Q1 → Fin 4 := fun x =>
    if 0 < L₁ x.1 then (if 0 < L₂ x.1 then 0 else 1) else (if 0 < L₂ x.1 then 2 else 3)
  have hidx_cont : Continuous idx := by
    rw [continuous_discrete_rng]
    intro k
    fin_cases k
    · convert (isOpen_lt (continuous_const : Continuous fun _ : Q1 => (0 : ℝ)) (hL1_cont.comp continuous_subtype_val)).inter
        (isOpen_lt (continuous_const : Continuous fun _ : Q1 => (0 : ℝ)) (hL2_cont.comp continuous_subtype_val)) using 1
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, idx]
      by_cases g1 : 0 < L₁ x.1 <;> by_cases g2 : 0 < L₂ x.1 <;> simp only [g1, g2, ↓reduceIte]
      · exact ⟨fun _ => ⟨g1, g2⟩, fun _ => rfl⟩
      · exact ⟨fun h => absurd h (by decide), fun ⟨_, h⟩ => absurd h g2⟩
      · exact ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h g1⟩
      · exact ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h g1⟩
    · convert (isOpen_lt (continuous_const : Continuous fun _ : Q1 => (0 : ℝ)) (hL1_cont.comp continuous_subtype_val)).inter
        (isOpen_lt (hL2_cont.comp continuous_subtype_val) (continuous_const : Continuous fun _ : Q1 => (0 : ℝ))) using 1
      ext x; have ⟨_, h2⟩ := hL_ne x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, idx]
      by_cases g1 : 0 < L₁ x.1 <;> by_cases g2 : 0 < L₂ x.1 <;> simp only [g1, g2, ↓reduceIte]
      · exact ⟨fun h => absurd h (by decide), fun ⟨_, hn⟩ => absurd (lt_trans g2 hn) (lt_irrefl _)⟩
      · exact ⟨fun _ => ⟨g1, lt_of_le_of_ne (not_lt.mp g2) h2⟩, fun _ => rfl⟩
      · exact ⟨fun h => absurd h (by decide), fun ⟨hp, _⟩ => absurd hp g1⟩
      · exact ⟨fun h => absurd h (by decide), fun ⟨hp, _⟩ => absurd hp g1⟩
    · convert (isOpen_lt (hL1_cont.comp continuous_subtype_val) (continuous_const : Continuous fun _ : Q1 => (0 : ℝ))).inter
        (isOpen_lt (continuous_const : Continuous fun _ : Q1 => (0 : ℝ)) (hL2_cont.comp continuous_subtype_val)) using 1
      ext x; have ⟨h1, _⟩ := hL_ne x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, idx]
      by_cases g1 : 0 < L₁ x.1 <;> by_cases g2 : 0 < L₂ x.1 <;> simp only [g1, g2, ↓reduceIte]
      · exact ⟨fun h => absurd h (by decide), fun ⟨hn, _⟩ => absurd (lt_trans g1 hn) (lt_irrefl _)⟩
      · exact ⟨fun h => absurd h (by decide), fun ⟨hn, _⟩ => absurd (lt_trans g1 hn) (lt_irrefl _)⟩
      · exact ⟨fun _ => ⟨lt_of_le_of_ne (not_lt.mp g1) h1, g2⟩, fun _ => rfl⟩
      · exact ⟨fun h => absurd h (by decide), fun ⟨_, hp⟩ => absurd hp g2⟩
    · convert (isOpen_lt (hL1_cont.comp continuous_subtype_val) (continuous_const : Continuous fun _ : Q1 => (0 : ℝ))).inter
        (isOpen_lt (hL2_cont.comp continuous_subtype_val) (continuous_const : Continuous fun _ : Q1 => (0 : ℝ))) using 1
      ext x; have ⟨h1, h2⟩ := hL_ne x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, idx]
      by_cases g1 : 0 < L₁ x.1 <;> by_cases g2 : 0 < L₂ x.1 <;> simp only [g1, g2, ↓reduceIte]
      · exact ⟨fun h => absurd h (by decide), fun ⟨hn, _⟩ => absurd (lt_trans g1 hn) (lt_irrefl _)⟩
      · exact ⟨fun h => absurd h (by decide), fun ⟨hn, _⟩ => absurd (lt_trans g1 hn) (lt_irrefl _)⟩
      · exact ⟨fun h => absurd h (by decide), fun ⟨_, hn⟩ => absurd (lt_trans g2 hn) (lt_irrefl _)⟩
      · exact ⟨fun _ => ⟨lt_of_le_of_ne (not_lt.mp g1) h1, lt_of_le_of_ne (not_lt.mp g2) h2⟩,
          fun _ => rfl⟩
  let liftIdx : ConnectedComponents Q1 → Fin 4 := hidx_cont.connectedComponentsLift
  have hsurj : Function.Surjective liftIdx := by
    have hmk : ∀ (u v : ℝ), L₁ ((u : AddCircle twoPi), (v : AddCircle twoPi)) ≠ 0 →
        L₂ ((u : AddCircle twoPi), (v : AddCircle twoPi)) ≠ 0 →
        coeffC 1 ((u : AddCircle twoPi), (v : AddCircle twoPi)) +
          coeffA 1 ((u : AddCircle twoPi), (v : AddCircle twoPi)) ≠ 0 := fun u v h1 h2 => by
      rw [hfac]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hsina_pos.ne') h1) h2
    intro k; fin_cases k
    · have h1 : 0 < L₁ (((0 : ℝ) : AddCircle twoPi), ((0 : ℝ) : AddCircle twoPi)) := by
        simp only [L₁, cosCircle_coe, Real.cos_zero]; linarith
      have h2 : 0 < L₂ (((0 : ℝ) : AddCircle twoPi), ((0 : ℝ) : AddCircle twoPi)) := by
        simp only [L₂, cosCircle_coe, Real.cos_zero]; linarith
      refine ⟨ConnectedComponents.mk ⟨(((0 : ℝ) : AddCircle twoPi), ((0 : ℝ) : AddCircle twoPi)),
        hmk 0 0 h1.ne' h2.ne'⟩, ?_⟩
      show idx _ = 0; simp only [idx, h1, h2, ↓reduceIte]
    · have h1 : 0 < L₁ (((0 : ℝ) : AddCircle twoPi), ((Real.pi : ℝ) : AddCircle twoPi)) := by
        simp only [L₁, cosCircle_coe, Real.cos_zero, Real.cos_pi]; linarith
      have h2 : L₂ (((0 : ℝ) : AddCircle twoPi), ((Real.pi : ℝ) : AddCircle twoPi)) < 0 := by
        simp only [L₂, cosCircle_coe, Real.cos_zero, Real.cos_pi]; linarith
      refine ⟨ConnectedComponents.mk ⟨(((0 : ℝ) : AddCircle twoPi), ((Real.pi : ℝ) : AddCircle twoPi)),
        hmk 0 Real.pi h1.ne' h2.ne⟩, ?_⟩
      show idx _ = 1; simp only [idx, h1, not_lt.mpr h2.le, ↓reduceIte]
    · have h1 : L₁ (((Real.pi : ℝ) : AddCircle twoPi), ((0 : ℝ) : AddCircle twoPi)) < 0 := by
        simp only [L₁, cosCircle_coe, Real.cos_zero, Real.cos_pi]; linarith
      have h2 : 0 < L₂ (((Real.pi : ℝ) : AddCircle twoPi), ((0 : ℝ) : AddCircle twoPi)) := by
        simp only [L₂, cosCircle_coe, Real.cos_zero, Real.cos_pi]; linarith
      refine ⟨ConnectedComponents.mk ⟨(((Real.pi : ℝ) : AddCircle twoPi), ((0 : ℝ) : AddCircle twoPi)),
        hmk Real.pi 0 h1.ne h2.ne'⟩, ?_⟩
      show idx _ = 2; simp only [idx, not_lt.mpr h1.le, h2, ↓reduceIte]
    · have h1 : L₁ (((Real.pi : ℝ) : AddCircle twoPi), ((Real.pi : ℝ) : AddCircle twoPi)) < 0 := by
        simp only [L₁, cosCircle_coe, Real.cos_pi]; linarith
      have h2 : L₂ (((Real.pi : ℝ) : AddCircle twoPi), ((Real.pi : ℝ) : AddCircle twoPi)) < 0 := by
        simp only [L₂, cosCircle_coe, Real.cos_pi]; linarith
      refine ⟨ConnectedComponents.mk
        ⟨(((Real.pi : ℝ) : AddCircle twoPi), ((Real.pi : ℝ) : AddCircle twoPi)),
          hmk Real.pi Real.pi h1.ne h2.ne⟩, ?_⟩
      show idx _ = 3; simp only [idx, not_lt.mpr h1.le, not_lt.mpr h2.le, ↓reduceIte]
  calc (4 : Cardinal) = Cardinal.mk (Fin 4) := by simp
    _ ≤ Cardinal.mk (ConnectedComponents Q1) := Cardinal.mk_le_of_surjective hsurj

lemma card_components_t2_le_two :
    Cardinal.mk (ConnectedComponents ↥(Set.range cliffEmb \ sigmaSet 2)) ≤ 2 := by
  let Q2 : Type := ↥{q : T2 | coeffC 2 q + coeffA 2 q ≠ 0}
  have heq_card : Cardinal.mk (ConnectedComponents ↥(Set.range cliffEmb \ sigmaSet 2)) =
      Cardinal.mk (ConnectedComponents Q2) :=
    homeomorph_card_connectedComponents (complementHomeo 2)
  rw [heq_card]
  have hbeta2 : betaFn 2 = -alphaFn 2 := by
    simp [betaFn, show Real.pi / 2 * 2 = Real.pi by ring, Real.cos_pi]
  let a := alphaFn 2
  have ha_pos : 0 < a := by unfold a alphaFn; positivity
  have ha_lt : a < 1 / 10 := (abs_lt.mp (alphaFn_abs_lt 2)).2
  have hsin2a : 0 < Real.sin (2 * a) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by have := Real.pi_gt_three; linarith)
  have hval : ∀ x y : ℝ,
      coeffC 2 ((x : AddCircle twoPi), (y : AddCircle twoPi)) +
        coeffA 2 ((x : AddCircle twoPi), (y : AddCircle twoPi)) =
        Real.sin (2 * a) * Real.cos (x + y) := fun x y => by
    simp only [coeffC, coeffA, hbeta2, mul_neg, Real.cos_neg, sub_self, zero_mul, zero_div,
      zero_add, Real.sin_neg, cosCircle_coe, sinCircle_coe, Real.cos_add]
    change Real.sin (2 * a) * Real.cos x * Real.cos y +
      -Real.sin (2 * a) * Real.sin x * Real.sin y = _
    ring
  have hmem_pos : (((0 : ℝ) : AddCircle twoPi), ((0 : ℝ) : AddCircle twoPi)) ∈
      {q : T2 | coeffC 2 q + coeffA 2 q ≠ 0} := by
    change coeffC 2 _ + coeffA 2 _ ≠ 0; rw [hval]; simp [hsin2a.ne']
  have hmem_neg : (((Real.pi : ℝ) : AddCircle twoPi), ((0 : ℝ) : AddCircle twoPi)) ∈
      {q : T2 | coeffC 2 q + coeffA 2 q ≠ 0} := by
    change coeffC 2 _ + coeffA 2 _ ≠ 0; rw [hval]; simp [hsin2a.ne']
  let q_pos : Q2 := ⟨(((0 : ℝ) : AddCircle twoPi), ((0 : ℝ) : AddCircle twoPi)), hmem_pos⟩
  let q_neg : Q2 := ⟨(((Real.pi : ℝ) : AddCircle twoPi), ((0 : ℝ) : AddCircle twoPi)), hmem_neg⟩
  -- Every point of Q2 is joined in Q2 either to q_pos or to q_neg!
  have hjoin_strip : ∀ (x₀ y₀ x₁ y₁ lo hi : ℝ),
      lo < x₀ + y₀ → x₀ + y₀ < hi → lo < x₁ + y₁ → x₁ + y₁ < hi →
      (∀ w : ℝ, lo < w → w < hi → Real.cos w ≠ 0) →
      ∀ (p₀ p₁ : Q2),
        p₀.1 = ((x₀ : AddCircle twoPi), (y₀ : AddCircle twoPi)) →
        p₁.1 = ((x₁ : AddCircle twoPi), (y₁ : AddCircle twoPi)) →
        ConnectedComponents.mk p₀ = ConnectedComponents.mk p₁ := by
    intro x₀ y₀ x₁ y₁ lo hi h0l h0h h1l h1h hcos p₀ p₁ hp₀ hp₁
    let γx : ℝ → ℝ := fun τ => (1 - τ) * x₀ + τ * x₁
    let γy : ℝ → ℝ := fun τ => (1 - τ) * y₀ + τ * y₁
    have hγmem : ∀ τ : unitInterval,
        ((γx τ.1 : AddCircle twoPi), (γy τ.1 : AddCircle twoPi)) ∈
          {q : T2 | coeffC 2 q + coeffA 2 q ≠ 0} := fun τ => by
      simp only [Set.mem_ofPred, hval]
      refine mul_ne_zero hsin2a.ne' (hcos _ ?_ ?_)
      · have hsum : γx τ.1 + γy τ.1 = (1 - τ.1) * (x₀ + y₀) + τ.1 * (x₁ + y₁) := by
          simp only [γx, γy]; ring
        rw [hsum]
        have hτ0 : 0 ≤ τ.1 := τ.2.1
        have hτ1 : 0 ≤ 1 - τ.1 := sub_nonneg.mpr τ.2.2
        rcases eq_or_lt_of_le hτ0 with h0 | h0
        · rw [← h0]; linarith
        · nlinarith
      · have hsum : γx τ.1 + γy τ.1 = (1 - τ.1) * (x₀ + y₀) + τ.1 * (x₁ + y₁) := by
          simp only [γx, γy]; ring
        rw [hsum]
        have hτ0 : 0 ≤ τ.1 := τ.2.1
        have hτ1 : 0 ≤ 1 - τ.1 := sub_nonneg.mpr τ.2.2
        rcases eq_or_lt_of_le hτ0 with h0 | h0
        · rw [← h0]; linarith
        · nlinarith
    let γ : unitInterval → Q2 := fun τ =>
      ⟨((γx τ.1 : AddCircle twoPi), (γy τ.1 : AddCircle twoPi)), hγmem τ⟩
    have hγc : Continuous γ :=
      (((continuous_quotient_mk'.comp
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const))).prodMk
        (continuous_quotient_mk'.comp
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)))).subtype_mk hγmem)
    have hpc : IsPreconnected (Set.univ : Set unitInterval) :=
      (Subtype.preconnectedSpace (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))).isPreconnected_univ
    exact ConnectedComponents.coe_eq_coe.mpr
      (connectedComponent_eq <|
        (hpc.image γ hγc.continuousOn).subset_connectedComponent
          ⟨(0 : unitInterval), Set.mem_univ _, Subtype.ext (by simp [γ, γx, γy, hp₀])⟩
          ⟨(1 : unitInterval), Set.mem_univ _, Subtype.ext (by simp [γ, γx, γy, hp₁])⟩)
  let pick : Fin 2 → ConnectedComponents Q2 :=
    ![ConnectedComponents.mk q_pos, ConnectedComponents.mk q_neg]
  have hsurj : Function.Surjective pick := by
    intro cc
    obtain ⟨p, rfl⟩ := Quotient.exists_rep cc
    obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective p.1.1
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective p.1.2
    have hpi : 0 < Real.pi := Real.pi_pos
    have h2pi : 0 < twoPi := by unfold twoPi; positivity
    let k : ℤ := Int.floor ((x₀ + y + Real.pi / 2) / twoPi)
    let x : ℝ := x₀ - k * twoPi
    have hx_eq : (x : AddCircle twoPi) = p.1.1 := by
      rw [← hx₀]
      change ((x₀ - k * twoPi : ℝ) : AddCircle twoPi) = (x₀ : AddCircle twoPi)
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      exact ⟨k, by simp [zsmul_eq_mul]⟩
    have hp_eq : p.1 = ((x : AddCircle twoPi), (y : AddCircle twoPi)) :=
      Prod.ext hx_eq.symm hy.symm
    have hlo : -(Real.pi / 2) ≤ x + y := by
      have := Int.floor_le ((x₀ + y + Real.pi / 2) / twoPi)
      rw [le_div_iff₀ h2pi] at this
      simp only [x, k, twoPi] at this ⊢; linarith
    have hhi : x + y < 3 * Real.pi / 2 := by
      have := Int.lt_floor_add_one ((x₀ + y + Real.pi / 2) / twoPi)
      rw [div_lt_iff₀ h2pi] at this
      simp only [x, k, twoPi] at this ⊢; linarith
    have hcos_ne : Real.cos (x + y) ≠ 0 := by
      have := p.2; simp only [Set.mem_ofPred, hp_eq, hval] at this
      exact right_ne_zero_of_mul this
    have hne1 : x + y ≠ -(Real.pi / 2) := fun h => hcos_ne (by rw [h, Real.cos_neg, Real.cos_pi_div_two])
    have hne2 : x + y ≠ Real.pi / 2 := fun h => hcos_ne (by rw [h, Real.cos_pi_div_two])
    rcases lt_or_gt_of_ne hne2 with hlt | hgt
    · refine ⟨0, ?_⟩
      exact hjoin_strip 0 0 x y (-(Real.pi / 2)) (Real.pi / 2)
        (by linarith) (by linarith) (lt_of_le_of_ne hlo hne1.symm) hlt
        (fun w h1 h2 => (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩).ne') q_pos p rfl hp_eq
    · refine ⟨1, ?_⟩
      exact hjoin_strip Real.pi 0 x y (Real.pi / 2) (3 * Real.pi / 2)
        (by linarith) (by linarith) hgt hhi
        (fun w h1 h2 => by
          have : Real.cos w = -Real.cos (w - Real.pi) := by
            rw [Real.cos_sub_pi]; ring
          rw [this]
          exact neg_ne_zero.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne')
        q_neg p rfl hp_eq
  calc Cardinal.mk (ConnectedComponents Q2) ≤ Cardinal.mk (Fin 2) :=
        Cardinal.mk_le_of_surjective hsurj
    _ = 2 := by simp

theorem disproof : ¬ (∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ∞ M],
    IsOrientableManifold 3 M →
    ∀ (g : RiemannianMetricFamily M)
      (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
      [CompactSpace S] [ConnectedSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S],
    IsOrientableManifold 2 S →
    ∀ (ι : S → M), IsSmoothSurfaceEmbedding S M ι →
    (∀ t : ℝ, IsMinimalSurface (g.inner t) (Set.range ι)) →
    ∀ (Sigma : ℝ → Set M), IsMinimalNormalGraphFamily g ι Sigma →
    Sigma 0 = Set.range ι →
    (∀ t : ℝ, t ≠ 0 → Sigma t ≠ Set.range ι) →
    ∀ t₁ t₂ : ℝ, t₁ ≠ 0 → t₂ ≠ 0 →
      Cardinal.mk (ConnectedComponents ↥(Set.range ι \ Sigma t₁)) =
        Cardinal.mk (ConnectedComponents ↥(Set.range ι \ Sigma t₂))) := by
  intro hmain
  have heq := hmain S3 s3_orientable roundMetric T2 t2_orientable cliffEmb
    cliffEmb_isSmoothSurfaceEmbedding clifford_isMinimal sigmaSet sigmaSet_isNormalGraphFamily
    sigmaSet_zero (fun t ht => sigmaSet_ne_of_ne_zero ht) 1 2 one_ne_zero (by norm_num)
  have h4 : (4 : Cardinal) ≤ 2 := by
    calc (4 : Cardinal)
        ≤ Cardinal.mk (ConnectedComponents ↥(Set.range cliffEmb \ sigmaSet 1)) :=
          card_components_t1_ge_four
      _ = Cardinal.mk (ConnectedComponents ↥(Set.range cliffEmb \ sigmaSet 2)) := heq
      _ ≤ 2 := card_components_t2_le_two
  exact (by norm_num : ¬ ((4 : Cardinal) ≤ 2)) h4

end Mo406599

/-- Disproof of the statement of MathOverflow 406599. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406599.main) :=
  Mo406599.disproof
