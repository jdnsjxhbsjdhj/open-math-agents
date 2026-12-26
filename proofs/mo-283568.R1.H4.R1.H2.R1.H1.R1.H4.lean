import OMAReductions.R_mo_283568_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H4
open OMA.S_mo_283568 MeasureTheory Filter Topology Function
open scoped ContDiff

abbrev Poly := MvPolynomial (Fin 3) ℝ

noncomputable def restrictSphere (P : Poly) (x : S2) : ℝ :=
  MvPolynomial.eval (fun k => (x : E3) k) P

private lemma eval_smooth {s : Set E3} {v : Fin 3 → E3 → ℝ}
    (hv : ∀ k, ContDiffOn ℝ 2 (v k) s) (P : Poly) :
    ContDiffOn ℝ 2 (fun y => MvPolynomial.eval (fun k => v k y) P) s := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiffOn_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p n hp => simpa using hp.mul (hv n)

private lemma radial_smooth (P : Poly) :
    ContDiffOn ℝ 2 (radialExtend (restrictSphere P)) {0}ᶜ := by
  have h : ContDiffOn ℝ 2 (fun y : E3 =>
      MvPolynomial.eval (fun k => ‖y‖⁻¹ * y k) P) {0}ᶜ := by
    refine eval_smooth (fun k => ?_) P
    refine ContDiffOn.mul (ContDiffOn.inv ?_ ?_)
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn
    · exact fun y hy => (contDiffAt_norm ℝ hy).contDiffWithinAt
    · exact fun y hy => norm_ne_zero_iff.mpr hy
  refine h.congr fun y hy => ?_
  unfold radialExtend restrictSphere
  rw [dif_neg (show ¬ y = 0 from hy)]
  simp

private lemma radial_homogeneous (u : S2 → ℝ) (c : ℝ) (hc : 0 < c) (y : E3) :
    radialExtend u (c • y) = radialExtend u y := by
  by_cases hy : y = 0
  · rw [hy, smul_zero]
  have hcy : c • y ≠ 0 := smul_ne_zero hc.ne' hy
  unfold radialExtend
  rw [dif_neg hcy, dif_neg hy]
  congr 1
  apply Subtype.ext
  change ‖c • y‖⁻¹ • (c • y) = ‖y‖⁻¹ • y
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  congr 1
  have := norm_ne_zero_iff.mpr hy
  field_simp

private lemma degree_frequency_injective : Function.Injective (fun n : ℕ => -((n : ℝ) * (n + 1))) := by
  intro i j hij
  by_contra h
  have hne : (i : ℝ) ≠ j := by exact_mod_cast h
  have hp : 0 < (i : ℝ) + (j : ℝ) + 1 := by positivity
  have hprod : ((i : ℝ) - (j : ℝ)) * ((i : ℝ) + (j : ℝ) + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hprod with h₀ | h₁
  · exact hne (sub_eq_zero.mp h₀)
  · exact hp.ne' h₁

private lemma partial_mul {f g : E3 → ℝ} {y : E3} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (i : Fin 3) :
    partialDeriv3 (fun z => f z * g z) i y =
      partialDeriv3 f i y * g y + f y * partialDeriv3 g i y := by
  simp only [partialDeriv3, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma partial_add {f g : E3 → ℝ} {y : E3} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (i : Fin 3) :
    partialDeriv3 (fun z => f z + g z) i y = partialDeriv3 f i y + partialDeriv3 g i y := by
  simp [partialDeriv3, fderiv_fun_add hf hg]

private lemma partial_congr {f g : E3 → ℝ} {y : E3} (h : f =ᶠ[nhds y] g) (i : Fin 3) :
    partialDeriv3 f i y = partialDeriv3 g i y := by
  rw [partialDeriv3, partialDeriv3, h.fderiv_eq]

private lemma unit_norm_eq (x : S2) : ‖(x : E3)‖ = 1 := by
  simpa using x.property

private lemma unit_norm_ne (x : S2) : (x : E3) ≠ 0 := by
  exact norm_ne_zero_iff.mp (unit_norm_eq x ▸ one_ne_zero)

private noncomputable def ambLap (f : E3 → ℝ) (y : E3) : ℝ :=
  ∑ i : Fin 3, partialDeriv3 (partialDeriv3 f i) i y
private lemma second_partial_mul {f g : E3 → ℝ} (hf : ContDiffOn ℝ 2 f {0}ᶜ)
    (hg : ContDiffOn ℝ 2 g {0}ᶜ) {x : E3} (hx : x ≠ 0) (i : Fin 3) :
    partialDeriv3 (partialDeriv3 (fun y => f y * g y) i) i x =
      partialDeriv3 (partialDeriv3 f i) i x * g x +
        2 * partialDeriv3 f i x * partialDeriv3 g i x +
        f x * partialDeriv3 (partialDeriv3 g i) i x := by
  have ho : IsOpen ({0}ᶜ : Set E3) := isOpen_compl_singleton
  have hfd (y : E3) (hy : y ≠ 0) : DifferentiableAt ℝ f y :=
    (hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num)
  have hgd (y : E3) (hy : y ≠ 0) : DifferentiableAt ℝ g y :=
    (hg.contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num)
  have hfd' : DifferentiableAt ℝ (partialDeriv3 f i) x :=
    (((hf.fderiv_of_isOpen (m := 1) ho (by norm_num)).contDiffAt (ho.mem_nhds hx)).differentiableAt
      (by norm_num)).clm_apply (differentiableAt_const _)
  have hgd' : DifferentiableAt ℝ (partialDeriv3 g i) x :=
    (((hg.fderiv_of_isOpen (m := 1) ho (by norm_num)).contDiffAt (ho.mem_nhds hx)).differentiableAt
      (by norm_num)).clm_apply (differentiableAt_const _)
  have he : partialDeriv3 (fun y => f y * g y) i =ᶠ[nhds x]
      fun y => partialDeriv3 f i y * g y + f y * partialDeriv3 g i y := by
    filter_upwards [ho.mem_nhds (show x ∈ ({0}ᶜ : Set E3) from hx)] with y hy
    exact partial_mul (hfd y hy) (hgd y hy) i
  rw [partial_congr he i,
    partial_add (f := fun y => partialDeriv3 f i y * g y) (g := fun y => f y * partialDeriv3 g i y)
      (hfd'.mul (hgd x hx)) ((hfd x hx).mul hgd') i,
    partial_mul hfd' (hgd x hx) i, partial_mul (hfd x hx) hgd' i]
  ring

private lemma lap_eq_second {g : E3 → ℝ} {x : E3}
    (hg : DifferentiableAt ℝ (fderiv ℝ g) x) (i : Fin 3) :
    partialDeriv3 (partialDeriv3 g i) i x =
      fderiv ℝ (fderiv ℝ g) x (basisVec3 i) (basisVec3 i) := by
  have h := hg.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVec3 i) x)
  change (fderiv ℝ (fun y => fderiv ℝ g y (basisVec3 i)) x) (basisVec3 i) = _
  simpa using congrArg (fun L : E3 →L[ℝ] ℝ => L (basisVec3 i)) h.fderiv

private lemma derivative_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E3 → F} {x : E3} {c k : ℝ} (hc : c ≠ 0)
    (hx : DifferentiableAt ℝ g x) (hcx : DifferentiableAt ℝ g (c • x))
    (he : (fun y => g (c • y)) =ᶠ[nhds x] fun y => k • g y) :
    fderiv ℝ g (c • x) = (c⁻¹ * k) • fderiv ℝ g x := by
  have hscalar : HasFDerivAt (fun y : E3 => c • y)
      (c • ContinuousLinearMap.id ℝ E3) x := by
    exact (hasFDerivAt_id (𝕜 := ℝ) x).const_smul c
  have h₁ := hcx.hasFDerivAt.comp x hscalar
  have h₂ := hx.hasFDerivAt.const_smul k
  have heq := (h₁.congr_of_eventuallyEq he.symm).unique h₂
  have heq' : c • fderiv ℝ g (c • x) = k • fderiv ℝ g x := by
    simpa [ContinuousLinearMap.comp_smul] using heq
  calc
    fderiv ℝ g (c • x) = c⁻¹ • (c • fderiv ℝ g (c • x)) := by
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = (c⁻¹ * k) • fderiv ℝ g x := by rw [heq', smul_smul]

open scoped SchwartzMap Laplacian

private noncomputable def annulusBump : ContDiffBump (1 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private noncomputable def annulusCutoff (y : E3) : ℝ := annulusBump (‖y‖^2)

private lemma cutoff_smooth : ContDiff ℝ ∞ annulusCutoff :=
  annulusBump.contDiff.comp (contDiff_norm_sq ℝ)

private lemma cutoff_zero_of_small (y : E3) (hy : ‖y‖ < 1 / 2) :
    annulusCutoff y = 0 := by
  apply annulusBump.zero_of_le_dist
  change 1 / 2 ≤ dist (‖y‖^2) 1
  rw [Real.dist_eq]
  have hn := norm_nonneg y
  have hsq : ‖y‖^2 ≤ 1 / 4 := by nlinarith [mul_nonneg hn (sub_nonneg.mpr hy.le)]
  rw [abs_of_nonpos (by linarith)]
  linarith

private lemma cutoff_zero_of_large (y : E3) (hy : 2 < ‖y‖) :
    annulusCutoff y = 0 := by
  apply annulusBump.zero_of_le_dist
  change 1 / 2 ≤ dist (‖y‖^2) 1
  have hsq : 4 < ‖y‖^2 := by
    nlinarith [mul_nonneg (norm_nonneg y) (sub_nonneg.mpr hy.le)]
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

private lemma radial_smooth_all (P : Poly) :
    ContDiffOn ℝ ∞ (radialExtend (restrictSphere P)) {0}ᶜ := by
  let g (j : Fin 3) (y : E3) := ‖y‖⁻¹ * y j
  have hg : ∀ j, ContDiffOn ℝ ∞ (g j) {0}ᶜ := fun j =>
    ContDiffOn.mul (ContDiffOn.inv (fun y hy => (contDiffAt_norm ℝ hy).contDiffWithinAt)
      (fun _ hy => norm_ne_zero_iff.mpr hy)) (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn
  have h (Q : Poly) : ContDiffOn ℝ ∞ (fun y : E3 => MvPolynomial.eval (fun j => g j y) Q) {0}ᶜ := by
    induction Q using MvPolynomial.induction_on with
    | C a => simpa using contDiffOn_const
    | add p q hp hq => simpa using hp.add hq
    | mul_X p j hp => simpa using hp.mul (hg j)
  refine (h P).congr fun y hy => ?_
  unfold radialExtend restrictSphere
  rw [dif_neg (show y ≠ 0 from hy)]
  simp [g]

private lemma cutoff_mul_smooth (P : Poly) :
    ContDiff ℝ ∞ (fun y => annulusCutoff y * radialExtend (restrictSphere P) y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst y
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : E3) (show 0 < (1 / 2 : ℝ) by norm_num)] with z hz
    have hn : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    rw [cutoff_zero_of_small z hn, zero_mul]
  · exact cutoff_smooth.contDiffAt.mul
      ((radial_smooth_all P).contDiffAt (isOpen_compl_singleton.mem_nhds hy))

private lemma cutoff_mul_compact (f : E3 → ℝ) :
    HasCompactSupport (fun y => annulusCutoff y * f y) := by
  refine (isCompact_closedBall (0 : E3) 2).of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  apply hy
  change annulusCutoff y * f y = 0
  rw [cutoff_zero_of_large y (lt_of_not_ge h), zero_mul]

private lemma ambient_Laplacian_eq (f : E3 → ℝ) {y : E3}
    (hd : DifferentiableAt ℝ (fderiv ℝ f) y) : (Δ f) y = ambLap f y := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  unfold ambLap
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply, lap_eq_second hd i]
  rfl

private lemma cutoff_ambient_Laplacian (P : Poly) (y : E3) :
    let f := fun z => annulusCutoff z * radialExtend (restrictSphere P) z
    (Δ f) y = ambLap f y := by
  dsimp only
  apply ambient_Laplacian_eq
  have h : ContDiff ℝ 2 (fun z => annulusCutoff z * radialExtend (restrictSphere P) z) :=
    (cutoff_mul_smooth P).of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  exact (h.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y

private lemma cutoff_skew_integral (P Q : Poly) :
    let f := fun y => annulusCutoff y * radialExtend (restrictSphere P) y
    let g := fun y => annulusCutoff y * radialExtend (restrictSphere Q) y
    (∫ y, f y * ambLap g y ∂(volume : Measure E3)) =
      ∫ y, ambLap f y * g y ∂(volume : Measure E3) := by
  dsimp only
  let f := (cutoff_mul_compact (radialExtend (restrictSphere P))).toSchwartzMap (cutoff_mul_smooth P)
  let g := (cutoff_mul_compact (radialExtend (restrictSphere Q))).toSchwartzMap (cutoff_mul_smooth Q)
  have hf (y : E3) : (Δ (f : E3 → ℝ)) y = ambLap f y := cutoff_ambient_Laplacian P y
  have hg (y : E3) : (Δ (g : E3 → ℝ)) y = ambLap g y := cutoff_ambient_Laplacian Q y
  change (∫ y, f y * ambLap g y ∂(volume : Measure E3)) = _
  change _ = ∫ y, ambLap f y * g y ∂(volume : Measure E3)
  have h := SchwartzMap.integral_mul_laplacian_right_eq_left (μ := (volume : Measure E3)) f g
  simpa only [SchwartzMap.laplacian_apply, hf, hg] using h

private lemma basis_expansion (y : E3) : (∑ i : Fin 3, y i • basisVec3 i) = y := by
  ext i
  simp [basisVec3, Pi.single_apply, mul_ite]

private lemma radial_euler_at {g : E3 → ℝ} {y : E3} (hd : DifferentiableAt ℝ g y)
    (hh : ∀ (c : ℝ), 0 < c → ∀ z : E3, g (c • z) = g z) :
    (∑ i : Fin 3, y i * partialDeriv3 g i y) = 0 := by
  have hfun : (fun c : ℝ => g (c • y)) =ᶠ[nhds 1] fun _ => g y := by
    filter_upwards [isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) from by norm_num)] with c hc
    exact hh c hc y
  have hpath : HasDerivAt (fun c : ℝ => c • y) y 1 := by
    simpa using (hasDerivAt_id' (x := (1 : ℝ))).smul_const y
  have hdy : HasFDerivAt g (fderiv ℝ g y) ((1 : ℝ) • y) := by
    simpa using hd.hasFDerivAt
  have h : HasDerivAt (fun c : ℝ => g (c • y)) (fderiv ℝ g y y) 1 :=
    hdy.comp_hasDerivAt 1 hpath
  have hz : fderiv ℝ g y y = 0 := by
    rw [← h.deriv, hfun.deriv_eq, deriv_const]
  simp only [partialDeriv3, ← smul_eq_mul, ← map_smul, ← map_sum, basis_expansion, hz]

private lemma partial_cutoff (y : E3) (i : Fin 3) :
    partialDeriv3 annulusCutoff i y = 2 * (deriv annulusBump (‖y‖^2)) * y i := by
  have hb : DifferentiableAt ℝ (annulusBump : ℝ → ℝ) (‖y‖^2) := (annulusBump.contDiffAt (n := 1)).differentiableAt (by norm_num)
  have h₁ := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have h₂ := hb.hasDerivAt.comp_hasFDerivAt y h₁
  change (fderiv ℝ ((annulusBump : ℝ → ℝ) ∘ fun z : E3 => ‖z‖^2) y) (basisVec3 i) = _
  rw [h₂.fderiv]
  simp [basisVec3, EuclideanSpace.inner_single_right]
  ring

private lemma lap_cutoff_difference (P Q : Poly) {y : E3} (hy : y ≠ 0) :
    let u := radialExtend (restrictSphere P)
    let v := radialExtend (restrictSphere Q)
    let χ := annulusCutoff
    let f := fun z => χ z * u z
    let g := fun z => χ z * v z
    f y * ambLap g y - ambLap f y * g y =
      (χ y)^2 * (u y * ambLap v y - ambLap u y * v y) := by
  dsimp only
  let u := radialExtend (restrictSphere P)
  let v := radialExtend (restrictSphere Q)
  let χ := annulusCutoff
  have hχ : ContDiffOn ℝ 2 χ {0}ᶜ := (cutoff_smooth.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).contDiffOn
  have hu := radial_smooth P
  have hv := radial_smooth Q
  have ho : IsOpen ({0}ᶜ : Set E3) := isOpen_compl_singleton
  have heu : (∑ i : Fin 3, y i * partialDeriv3 u i y) = 0 :=
    radial_euler_at ((hu.contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num))
      (radial_homogeneous (restrictSphere P))
  have hev : (∑ i : Fin 3, y i * partialDeriv3 v i y) = 0 :=
    radial_euler_at ((hv.contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num))
      (radial_homogeneous (restrictSphere Q))
  have rule (g : E3 → ℝ) (hg : ContDiffOn ℝ 2 g {0}ᶜ)
      (he : (∑ i : Fin 3, y i * partialDeriv3 g i y) = 0) :
      ambLap (fun z => χ z * g z) y = ambLap χ y * g y + χ y * ambLap g y := by
    unfold ambLap
    simp_rw [second_partial_mul hχ hg hy, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
    have hcross : (∑ i : Fin 3, 2 * partialDeriv3 χ i y * partialDeriv3 g i y) = 0 := by
      calc
        _ = (4 * deriv annulusBump (‖y‖^2)) * (∑ i : Fin 3, y i * partialDeriv3 g i y) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          change 2 * partialDeriv3 annulusCutoff i y * _ = _
          rw [partial_cutoff]
          ring
        _ = 0 := by rw [he, mul_zero]
    rw [hcross, add_zero]
  rw [rule u hu heu, rule v hv hev]
  ring

private lemma lap_radial_scale (P : Poly) {r : ℝ} (hr : 0 < r) (x : S2) :
    ambLap (radialExtend (restrictSphere P)) (r • (x : E3)) =
      r⁻¹ * r⁻¹ * sphereLaplacian (restrictSphere P) x := by
  let g := radialExtend (restrictSphere P)
  have hg := radial_smooth P
  have hopen : IsOpen ({0}ᶜ : Set E3) := isOpen_compl_singleton
  have hd : ∀ z : E3, z ≠ 0 → DifferentiableAt ℝ g z := fun z hz =>
    (hg.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by norm_num)
  have hd' (i : Fin 3) (z : E3) (hz : z ≠ 0) : DifferentiableAt ℝ (partialDeriv3 g i) z :=
    (((hg.fderiv_of_isOpen (m := 1) hopen (by norm_num)).contDiffAt
      (hopen.mem_nhds hz)).differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)
  have hscale (i : Fin 3) (z : E3) (hz : z ≠ 0) :
      partialDeriv3 g i (r • z) = r⁻¹ • partialDeriv3 g i z := by
    have h := derivative_scale (k := 1) hr.ne' (hd z hz)
      (hd (r • z) (smul_ne_zero hr.ne' hz))
      (Filter.Eventually.of_forall fun w => by
        change g (r • w) = (1 : ℝ) • g w
        rw [one_smul]
        exact radial_homogeneous (restrictSphere P) r hr w)
    unfold partialDeriv3
    simp [h]
  have hx := unit_norm_ne x
  change ambLap g (r • (x : E3)) = r⁻¹ * r⁻¹ * ambLap g x
  unfold ambLap
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hscale₂ := derivative_scale hr.ne' (hd' i x hx)
    (hd' i _ (smul_ne_zero hr.ne' hx))
    (Filter.eventually_of_mem (hopen.mem_nhds hx) fun z hz => hscale i z hz)
  simp [partialDeriv3, hscale₂]

private lemma radial_unit (f : S2 → ℝ) (x : S2) : radialExtend f x = f x := by
  unfold radialExtend
  rw [dif_neg (unit_norm_ne x)]
  congr 1
  apply Subtype.ext
  change ‖(x : E3)‖⁻¹ • (x : E3) = x
  simp [unit_norm_eq x]

private noncomputable def radialWeight (r : Set.Ioi (0 : ℝ)) : ℝ :=
  (annulusBump ((r : ℝ)^2))^2 * (r : ℝ)⁻¹ * (r : ℝ)⁻¹

private lemma annulusBump_square_support {r : ℝ} (hr : 0 < r)
    (h : annulusBump (r^2) ≠ 0) : r ∈ Set.Icc (1 / 2 : ℝ) 2 := by
  have hb : r^2 ∈ Function.support annulusBump := h
  rw [annulusBump.support_eq, Metric.mem_ball, Real.dist_eq] at hb
  change |r^2 - 1| < 1 / 2 at hb
  obtain ⟨hl, hu⟩ := abs_lt.mp hb
  constructor <;> by_contra! hbad
  · nlinarith [mul_nonneg hr.le (show 0 ≤ 1 / 2 - r by linarith)]
  · nlinarith [mul_nonneg hr.le (show 0 ≤ r - 2 by linarith)]

private lemma radialWeight_integral_pos (n : ℕ) (hn : n = 2) :
    0 < ∫ r, radialWeight r ∂(Measure.volumeIoiPow n) := by
  subst n
  let μ : Measure (Set.Ioi (0 : ℝ)) := (volume : Measure ℝ).comap Subtype.val
  haveI : μ.IsOpenPosMeasure := Measure.IsOpenPosMeasure.comap volume isOpen_Ioi.isOpenEmbedding_subtypeVal
  haveI : IsFiniteMeasureOnCompacts μ :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
      isOpen_Ioi.isOpenEmbedding_subtypeVal.measurableEmbedding
  let f (r : Set.Ioi (0 : ℝ)) := (annulusBump ((r : ℝ)^2))^2
  have hcont : Continuous f :=
    (annulusBump.contDiff (n := 0)).continuous.comp (continuous_subtype_val.pow 2) |>.pow 2
  have hc : HasCompactSupport f := by
    have hK : IsCompact ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) ⁻¹' Set.Icc (1 / 2 : ℝ) 2) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc (by
        intro r hr
        exact ⟨⟨r, lt_of_lt_of_le (by norm_num) hr.1⟩, rfl⟩)
    refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ (isClosed_Icc.preimage continuous_subtype_val))
    intro r hr
    exact annulusBump_square_support r.property (fun h => hr (by simp [f, h]))
  let o : Set.Ioi (0 : ℝ) := ⟨1, by norm_num⟩
  have hfo : f o = 1 := by
    change (annulusBump ((1 : ℝ)^2))^2 = 1
    rw [one_pow, annulusBump.one_of_mem_closedBall]
    · norm_num
    · change dist (1 : ℝ) 1 ≤ 1 / 4
      norm_num
  have hp := hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) hc
    (fun r => sq_nonneg _) (show f o ≠ 0 by rw [hfo]; norm_num)
  unfold Measure.volumeIoiPow
  simp only [ENNReal.ofReal]
  have hmeas : Measurable (fun r : Set.Ioi (0 : ℝ) => Real.toNNReal ((r : ℝ)^2)) :=
    (continuous_subtype_val.pow 2).measurable.real_toNNReal
  rw [integral_withDensity_eq_integral_smul hmeas]
  have he : (fun r : Set.Ioi (0 : ℝ) => Real.toNNReal ((r : ℝ)^2) • radialWeight r) = f := by
    funext r
    have hr : 0 < (r : ℝ) := r.property
    rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _)]
    simp only [radialWeight, f, smul_eq_mul]
    field_simp [hr.ne']
  rw [he]
  exact hp

private lemma sphere_orthogonal {i j : ℕ} (hne : i ≠ j) (P Q : Poly)
    (hP : ∀ x : S2, sphereLaplacian (restrictSphere P) x =
      -((i : ℝ) * (i + 1)) * restrictSphere P x)
    (hQ : ∀ x : S2, sphereLaplacian (restrictSphere Q) x =
      -((j : ℝ) * (j + 1)) * restrictSphere Q x) :
    (∫ x : S2, restrictSphere P x * restrictSphere Q x ∂((volume : Measure E3).toSphere)) = 0 := by
  let f := (cutoff_mul_compact (radialExtend (restrictSphere P))).toSchwartzMap (cutoff_mul_smooth P)
  let g := (cutoff_mul_compact (radialExtend (restrictSphere Q))).toSchwartzMap (cutoff_mul_smooth Q)
  let H (y : E3) := f y * ambLap g y - ambLap f y * g y
  let k : ℝ := -((j : ℝ) * (j + 1)) - (-((i : ℝ) * (i + 1)))
  have hk : k ≠ 0 := sub_ne_zero.mpr (fun he => hne (degree_frequency_injective he).symm)
  have hfi (y : E3) : (Δ (f : E3 → ℝ)) y = ambLap f y := cutoff_ambient_Laplacian P y
  have hgi (y : E3) : (Δ (g : E3 → ℝ)) y = ambLap g y := cutoff_ambient_Laplacian Q y
  have hfint : Integrable (fun y => f y * ambLap g y) (volume : Measure E3) := by
    refine ((SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) f (Δ g)).integrable (μ := volume)).congr ?_
    filter_upwards with y
    rw [SchwartzMap.pairing_apply_apply]
    change f y * (Δ g) y = _
    rw [SchwartzMap.laplacian_apply, hgi]
  have hgint : Integrable (fun y => ambLap f y * g y) (volume : Measure E3) := by
    refine ((SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) (Δ f) g).integrable (μ := volume)).congr ?_
    filter_upwards with y
    rw [SchwartzMap.pairing_apply_apply]
    change (Δ f) y * g y = _
    rw [SchwartzMap.laplacian_apply, hfi]
  have hzero : (∫ y, H y ∂(volume : Measure E3)) = 0 := by
    unfold H
    rw [integral_sub hfint hgint]
    exact sub_eq_zero.mpr (cutoff_skew_integral P Q)
  let ψ : S2 × Set.Ioi (0 : ℝ) → ℝ :=
    fun p => (k * (restrictSphere P p.1 * restrictSphere Q p.1)) * radialWeight p.2
  have hp (x : S2) (r : Set.Ioi (0 : ℝ)) : H ((r : ℝ) • (x : E3)) = ψ (x, r) := by
    have hr : 0 < (r : ℝ) := r.property
    have hnorm : ‖(r : ℝ) • (x : E3)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, unit_norm_eq x, mul_one]
    have hy : (r : ℝ) • (x : E3) ≠ 0 := smul_ne_zero hr.ne' (unit_norm_ne x)
    change _ = (k * (restrictSphere P x * restrictSphere Q x)) * radialWeight r
    unfold H
    refine (lap_cutoff_difference P Q hy).trans ?_
    rw [lap_radial_scale P hr x, lap_radial_scale Q hr x, hP, hQ]
    rw [radial_homogeneous (restrictSphere P) r hr x, radial_homogeneous (restrictSphere Q) r hr x,
      radial_unit, radial_unit]
    unfold annulusCutoff radialWeight k
    rw [hnorm]
    ring
  let e := homeomorphUnitSphereProd E3
  have hcomp : ψ ∘ e = fun y : ({0}ᶜ : Set E3) => H y := by
    funext y
    obtain ⟨p, rfl⟩ := e.symm.surjective y
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply, e, homeomorphUnitSphereProd_symm_apply_coe]
    exact (hp p.1 p.2).symm
  let n := Module.finrank ℝ E3 - 1
  have hpol := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding e) ψ
  change (∫ y, (ψ ∘ e) y ∂((volume : Measure E3).comap Subtype.val)) =
    ∫ p, ψ p ∂(((volume : Measure E3).toSphere).prod (Measure.volumeIoiPow n)) at hpol
  rw [hcomp, integral_subtype_comap (measurableSet_singleton _).compl H,
    restrict_compl_singleton, hzero] at hpol
  have hsep : (∫ p, ψ p ∂(((volume : Measure E3).toSphere).prod (Measure.volumeIoiPow n))) =
      (k * (∫ x : S2, restrictSphere P x * restrictSphere Q x ∂((volume : Measure E3).toSphere))) *
      (∫ r, radialWeight r ∂(Measure.volumeIoiPow n)) := by
    calc
      _ = (∫ x : S2, k * (restrictSphere P x * restrictSphere Q x) ∂((volume : Measure E3).toSphere)) *
          (∫ r, radialWeight r ∂(Measure.volumeIoiPow n)) :=
        integral_prod_mul (fun x : S2 => k * (restrictSphere P x * restrictSphere Q x)) radialWeight
      _ = _ := by rw [integral_const_mul]
  have hn : n = 2 := by
    dsimp [n, E3]
    simp
  rw [hsep] at hpol
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hpol.symm).resolve_right
    (radialWeight_integral_pos n hn).ne')).resolve_left hk

end OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H4

open OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H4 in
theorem OMA.solution : OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1.H4 := by
  intro i j u v hij
  rintro ⟨P, rfl⟩ ⟨Q, rfl⟩ hP hQ
  exact sphere_orthogonal hij P Q hP hQ
