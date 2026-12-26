import OMAStatements.S_mo_315094

-- Credit: @pankajarm

namespace OMA.P_mo_315094

open OMA.S_mo_315094 Set
open scoped Manifold ContDiff

private noncomputable def basisVec {n : ℕ} (i : Fin n) : Space n :=
  EuclideanSpace.single i 1

private lemma inner_basis {n : ℕ} (v : Space n) (i : Fin n) :
    inner ℝ v (basisVec i) = v i := by
  simp [basisVec, EuclideanSpace.inner_single_right]

private lemma basis_inner {n : ℕ} (i : Fin n) (v : Space n) :
    inner ℝ (basisVec i) v = v i := by
  rw [real_inner_comm, inner_basis]

private lemma inner_basis_basis {n : ℕ} (i j : Fin n) :
    inner ℝ (basisVec i) (basisVec j) = if i = j then 1 else 0 := by
  rw [basis_inner]
  simp [basisVec]

abbrev Sphere := Metric.sphere (0 : Space 4) 1

private instance sphereDimension : Fact (Module.finrank ℝ (Space 4) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private def sphereInclusion : Sphere → Space 4 := Subtype.val

private noncomputable def pole : Sphere :=
  ⟨basisVec 0, by simp [basisVec]⟩

private lemma sphereEuler : EulerZero Sphere := by
  classical
  let cell : Fin 2 → Set Sphere := fun i => if i = 0 then {pole} else {pole}ᶜ
  refine ⟨2, fun i => if i = 0 then 0 else 3, cell, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · let : Unique (Space 0) := ⟨⟨0⟩, fun _ => PiLp.ext (fun i => Fin.elim0 i)⟩
      simpa [cell] using
        (show Nonempty (Space 0 ≃ₜ ({pole} : Set Sphere)) from
          ⟨Homeomorph.homeomorphOfUnique _ _⟩)
    · let e := stereographic' 3 pole
      let a : e.source ≃ₜ ({pole}ᶜ : Set Sphere) :=
        Homeomorph.setCongr (stereographic'_source (n := 3) pole)
      let b : e.target ≃ₜ (Set.univ : Set (Space 3)) :=
        Homeomorph.setCongr (stereographic'_target (n := 3) pole)
      simpa [cell] using
        (show Nonempty (Space 3 ≃ₜ ({pole}ᶜ : Set Sphere)) from
          ⟨(Homeomorph.Set.univ _).symm.trans
            (b.symm.trans (e.toHomeomorphSourceTarget.symm.trans a))⟩)
  · intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp_all [cell, Function.onFun]
  · ext p
    simp [Fin.exists_fin_two, cell, em]
  · intro i
    fin_cases i
    · convert (isClosed_singleton : IsClosed ({pole} : Set Sphere)) using 1
      ext p
      simp [cell]
    · convert (isClosed_univ : IsClosed (Set.univ : Set Sphere)) using 1
      ext p
      simp [Fin.exists_fin_two, cell, em]
  · norm_num [Fin.sum_univ_two]

private lemma sphereEmbedded : Embedded (n := 3) sphereInclusion :=
  ⟨Topology.IsEmbedding.subtypeVal, contMDiff_coe_sphere,
    fun p => injective_mvfderiv_subtypeVal_sphere p⟩

private lemma sphereRange (p : Sphere) :
    (Inclusion (n := 3) sphereInclusion p).range = (ℝ ∙ (p : Space 4))ᗮ :=
  range_mvfderiv_subtypeVal p

private noncomputable def meridian (j : Fin 4) (t : ℝ) : Space 4 :=
  Real.cos t • basisVec 0 + Real.sin t • basisVec j

private noncomputable def meridianVel (j : Fin 4) (t : ℝ) : Space 4 :=
  (-Real.sin t) • basisVec 0 + Real.cos t • basisVec j

private lemma meridian_sphere {j : Fin 4} (hj : j ≠ 0) (t : ℝ) :
    meridian j t ∈ Metric.sphere (0 : Space 4) 1 := by
  have h : ‖meridian j t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [meridian, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, inner_basis_basis, ite_true, if_neg hj, if_neg (Ne.symm hj),
      mul_zero, add_zero, zero_add, mul_one]
    nlinarith [Real.cos_sq_add_sin_sq t]
  rw [Metric.mem_sphere, dist_zero_right]
  nlinarith [norm_nonneg (meridian j t)]

private noncomputable def meridianSphere (j : Fin 4) (hj : j ≠ 0) (t : ℝ) : Sphere :=
  ⟨meridian j t, meridian_sphere hj t⟩

private lemma meridian_smooth (j : Fin 4) (hj : j ≠ 0) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (meridianSphere j hj) := by
  apply ContMDiff.codRestrict_sphere (n := 3) _ (meridian_sphere hj)
  exact (show ContDiff ℝ ∞ (meridian j) by unfold meridian; fun_prop).contMDiff

private lemma meridian_tangent (j : Fin 4) (hj : j ≠ 0) (t : ℝ) :
    inner ℝ (meridian j t) (meridianVel j t) = 0 := by
  simp only [meridian, meridianVel, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_basis_basis, ite_true, if_neg hj, if_neg (Ne.symm hj),
    mul_zero, add_zero, zero_add, mul_one]
  ring

private lemma meridian_vel_derivative (j : Fin 4) (t : ℝ) :
    HasDerivAt (meridianVel j) (-meridian j t) t := by
  unfold meridianVel meridian
  rw [neg_add, ← neg_smul, ← neg_smul]
  exact ((Real.hasDerivAt_sin t).neg.smul_const (basisVec (0 : Fin 4))).add
    ((Real.hasDerivAt_cos t).smul_const (basisVec j))

private lemma meridian_zero (j : Fin 4) (hj : j ≠ 0) :
    meridianSphere j hj 0 = pole := by
  apply Subtype.ext
  simp [meridianSphere, meridian, pole]

private lemma meridian_pi (j : Fin 4) (hj : j ≠ 0) :
    meridianSphere j hj Real.pi = -pole := by
  apply Subtype.ext
  simp [meridianSphere, meridian, pole, neg_smul]

private lemma meridian_derivative (X : Sphere → Space 4)
    (hx : SmoothField (n := 3) sphereInclusion X)
    (hp : Orthonormal (n := 3) sphereInclusion X)
    (j : Fin 4) (hj : j ≠ 0) (t : ℝ) :
    ∃ z : Space 4, HasDerivAt (X ∘ meridianSphere j hj) z t ∧
      ∀ w : Space 4, inner ℝ (meridian j t) w = 0 → inner ℝ z w = 0 := by
  have hc := (meridian_smooth j hj).mdifferentiableAt (x := t) (by simp)
  have hX := hx.1.mdifferentiableAt (x := meridianSphere j hj t) (by simp)
  let v : TangentSpace (𝓡 3) (meridianSphere j hj t) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (meridianSphere j hj) t (1 : ℝ)
  refine ⟨Inclusion X (meridianSphere j hj t) v, ?_, ?_⟩
  · let D : ℝ →L[ℝ] Space 4 :=
      (Inclusion (n := 3) X (meridianSphere j hj t)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (meridianSphere j hj) t)
    have hF : HasFDerivAt (X ∘ meridianSphere j hj) D t :=
      HasMFDerivAt.hasFDerivAt (E' := Space 4) (f' := D)
        (HasMFDerivAt.comp t hX.hasMFDerivAt hc.hasMFDerivAt)
    exact hF.hasDerivAt
  · intro w hw
    obtain ⟨u, hu⟩ : w ∈ (Inclusion (n := 3) sphereInclusion (meridianSphere j hj t)).range := by
      rw [sphereRange, Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hw
    rw [← hu]
    exact hp _ v u

/-- Two great semicircles give opposite relations for each tangent component at the poles. -/
private lemma noSphereField (X : Sphere → Space 4)
    (hx : SmoothField (n := 3) sphereInclusion X)
    (hp : Orthonormal (n := 3) sphereInclusion X) :
    X pole = 0 := by
  apply PiLp.ext
  intro i
  change X pole i = 0
  by_cases hi : i = 0
  · subst i
    have h := hx.2 pole
    rw [sphereRange, Submodule.mem_orthogonal_singleton_iff_inner_left] at h
    exact (inner_basis (X pole) 0).symm.trans h
  · let j : Fin 4 := if i = 1 then 2 else 1
    have hj : j ≠ 0 := by dsimp [j]; split <;> decide
    have hji : j ≠ i := by
      dsimp [j]
      split
      · rename_i h
        rw [h]
        decide
      · exact Ne.symm ‹i ≠ 1›
    let A := fun t => inner ℝ (X (meridianSphere i hi t)) (meridianVel i t)
    have hA (t : ℝ) : HasDerivAt A 0 t := by
      obtain ⟨z, hz, horth⟩ := meridian_derivative X hx hp i hi t
      have htan := hx.2 (meridianSphere i hi t)
      rw [sphereRange, Submodule.mem_orthogonal_singleton_iff_inner_left] at htan
      change inner ℝ (X (meridianSphere i hi t)) (meridian i t) = 0 at htan
      simpa [A, Function.comp_apply, horth _ (meridian_tangent i hi t), inner_neg_right,
        htan] using
        (HasDerivAt.inner ℝ hz (meridian_vel_derivative i t))
    have hAeq : A 0 = A Real.pi :=
      is_const_of_deriv_eq_zero (fun t => (hA t).differentiableAt) (fun t => (hA t).deriv) _ _
    simp [A, meridian_zero, meridian_pi, meridianVel, inner_neg_right, inner_basis,
      neg_smul] at hAeq
    let B := fun t => inner ℝ (X (meridianSphere j hj t)) (basisVec i)
    have hB (t : ℝ) : HasDerivAt B 0 t := by
      obtain ⟨z, hz, horth⟩ := meridian_derivative X hx hp j hj t
      have ho : inner ℝ (meridian j t) (basisVec i) = 0 := by
        simp [meridian, inner_add_left, real_inner_smul_left, inner_basis_basis,
          Ne.symm hi, hji]
      simpa [B, Function.comp_apply, horth _ ho] using
        (HasDerivAt.inner ℝ hz (hasDerivAt_const t (basisVec i)))
    have hBeq : B 0 = B Real.pi :=
      is_const_of_deriv_eq_zero (fun t => (hB t).differentiableAt) (fun t => (hB t).deriv) _ _
    simp [B, meridian_zero, meridian_pi, inner_basis] at hBeq
    linarith

theorem firstQuestionFalse : ¬ FirstQuestion := by
  intro H
  obtain ⟨X, hx, hp, hn⟩ := H 3 4 Sphere sphereInclusion sphereEmbedded sphereEuler
  exact hn pole (noSphereField X hx hp)


open MeasureTheory

/-- If two coefficients have equal cross derivatives on a rectangle, and the second
coefficient is periodic in the integration variable, the integral of the first is constant. -/
private lemma equal_integrals {B C D : ℝ → ℝ → ℝ} {a b T : ℝ}
    (hD : ContinuousOn D.uncurry (uIcc a b ×ˢ uIcc 0 T))
    (hB : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc 0 T,
      HasDerivAt (fun s => B s t) (D s t) s)
    (hC : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc 0 T,
      HasDerivAt (C s) (D s t) t)
    (hCa : ∀ s ∈ uIcc a b, C s T = C s 0)
    (hBa : IntervalIntegrable (B a) volume 0 T)
    (hBb : IntervalIntegrable (B b) volume 0 T) :
    (∫ t in 0..T, B b t) = ∫ t in 0..T, B a t := by
  have hswap := intervalIntegral_intervalIntegral_swap
    ((hD.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  have hc (s : ℝ) (hs : s ∈ uIcc a b) : (∫ t in 0..T, D s t) = 0 := by
    have hd : ContinuousOn (D s) (uIcc 0 T) :=
      hD.comp (f := fun t : ℝ => (s, t)) (by fun_prop) (fun _ ht => ⟨hs, ht⟩)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (hC s hs) hd.intervalIntegrable, hCa s hs,
      sub_self]
  have hb (t : ℝ) (ht : t ∈ uIcc 0 T) : (∫ s in a..b, D s t) = B b t - B a t := by
    have hd : ContinuousOn (fun s => D s t) (uIcc a b) :=
      hD.comp (f := fun s : ℝ => (s, t)) (by fun_prop) (fun _ hs => ⟨hs, ht⟩)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hB s hs t ht)
      hd.intervalIntegrable
  have hz : (∫ t in 0..T, B b t - B a t) = 0 := calc
    _ = ∫ t in 0..T, ∫ s in a..b, D s t :=
      intervalIntegral.integral_congr (fun t ht => (hb t ht).symm)
    _ = ∫ s in a..b, ∫ t in 0..T, D s t := hswap.symm
    _ = 0 := by
      rw [intervalIntegral.integral_congr hc]
      simp
  rw [intervalIntegral.integral_sub hBb hBa] at hz
  exact sub_eq_zero.mp hz

private lemma eq_at_zero {F : ℝ → ℝ} (hF : Continuous F) {c : ℝ}
    (h : ∀ r ∈ Ioc (0 : ℝ) 1, F r = c) : F 0 = c := by
  have hclosed : IsClosed {r | F r = c} := isClosed_eq hF continuous_const
  apply closure_minimal h hclosed
  rw [closure_Ioc zero_ne_one]
  exact ⟨le_rfl, zero_le_one⟩

private noncomputable def rot : Space 3 →L[ℝ] Space 3 :=
  (EuclideanSpace.proj 0).smulRight (basisVec 1) -
    (EuclideanSpace.proj 1).smulRight (basisVec 0) +
    (EuclideanSpace.proj 2).smulRight (basisVec 2)

private lemma rot_zero_coord (x : Space 3) : rot x 0 = -x 1 := by
  simp [rot, basisVec]

private lemma rot_one_coord (x : Space 3) : rot x 1 = x 0 := by
  simp [rot, basisVec]

private lemma rot_two_coord (x : Space 3) : rot x 2 = x 2 := by
  simp [rot, basisVec]

private lemma rot_inner (x y : Space 3) : inner ℝ (rot x) (rot y) = inner ℝ x y := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, rot_zero_coord, rot_one_coord, rot_two_coord]
  ring

private lemma flatInclusion (x : Space 3) :
    Inclusion (n := 3) (id : Space 3 → Space 3) x = ContinuousLinearMap.id ℝ (Space 3) := by
  unfold Inclusion
  rw [mfderiv_eq_fderiv]
  exact fderiv_id

private lemma flatInclusion_apply (p : Space 3) (v : TangentSpace (𝓡 3) p) :
    Inclusion (n := 3) (id : Space 3 → Space 3) p v = (show Space 3 from v) :=
  congrArg (fun L : Space 3 →L[ℝ] Space 3 => L (show Space 3 from v)) (flatInclusion p)

private lemma rotInclusion (x : Space 3) :
    Inclusion (n := 3) rot x = rot := by
  unfold Inclusion
  rw [mfderiv_eq_fderiv]
  exact rot.fderiv

private lemma rot_generalized : Generalized (n := 3) (id : Space 3 → Space 3) rot := by
  refine ⟨2, fun p => ⟨fun u => rot (show Space 3 from u), ?_, ?_, ?_⟩⟩
  · intro u
    exact ⟨rot (show Space 3 from u), by rw [flatInclusion]; rfl⟩
  · intro u v
    rw [rotInclusion]
    let w : Space 3 := u
    change inner ℝ (rot w - rot w) (Inclusion id p v) = 0
    simp
  · intro u v
    rw [flatInclusion]
    let x : Space 3 := u
    let y : Space 3 := v
    change inner ℝ x y + inner ℝ (rot x) (rot y) = 2 * inner ℝ x y
    rw [rot_inner]
    ring

private noncomputable def radial (t : ℝ) : Space 3 :=
  Real.cos t • basisVec 0 + Real.sin t • basisVec 1

private noncomputable def spin (t : ℝ) : Space 3 :=
  (-Real.sin t) • basisVec 0 + Real.cos t • basisVec 1

private noncomputable def circlePoint (r z t : ℝ) : Space 3 :=
  r • radial t + z • basisVec 2

private noncomputable def circleVel (r t : ℝ) : Space 3 := r • spin t

private lemma circle_zero_coord (r z t : ℝ) : circlePoint r z t 0 = r * Real.cos t := by
  simp [circlePoint, radial, basisVec]

private lemma circle_one_coord (r z t : ℝ) : circlePoint r z t 1 = r * Real.sin t := by
  simp [circlePoint, radial, basisVec]

private lemma circle_two_coord (r z t : ℝ) : circlePoint r z t 2 = z := by
  simp [circlePoint, radial, basisVec]

private lemma rot_circle (r z t : ℝ) :
    rot (circlePoint r z t) = circleVel r t + z • basisVec 2 := by
  apply PiLp.ext
  intro i
  change rot (circlePoint r z t) i = ((circleVel r t + z • basisVec 2 : Space 3)) i
  fin_cases i <;>
    simp [rot_zero_coord, rot_one_coord, rot_two_coord,
      circle_zero_coord, circle_one_coord, circle_two_coord, circleVel,
      spin, basisVec]

private lemma regular_circle {r z : ℝ} (h : r ≠ 0 ∨ z ≠ 0) (t : ℝ) :
    rot (circlePoint r z t) ≠ 0 := by
  intro hz
  have h0 := congrArg (fun v : Space 3 => v 0) hz
  have h1 := congrArg (fun v : Space 3 => v 1) hz
  have h2 := congrArg (fun v : Space 3 => v 2) hz
  simp [rot_zero_coord, rot_one_coord, rot_two_coord, circle_zero_coord,
    circle_one_coord, circle_two_coord] at h0 h1 h2
  rcases h with hr | hzz
  · have hsin := h0.resolve_left hr
    have hcos := h1.resolve_left hr
    have := Real.cos_sq_add_sin_sq t
    simp [hsin, hcos] at this
  · exact hzz h2

private lemma radial_deriv (t : ℝ) : HasDerivAt radial (spin t) t := by
  exact ((Real.hasDerivAt_cos t).smul_const (basisVec (0 : Fin 3))).add
    ((Real.hasDerivAt_sin t).smul_const (basisVec (1 : Fin 3)))

private lemma circlePoint_deriv_t (r z t : ℝ) :
    HasDerivAt (circlePoint r z) (circleVel r t) t := by
  unfold circlePoint circleVel
  exact ((radial_deriv t).const_smul r).add_const (z • basisVec 2)

private lemma circlePoint_deriv_r (r z t : ℝ) :
    HasDerivAt (fun r => circlePoint r z t) (radial t) r := by
  simpa [circlePoint] using
    ((hasDerivAt_id r).smul_const (radial t)).add_const (z • basisVec 2)

private lemma circlePoint_deriv_z (r z t : ℝ) :
    HasDerivAt (fun z => circlePoint r z t) (basisVec 2) z := by
  simpa [circlePoint] using
    ((hasDerivAt_id z).smul_const (basisVec 2)).const_add (r • radial t)

private lemma circleVel_deriv_r (r t : ℝ) :
    HasDerivAt (fun r => circleVel r t) (spin t) r := by
  simpa [circleVel] using (hasDerivAt_id r).smul_const (spin t)

private noncomputable def circIntegral (α : Space 3 → Space 3 →L[ℝ] ℝ) (r z : ℝ) : ℝ :=
  ∫ t in 0..(2 * Real.pi), α (circlePoint r z t) (circleVel r t)

private lemma covector_fderiv (α : Space 3 → Space 3 →L[ℝ] ℝ) (p : Space 3) :
    CovectorDerivative (n := 3) α p = fderiv ℝ α p := by
  exact mfderiv_eq_fderiv

private def regular : Set (Space 3) := {p | rot p ≠ 0}

private lemma open_regular : IsOpen regular :=
  isOpen_compl_singleton.preimage rot.continuous

private lemma radial_continuous : Continuous radial := by
  unfold radial
  fun_prop

private lemma spin_continuous : Continuous spin := by
  unfold spin
  fun_prop

private lemma point_continuous {P : Type} [TopologicalSpace P] {r z t : P → ℝ}
    (hr : Continuous r) (hz : Continuous z) (ht : Continuous t) :
    Continuous (fun p => circlePoint (r p) (z p) (t p)) :=
  (hr.smul (radial_continuous.comp ht)).add (hz.smul continuous_const)

private lemma vel_continuous {P : Type} [TopologicalSpace P] {r t : P → ℝ}
    (hr : Continuous r) (ht : Continuous t) :
    Continuous (fun p => circleVel (r p) (t p)) :=
  hr.smul (spin_continuous.comp ht)

private lemma oneForm_circle_cont {α : Space 3 → Space 3 →L[ℝ] ℝ} (ha : ContinuousOn α regular)
    {r z : ℝ} (h : r ≠ 0 ∨ z ≠ 0) :
    Continuous (fun t => α (circlePoint r z t) (circleVel r t)) := by
  have hc : Continuous (fun t => α (circlePoint r z t)) :=
    ha.comp_continuous (point_continuous continuous_const continuous_const continuous_id)
      (fun t => regular_circle h t)
  exact hc.clm_apply (vel_continuous continuous_const continuous_id)

private lemma circIntegral_cont_r {α : Space 3 → Space 3 →L[ℝ] ℝ}
    (ha : ContinuousOn α regular) {z : ℝ} (hz : z ≠ 0) :
    Continuous (fun r => circIntegral α r z) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun w : ℝ × ℝ => α (circlePoint w.1 z w.2) (circleVel w.1 w.2))
  have hc : Continuous (fun w : ℝ × ℝ => α (circlePoint w.1 z w.2)) :=
    ha.comp_continuous (point_continuous continuous_fst continuous_const continuous_snd)
      (fun w => regular_circle (Or.inr hz) w.2)
  exact hc.clm_apply (vel_continuous continuous_fst continuous_snd)

private lemma oneForm_hasFDerivAt {α : Space 3 → Space 3 →L[ℝ] ℝ}
    (ha : ContDiffOn ℝ ∞ α regular) {p : Space 3} (hp : p ∈ regular) :
    HasFDerivAt α (fderiv ℝ α p) p :=
  ((ha.differentiableOn (by simp) p hp).differentiableAt
    (open_regular.mem_nhds hp)).hasFDerivAt

private lemma form_along_derivative
    {α : Space 3 → Space 3 →L[ℝ] ℝ} {γ U : ℝ → Space 3} {x : ℝ}
    {γ' U' : Space 3} (hα : HasFDerivAt α (fderiv ℝ α (γ x)) (γ x))
    (hγ : HasDerivAt γ γ' x) (hU : HasDerivAt U U' x) :
    HasDerivAt (fun s => α (γ s) (U s))
      (fderiv ℝ α (γ x) γ' (U x) + α (γ x) U') x := by
  have hc : HasDerivAt (α ∘ γ) (fderiv ℝ α (γ x) γ') x :=
    HasFDerivAt.comp_hasDerivAt x hα hγ
  exact HasDerivAt.clm_apply hc hU

private lemma circle_endpoints (r z : ℝ) :
    circlePoint r z (2 * Real.pi) = circlePoint r z 0 := by
  simp [circlePoint, radial, Real.cos_two_pi, Real.sin_two_pi]

private lemma radial_endpoints : radial (2 * Real.pi) = radial 0 := by
  simp [radial, Real.cos_two_pi, Real.sin_two_pi]

set_option maxHeartbeats 350000 in
private lemma circle_integrals_z
    {α : Space 3 → Space 3 →L[ℝ] ℝ} (ha : ContDiffOn ℝ ∞ α regular)
    (hsym : ∀ p ∈ regular, ∀ v : Space 3,
      fderiv ℝ α p (rot p) v = fderiv ℝ α p v (rot p))
    {r a b : ℝ} (hr : r ≠ 0) :
    circIntegral α r b = circIntegral α r a := by
  let B := fun s t => α (circlePoint r s t) (circleVel r t)
  let C := fun s t => α (circlePoint r s t) (basisVec 2)
  let D := fun s t => fderiv ℝ α (circlePoint r s t) (basisVec 2) (circleVel r t)
  have hm (s t : ℝ) : circlePoint r s t ∈ regular := regular_circle (Or.inl hr) t
  have hdiff (s t : ℝ) : HasFDerivAt α (fderiv ℝ α (circlePoint r s t)) (circlePoint r s t) :=
    oneForm_hasFDerivAt ha (hm s t)
  refine equal_integrals (B := B) (C := C) (D := D) ?_ ?_ ?_ ?_
    ((oneForm_circle_cont ha.continuousOn (Or.inl hr)).intervalIntegrable _ _)
    ((oneForm_circle_cont ha.continuousOn (Or.inl hr)).intervalIntegrable _ _)
  · change ContinuousOn (fun w : ℝ × ℝ =>
      fderiv ℝ α (circlePoint r w.1 w.2) (basisVec 2) (circleVel r w.2)) _
    have hf : ContinuousOn (fderiv ℝ α) regular :=
      ha.continuousOn_fderiv_of_isOpen open_regular (by simp)
    have hg : ContinuousOn (fun w : ℝ × ℝ => fderiv ℝ α (circlePoint r w.1 w.2))
        (uIcc a b ×ˢ uIcc 0 (2 * Real.pi)) :=
      hf.comp (point_continuous continuous_const continuous_fst continuous_snd).continuousOn
        (fun w _ => hm w.1 w.2)
    have hl := hg.clm_apply (g := fun _ => basisVec 2) continuousOn_const
    exact hl.clm_apply (vel_continuous continuous_const continuous_snd).continuousOn
  · intro s _ t _
    simpa only [B, D, map_zero, add_zero] using
      form_along_derivative (γ := fun y => circlePoint r y t) (U := fun _ => circleVel r t)
        (x := s) (hdiff s t) (circlePoint_deriv_z r s t) (hasDerivAt_const s (circleVel r t))
  · intro s _ t _
    have hs := hsym _ (hm s t) (basisVec 2)
    rw [rot_circle] at hs
    simp only [map_add, add_apply, map_smul,
      smul_apply, smul_eq_mul] at hs
    have heq : fderiv ℝ α (circlePoint r s t) (circleVel r t) (basisVec 2) = D s t := by
      dsimp [D]
      exact add_right_cancel hs
    simpa only [C, heq, map_zero, add_zero] using
      form_along_derivative (γ := circlePoint r s) (U := fun _ => basisVec 2)
        (x := t) (hdiff s t) (circlePoint_deriv_t r s t) (hasDerivAt_const t (basisVec 2))
  · intro s _
    simp [C, circle_endpoints]

set_option maxHeartbeats 350000 in
private lemma circle_integrals_r
    {α : Space 3 → Space 3 →L[ℝ] ℝ} (ha : ContDiffOn ℝ ∞ α regular)
    (hsym : ∀ p ∈ regular, ∀ v : Space 3,
      fderiv ℝ α p (rot p) v = fderiv ℝ α p v (rot p))
    {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) :
    circIntegral α b 0 = circIntegral α a 0 := by
  let B := fun s t => α (circlePoint s 0 t) (circleVel s t)
  let C := fun s t => α (circlePoint s 0 t) (radial t)
  let D := fun s t =>
    fderiv ℝ α (circlePoint s 0 t) (radial t) (circleVel s t) +
      α (circlePoint s 0 t) (spin t)
  have hp (s : ℝ) (hs : s ∈ uIcc a b) : 0 < s := by
    rw [uIcc_of_le hab] at hs
    exact ha0.trans_le hs.1
  have hm (s : ℝ) (hs : s ∈ uIcc a b) (t : ℝ) : circlePoint s 0 t ∈ regular :=
    regular_circle (Or.inl (hp s hs).ne') t
  have hdiff (s : ℝ) (hs : s ∈ uIcc a b) (t : ℝ) :
      HasFDerivAt α (fderiv ℝ α (circlePoint s 0 t)) (circlePoint s 0 t) :=
    oneForm_hasFDerivAt ha (hm s hs t)
  refine equal_integrals (B := B) (C := C) (D := D) ?_ ?_ ?_ ?_
    ((oneForm_circle_cont ha.continuousOn (Or.inl ha0.ne')).intervalIntegrable _ _)
    ((oneForm_circle_cont ha.continuousOn (Or.inl (ha0.trans_le hab).ne')).intervalIntegrable _ _)
  · change ContinuousOn (fun w : ℝ × ℝ =>
      fderiv ℝ α (circlePoint w.1 0 w.2) (radial w.2) (circleVel w.1 w.2) +
        α (circlePoint w.1 0 w.2) (spin w.2)) _
    have hpcont : Continuous (fun w : ℝ × ℝ => circlePoint w.1 0 w.2) :=
      point_continuous continuous_fst continuous_const continuous_snd
    have hc : ContinuousOn (fun w : ℝ × ℝ => α (circlePoint w.1 0 w.2))
        (uIcc a b ×ˢ uIcc 0 (2 * Real.pi)) :=
      ha.continuousOn.comp hpcont.continuousOn (fun w hw => hm w.1 hw.1 w.2)
    have hf : ContinuousOn (fderiv ℝ α) regular :=
      ha.continuousOn_fderiv_of_isOpen open_regular (by simp)
    have hg : ContinuousOn (fun w : ℝ × ℝ => fderiv ℝ α (circlePoint w.1 0 w.2))
        (uIcc a b ×ˢ uIcc 0 (2 * Real.pi)) :=
      hf.comp hpcont.continuousOn (fun w hw => hm w.1 hw.1 w.2)
    have hl := hg.clm_apply (radial_continuous.comp continuous_snd).continuousOn
    exact (hl.clm_apply (vel_continuous continuous_fst continuous_snd).continuousOn).add
      (hc.clm_apply (spin_continuous.comp continuous_snd).continuousOn)
  · intro s hs t _
    exact form_along_derivative (γ := fun y => circlePoint y 0 t) (U := fun y => circleVel y t)
      (x := s) (hdiff s hs t) (circlePoint_deriv_r s 0 t) (circleVel_deriv_r s t)
  · intro s hs t _
    have heq := hsym _ (hm s hs t) (radial t)
    rw [rot_circle, zero_smul, add_zero] at heq
    simpa only [C, D, heq] using
      form_along_derivative (γ := circlePoint s 0) (U := radial)
        (x := t) (hdiff s hs t) (circlePoint_deriv_t s 0 t) (radial_deriv t)
  · intro s _
    simp [C, circle_endpoints, radial_endpoints]

/-- The integrals on concentric circles in the equatorial plane are all equal. Moving the
circles up to height one lets them shrink to a regular point, so the common integral is zero. -/
private theorem noGeodesibleRotation :
    ¬ Geodesible (n := 3) (id : Space 3 → Space 3) rot := by
  rintro ⟨α, hα, hpos, hclosed⟩
  have ha : ContDiffOn ℝ ∞ α regular := hα.contDiffOn
  have hsym (p : Space 3) (hp : p ∈ regular) (v : Space 3) :
      fderiv ℝ α p (rot p) v = fderiv ℝ α p v (rot p) := by
    let u' : TangentSpace (𝓡 3) p := rot p
    let v' : TangentSpace (𝓡 3) p := v
    have h := hclosed p hp u' v' (flatInclusion_apply p u')
    have hv' : Inclusion (n := 3) (id : Space 3 → Space 3) p v' = v :=
      flatInclusion_apply p v'
    rw [hv', covector_fderiv] at h
    exact h
  have hv (r : ℝ) (hr : r ≠ 0) : circIntegral α r 0 = circIntegral α r 1 :=
    (circle_integrals_z ha hsym hr).symm
  have hh : circIntegral α 0 1 = circIntegral α 1 0 := by
    apply eq_at_zero (circIntegral_cont_r ha.continuousOn one_ne_zero)
    intro r hr
    rw [← hv r hr.1.ne']
    exact (circle_integrals_r ha hsym hr.1 hr.2).symm
  have hnontrivial : 0 < circIntegral α 1 0 := by
    have hpoint (t : ℝ) : 0 < α (circlePoint 1 0 t) (circleVel 1 t) := by
      have h := hpos (circlePoint 1 0 t) (regular_circle (Or.inl one_ne_zero) t)
      rwa [rot_circle, zero_smul, add_zero] at h
    exact intervalIntegral.integral_pos (by positivity)
      (oneForm_circle_cont ha.continuousOn (Or.inl one_ne_zero)).continuousOn
      (fun t _ => (hpoint t).le) ⟨0, ⟨le_rfl, by positivity⟩, hpoint 0⟩
  have hzero : circIntegral α 0 1 = 0 := by
    simp [circIntegral, circleVel]
  linarith

theorem secondQuestionFalse : ¬ SecondQuestion := by
  intro H
  apply noGeodesibleRotation
  have he : Embedded (n := 3) (id : Space 3 → Space 3) :=
    ⟨Topology.IsEmbedding.id, contMDiff_id, fun x => by rw [flatInclusion]; exact fun _ _ h => h⟩
  have hs : SmoothField (n := 3) (id : Space 3 → Space 3) rot :=
    ⟨rot.contDiff.contMDiff, fun x => ⟨rot x, by rw [flatInclusion]; rfl⟩⟩
  exact H 3 3 (Space 3) id rot he hs rot_generalized

theorem ordinarySecondQuestionTrue : OrdinarySecondQuestion := by
  intro n k M _ _ _ f X _ hs hp
  let L : Space k →L[ℝ] (Space k →L[ℝ] ℝ) := innerSL ℝ
  let α : M → (Space k →L[ℝ] ℝ) := L ∘ X
  have hL : ContMDiff 𝓘(ℝ, Space k) 𝓘(ℝ, Space k →L[ℝ] ℝ) ∞ L :=
    L.contDiff.contMDiff
  refine ⟨α, (hL.comp hs.1).contMDiffOn, ?_, ?_⟩
  · intro p hpX
    exact real_inner_self_pos.mpr hpX
  · intro p _ u v hu
    have derivEq (w : TangentSpace (𝓡 n) p) :
        CovectorDerivative (n := n) α p w = L (Inclusion (n := n) X p w) := by
      have hLd : HasMFDerivAt 𝓘(ℝ, Space k) 𝓘(ℝ, Space k →L[ℝ] ℝ) L (X p) L :=
        L.hasFDerivAt.hasMFDerivAt
      have hXd := (hs.1.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
      exact congrArg (fun A : TangentSpace (𝓡 n) p →L[ℝ] (Space k →L[ℝ] ℝ) => A w)
        (hLd.comp p hXd).mfderiv
    rw [derivEq, derivEq, ← hu]
    exact (hp p u v).trans (hp p v u).symm

end OMA.P_mo_315094

theorem OMA.solution : type_of% @OMA.S_mo_315094.main :=
  ⟨OMA.P_mo_315094.firstQuestionFalse, OMA.P_mo_315094.ordinarySecondQuestionTrue,
    OMA.P_mo_315094.secondQuestionFalse⟩
