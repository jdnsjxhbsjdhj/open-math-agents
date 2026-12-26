import OMAStatements.S_mo_251563

open OMA.S_mo_251563
open Set Filter Topology Metric Function
open scoped Matrix

namespace OMA.P_mo_251563

noncomputable section

abbrev X := Space 5
abbrev G := Multiplicative ℂ

def point {R : Type} (a b u y z : R) : Fin 5 → R := ![a, b, u, y, z]

/-- The additive action of Deveney and Finston on complex affine five-space. -/
def flow (t : ℂ) (x : X) : X :=
  let a := x 0
  let b := x 1
  let y := x 3
  point a b (x 2 + t * a) (y + t * b)
    (x 4 + t + t * a * (y ^ 2 + y * (t * b) + (t * b) ^ 2 / 3))

lemma flow_zero (x : X) : flow 0 x = x := by
  ext i
  fin_cases i <;> simp [flow, point]

lemma flow_add (s t : ℂ) (x : X) : flow (s + t) x = flow s (flow t x) := by
  ext i
  fin_cases i <;> simp [flow, point] <;> ring

instance dfAction : MulAction G X where
  smul g := flow g.toAdd
  one_smul := flow_zero
  mul_smul s t := flow_add s.toAdd t.toAdd

local instance (priority := 2000) : SMul G X := dfAction.toSMul

/-- A polynomial recovering the flow parameter from two points on one orbit. -/
def parameter (x y : X) : ℂ :=
  y 4 - x 4 - (y 2 - x 2) *
    ((x 3) ^ 2 + x 3 * (y 3 - x 3) + (y 3 - x 3) ^ 2 / 3)

lemma parameter_flow (x : X) (t : ℂ) : parameter x (flow t x) = t := by
  simp [parameter, flow, point]
  ring

lemma differentiable_flow : Differentiable ℂ (fun p : ℂ × X => flow p.1 p.2) := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i <;> simp [flow, point] <;> fun_prop

lemma continuous_parameter : Continuous (fun p : X × X => parameter p.1 p.2) := by
  unfold parameter
  fun_prop

def matrix (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, t; 0, 1]

lemma matrix_det (t : ℂ) : (matrix t).det = 1 := by
  simp [matrix, Matrix.det_fin_two]

def representation : G →* Matrix.GeneralLinearGroup (Fin 2) ℂ where
  toFun g := Matrix.GeneralLinearGroup.mkOfDetNeZero (matrix g.toAdd) (by simp [matrix_det])
  map_one' := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrix]
  map_mul' s t := by
    apply Units.ext
    change matrix (s.toAdd + t.toAdd) = matrix s.toAdd * matrix t.toAdd
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrix, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

def presentation : UnipotentPresentation G 2 where
  rep := representation
  faithful := by
    intro s t h
    have hh := congrArg (fun A : Matrix.GeneralLinearGroup (Fin 2) ℂ => entries A (0, 1)) h
    change s.toAdd = t.toAdd at hh
    exact hh
  diagonal g i := by fin_cases i <;> rfl
  triangular g i j h := by
    fin_cases i <;> fin_cases j <;> simp_all
    rfl
  equations := {MvPolynomial.X (0, 0) - 1, MvPolynomial.X (1, 1) - 1, MvPolynomial.X (1, 0)}
  range_eq A := by
    simp only [mem_range, mem_insert_iff, mem_singleton_iff, or_imp, forall_and,
      forall_eq, map_sub, map_one, MvPolynomial.eval_X, sub_eq_zero]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h₀, h₁, h₂⟩
      refine ⟨Multiplicative.ofAdd (entries A (0, 1)), Units.ext ?_⟩
      ext i j
      fin_cases i <;> fin_cases j
      · exact h₀.symm
      · rfl
      · exact h₂.symm
      · exact h₁.symm

lemma polynomial_action : IsPolynomialAction (n := 5) presentation := by
  let P := MvPolynomial (MatrixVars 2 ⊕ Fin 5) ℂ
  let t : P := MvPolynomial.X (.inl (0, 1))
  let v (i : Fin 5) : P := MvPolynomial.X (.inr i)
  let p : Fin 5 → P :=
    point (v 0) (v 1) (v 2 + t * v 0) (v 3 + t * v 1)
      (v 4 + t + t * v 0 * (v 3 ^ 2 + v 3 * (t * v 1) + (t * v 1) ^ 2 * MvPolynomial.C (1 / 3)))
  intro i
  refine ⟨p i, ?_⟩
  intro g x
  change flow g.toAdd x i = _
  fin_cases i <;> simp [p, v, t, flow, point, div_eq_mul_inv, MvPolynomial.eval_C,
    show ∀ g : G, entries (presentation.rep g) (0, 1) = g.toAdd from fun _ => rfl]

lemma orbit_special (c v : ℂ) (hc : c ≠ 0) (hv : v ≠ 0) :
    flow (-(3 / c) / (c * v)) (point (-(c ^ 2) / 3) (c * v) 0 (3 / c) 0) =
      point (-(c ^ 2) / 3) (c * v) v⁻¹ 0 0 := by
  ext i
  fin_cases i <;> simp [flow, point] <;> field_simp <;> ring

lemma differentiable_eval {k : ℕ} (f : MvPolynomial (Fin k) ℂ) (x : ℂ → Space k)
    (hx : Differentiable ℂ x) : Differentiable ℂ (fun w => MvPolynomial.eval (x w) f) := by
  intro w
  have H (j : Fin k) : AnalyticAt ℂ (fun z => x z j) w :=
    (differentiable_pi.mp hx j).analyticAt w
  exact (AnalyticAt.aeval_mvPolynomial H f).differentiableAt

lemma differentiable_point (a b u y z : ℂ → ℂ)
    (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) (hu : Differentiable ℂ u)
    (hy : Differentiable ℂ y) (hz : Differentiable ℂ z) :
    Differentiable ℂ (fun v => point (a v) (b v) (u v) (y v) (z v)) := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i <;> first | exact ha | exact hb | exact hu | exact hy | exact hz

/-- On the punctured disk, invariance identifies two evaluations. One is entire in
the disk variable, and the other is uniformly bounded on the boundary. The
maximum modulus principle passes this bound to the interior. Taking the limit
in the parameter gives a bounded entire function on the test line. -/
lemma invariants_equal (f : MvPolynomial (Fin 5) ℂ)
    (hf : ∀ (t : ℂ) (x : X), MvPolynomial.eval (flow t x) f = MvPolynomial.eval x f) :
    MvPolynomial.eval (point 0 0 0 0 0) f = MvPolynomial.eval (point 0 0 1 0 0) f := by
  let F := fun x : X => MvPolynomial.eval x f
  let L := fun c v : ℂ => F (point (-(c ^ 2) / 3) (c * v) 0 (3 / c) 0)
  let R := fun c v : ℂ => F (point (-(c ^ 2) / 3) (c * v) v⁻¹ 0 0)
  let J := fun u : ℂ => F (point 0 0 u 0 0)
  have hLR : ∀ c v : ℂ, c ≠ 0 → v ≠ 0 → L c v = R c v := by
    intro c v hc hv
    have h := hf (-(3 / c) / (c * v))
      (point (-(c ^ 2) / 3) (c * v) 0 (3 / c) 0)
    rw [orbit_special c v hc hv] at h
    exact h.symm
  have hF : Continuous F := MvPolynomial.continuous_eval _
  have hcmp : IsCompact (F '' closedBall (0 : X) 1) :=
    (isCompact_closedBall (0 : X) (1 : ℝ)).image hF
  have hbounded : Bornology.IsBounded (F '' closedBall (0 : X) 1) := hcmp.isBounded
  obtain ⟨M, hM⟩ := Bornology.IsBounded.exists_norm_le hbounded
  have hbound : ∀ a b u : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖u‖ ≤ 1 →
      ‖F (point a b u 0 0)‖ ≤ M := by
    intro a b u ha hb hu
    refine hM (F (point a b u 0 0)) ⟨point a b u 0 0, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro i
    fin_cases i <;> simp [point, ha, hb, hu]
  have hL (c : ℂ) : Differentiable ℂ (L c) := by
    apply differentiable_eval
    exact differentiable_point _ _ _ _ _ (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop)
  have hmax (c : ℂ) (hc : c ≠ 0) (hn : ‖c‖ ≤ 1) (v : ℂ) (hv : ‖v‖ ≤ 1) :
      ‖L c v‖ ≤ M := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := ball (0 : ℂ) 1) isBounded_ball (hL c).diffContOnCl
    · intro w hw
      rw [frontier_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0), mem_sphere_zero_iff_norm] at hw
      have hw0 : w ≠ 0 := by intro h; simp [h] at hw
      rw [hLR c w hc hw0]
      apply hbound
      · rw [norm_div, norm_neg, norm_pow, show ‖(3 : ℂ)‖ = 3 by simp]
        nlinarith [norm_nonneg c, mul_nonneg (norm_nonneg c) (sub_nonneg.mpr hn)]
      · simpa [norm_mul, hw] using hn
      · simp [norm_inv, hw]
    · simpa [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0), mem_closedBall_zero_iff] using hv
  have hJ : Differentiable ℂ J :=
    differentiable_eval _ _ (differentiable_point _ _ _ _ _
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  have hlarge (u : ℂ) (hu : 1 ≤ ‖u‖) : ‖J u‖ ≤ M := by
    have hu0 : u ≠ 0 := by intro h; norm_num [h] at hu
    let v := u⁻¹
    have hv : v ≠ 0 := inv_ne_zero hu0
    have hvn : ‖v‖ ≤ 1 := by simpa [v, norm_inv] using inv_le_one_of_one_le₀ hu
    have hRc : Continuous (fun c => R c v) := by
      apply hF.comp
      apply continuous_pi
      intro i
      fin_cases i <;> simp [point] <;> fun_prop
    have hlim : Tendsto (fun c => ‖R c v‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖R 0 v‖) :=
      hRc.norm.continuousAt.continuousWithinAt
    have he : ∀ᶠ c in 𝓝[≠] (0 : ℂ), ‖R c v‖ ≤ M := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1))] with c hc hc'
      have hc0 : c ≠ 0 := hc
      rw [← hLR c v hc0 hv]
      exact hmax c hc0 (by simpa using hc') v hvn
    simpa [J, R, v] using le_of_tendsto hlim he
  have hJb : Bornology.IsBounded (range J) := by
    refine (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : ℂ) M)).subset ?_
    rintro _ ⟨u, rfl⟩
    rw [mem_closedBall_zero_iff]
    by_cases hu : ‖u‖ ≤ 1
    · exact hbound 0 0 u (by simp) (by simp) hu
    · exact hlarge u (le_of_lt (lt_of_not_ge hu))
  exact hJ.apply_eq_apply_of_bounded hJb 0 1

instance continuousAction : ContinuousConstSMul G X where
  continuous_const_smul g :=
    (differentiable_flow.comp (Differentiable.prodMk (differentiable_const g.toAdd) differentiable_id)).continuous

abbrev Y := Quotient (MulAction.orbitRel G X)

def project : X → Y := Quotient.mk _

lemma project_open : IsOpenQuotientMap project := MulAction.isOpenQuotientMap_quotientMk

lemma project_eq (x y : X) : project x = project y ↔ ∃ t : ℂ, flow t x = y := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Quotient.exact h.symm
    exact ⟨g.toAdd, hg⟩
  · rintro ⟨t, ht⟩
    exact (Quotient.sound (s := MulAction.orbitRel G X) ⟨Multiplicative.ofAdd t, ht⟩).symm

lemma project_flow (t : ℂ) (x : X) : project (flow t x) = project x :=
  ((project_eq x _).2 ⟨t, rfl⟩).symm

lemma quotient_t2 : T2Space Y := by
  apply (t2Space_iff_of_isOpenQuotientMap project_open).2
  have he : {q : X × X | project q.1 = project q.2} =
      {q : X × X | flow (parameter q.1 q.2) q.1 = q.2} := by
    ext q
    change project q.1 = project q.2 ↔ flow (parameter q.1 q.2) q.1 = q.2
    rw [project_eq]
    constructor
    · rintro ⟨t, ht⟩
      rw [← ht, parameter_flow]
    · intro h
      exact ⟨_, h⟩
  rw [he]
  exact isClosed_eq (differentiable_flow.continuous.comp
    (continuous_parameter.prodMk continuous_fst)) continuous_snd

abbrev Base := Space 4
abbrev Box := ℂ × Base

def sectionAt (i : Fin 5) (k : ℂ) (v : Base) : X := i.insertNth k v

def strip (i : Fin 5) (x : X) : Base := i.removeNth x

lemma strip_section (i : Fin 5) (k : ℂ) (v : Base) : strip i (sectionAt i k v) = v :=
  Fin.removeNth_insertNth (α := fun _ => ℂ) i k v

lemma section_strip (i : Fin 5) (x : X) : sectionAt i (x i) (strip i x) = x :=
  (Fin.insertNth_eq_iff).mpr ⟨rfl, rfl⟩

def insertLinear (i : Fin 5) : Base →L[ℂ] X :=
  ContinuousLinearMap.pi (i.insertNth (0 : Base →L[ℂ] ℂ)
    (fun j : Fin 4 => ContinuousLinearMap.proj j))

lemma insertLinear_apply (i : Fin 5) (v : Base) :
    insertLinear i v = sectionAt i 0 v := by
  funext j
  refine i.succAboveCases ?_ (fun h => ?_) j <;> simp [insertLinear, sectionAt]

lemma section_translation (i : Fin 5) (k : ℂ) (v : Base) :
    sectionAt i k v = insertLinear i v + sectionAt i k 0 := by
  rw [insertLinear_apply]
  funext j
  refine i.succAboveCases ?_ (fun h => ?_) j <;> simp [sectionAt]

lemma differentiable_section (i : Fin 5) (k : ℂ) : Differentiable ℂ (sectionAt i k) := by
  have h : sectionAt i k = fun v => insertLinear i v + sectionAt i k 0 :=
    funext (section_translation i k)
  rw [h]
  exact (insertLinear i).differentiable.add_const _

def step (p : ℂ × X) : X :=
  let t := p.1
  let x := p.2
  point 0 0 (x 0) (x 1)
    (1 + x 0 * (x 3 ^ 2 + x 3 * (t * x 1) + (t * x 1) ^ 2 / 3))

lemma flow_step (t : ℂ) (x : X) : flow t x = x + t • step (t, x) := by
  ext j
  fin_cases j <;> simp [flow, step, point]
  ring

def velocity (x : X) : X := step (0, x)

lemma differentiable_step : Differentiable ℂ step := by
  apply differentiable_pi.mpr
  intro j
  fin_cases j <;> simp [step, point] <;> fun_prop

lemma velocity_ne (x : X) : ∃ i : Fin 5, velocity x i ≠ 0 := by
  by_cases ha : x 0 = 0
  · exact ⟨4, by simp [velocity, step, point, ha]⟩
  · exact ⟨2, ha⟩

lemma continuous_velocity : Continuous velocity :=
  (differentiable_step.comp (Differentiable.prodMk (differentiable_const (0 : ℂ)) differentiable_id)).continuous

def boxMap (i : Fin 5) (k : ℂ) (p : Box) : X := flow p.1 (sectionAt i k p.2)

def boxLinear (i : Fin 5) (x : X) : Box →L[ℂ] X :=
  (insertLinear i).comp (ContinuousLinearMap.snd ℂ ℂ Base) +
    (ContinuousLinearMap.fst ℂ ℂ Base).smulRight (velocity x)

lemma boxLinear_apply (i : Fin 5) (x : X) (p : Box) :
    boxLinear i x p = sectionAt i 0 p.2 + p.1 • velocity x := by
  simp [boxLinear, insertLinear_apply]

lemma boxLinear_bijective (i : Fin 5) (x : X) (h : velocity x i ≠ 0) :
    Function.Bijective (boxLinear i x) := by
  have eq_eval (p : Box) : boxLinear i x p i = p.1 * velocity x i := by
    simp [boxLinear_apply, sectionAt]
  constructor
  · intro p q hpq
    have hf : p.1 = q.1 := mul_right_cancel₀ h (by simpa only [eq_eval] using congrFun hpq i)
    rw [boxLinear_apply, boxLinear_apply, hf, add_right_cancel_iff] at hpq
    exact Prod.ext hf (by simpa only [strip_section] using congrArg (strip i) hpq)
  · intro y
    let t := y i / velocity x i
    let w := y - t • velocity x
    have hw : w i = 0 := by
      change y i - t * velocity x i = 0
      rw [sub_eq_zero, div_mul_cancel₀ _ h]
    refine ⟨(t, strip i w), ?_⟩
    rw [boxLinear_apply, ← hw, section_strip]
    exact sub_add_cancel _ _

lemma box_derivative (i : Fin 5) (k : ℂ) (v : Base) :
    HasFDerivAt (boxMap i k) (boxLinear i (sectionAt i k v)) ((0, v) : Box) := by
  let P := fun p : Box => sectionAt i k p.2
  let B := fun p : Box => step (p.1, P p)
  have HP : HasFDerivAt P ((insertLinear i).comp (ContinuousLinearMap.snd ℂ ℂ Base))
      ((0, v) : Box) := by
    have hP : P = fun p : Box =>
        ((insertLinear i).comp (ContinuousLinearMap.snd ℂ ℂ Base)) p + sectionAt i k 0 :=
      funext fun p => section_translation i k p.2
    rw [hP]
    exact (ContinuousLinearMap.hasFDerivAt _).add_const _
  have HB : Differentiable ℂ B :=
    differentiable_step.comp (Differentiable.prodMk differentiable_fst
      ((differentiable_section i k).comp differentiable_snd))
  have ht : HasFDerivAt (fun p : Box => p.1) (ContinuousLinearMap.fst ℂ ℂ Base) (0, v) :=
    (ContinuousLinearMap.fst ℂ ℂ Base).hasFDerivAt
  have hs := HP.add (ht.smul (HB (0, v)).hasFDerivAt)
  have hfun : boxMap i k = fun p : Box => P p + p.1 • B p :=
    funext fun p => flow_step _ _
  rw [hfun]
  simpa [boxLinear, velocity, B, P] using hs

lemma box_analytic (i : Fin 5) (k : ℂ) (p : Box) :
    AnalyticAt ℂ (boxMap i k) p := by
  have hs (j : Fin 5) : AnalyticAt ℂ (fun q : Box => sectionAt i k q.2 j) p := by
    rw [show (fun q : Box => sectionAt i k q.2 j) = fun q : Box =>
      ((ContinuousLinearMap.proj j).comp ((insertLinear i).comp
        (ContinuousLinearMap.snd ℂ ℂ Base))) q + sectionAt i k 0 j by
      funext q
      exact congrFun (section_translation i k q.2) j]
    exact (ContinuousLinearMap.analyticAt _ p).add analyticAt_const
  have ht : AnalyticAt ℂ (fun q : Box => q.1) p :=
    (ContinuousLinearMap.fst ℂ ℂ Base).analyticAt p
  apply analyticAt_pi_iff.mpr
  intro j
  fin_cases j <;> simp [boxMap, flow, point] <;> fun_prop

lemma local_box (i : Fin 5) (k : ℂ) (v : Base) (h : velocity (sectionAt i k v) i ≠ 0) :
    ∃ e : OpenPartialHomeomorph Box X, (e : Box → X) = boxMap i k ∧
      (0, v) ∈ e.source ∧ DifferentiableAt ℂ e.symm (sectionAt i k v) := by
  let L := boxLinear i (sectionAt i k v)
  let D : Box ≃L[ℂ] X :=
    (LinearEquiv.ofBijective L.toLinearMap (boxLinear_bijective i _ h)).toContinuousLinearEquiv
  have HD : HasFDerivAt (boxMap i k) (D : Box →L[ℂ] X) (0, v) := box_derivative i k v
  have HS : HasStrictFDerivAt (boxMap i k) (D : Box →L[ℂ] X) (0, v) :=
    HD.fderiv ▸ (box_analytic i k (0, v)).hasStrictFDerivAt
  refine ⟨HS.toOpenPartialHomeomorph _, rfl, HS.mem_toOpenPartialHomeomorph_source, ?_⟩
  have he := HS.to_localInverse.differentiableAt
  simpa only [HasStrictFDerivAt.localInverse_def, boxMap, flow_zero] using he

lemma section_orbit_image_open (i : Fin 5) (k : ℂ) (W : Set Base) (hW : IsOpen W)
    (hvel : ∀ v ∈ W, velocity (sectionAt i k v) i ≠ 0) :
    IsOpen ((project ∘ sectionAt i k) '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨e, he, hsource, _⟩ := local_box i k v (hvel v hv)
  let S : Set Box := e.source ∩ Prod.snd ⁻¹' W
  have hs : IsOpen S := e.open_source.inter (hW.preimage continuous_snd)
  have him := e.isOpen_image_of_subset_source hs inter_subset_left
  have hopen := project_open.isOpenMap _ him
  refine mem_of_superset (hopen.mem_nhds ?_) ?_
  · refine ⟨e (0, v), ⟨(0, v), ⟨hsource, hv⟩, rfl⟩, ?_⟩
    simp [he, boxMap, flow_zero]
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p.2, hp.2, by simp [he, boxMap, project_flow]⟩

structure SliceChart where
  chart : OpenPartialHomeomorph Y Base
  lift : Base → X
  lift_diff : Differentiable ℂ lift
  lift_inv : (chart.symm : Base → Y) = project ∘ lift
  proj_diff : ∀ x : X, project x ∈ chart.source →
    DifferentiableAt ℂ (chart ∘ project) x

/-- Local transversals give quotient charts. Recovering the time between any two
nearby points on one orbit lets us shrink a transversal to meet each orbit
at most once. -/
lemma exists_chart (x : X) : ∃ c : SliceChart, project x ∈ c.chart.source := by
  obtain ⟨i, hi⟩ := velocity_ne x
  let k := x i
  let v := strip i x
  let S := sectionAt i k
  have hSv : S v = x := section_strip i x
  have hv : velocity (S v) i ≠ 0 := by rwa [hSv]
  obtain ⟨e, he, hes, _⟩ := local_box i k v hv
  obtain ⟨U, V, hU, hU0, hV, hVv, hUV⟩ :=
    mem_nhds_prod_iff'.mp (e.open_source.mem_nhds hes)
  let T : Base × Base → ℂ := fun p => parameter (S p.1) (S p.2)
  have hT : Continuous T := continuous_parameter.comp
    (((differentiable_section i k).continuous.comp continuous_fst).prodMk
      ((differentiable_section i k).continuous.comp continuous_snd))
  have hTv : T (v, v) = 0 := by simp [T, parameter]
  have hTU : T ⁻¹' U ∈ 𝓝 (v, v) :=
    (hU.preimage hT).mem_nhds (by simpa only [mem_preimage, hTv] using hU0)
  obtain ⟨A, B, hA, hvA, hB, hvB, hAB⟩ := mem_nhds_prod_iff'.mp hTU
  let W : Set Base := (V ∩ (A ∩ B)) ∩ {w | velocity (S w) i ≠ 0}
  have hW : IsOpen W := (hV.inter (hA.inter hB)).inter
    (isOpen_compl_singleton.preimage ((continuous_apply i).comp
      (continuous_velocity.comp (differentiable_section i k).continuous)))
  have hvW : v ∈ W := ⟨⟨hVv, hvA, hvB⟩, hv⟩
  have hf : InjOn (project ∘ S) W := by
    intro v₁ hv₁ v₂ hv₂ hq
    obtain ⟨t, ht⟩ := (project_eq (S v₁) (S v₂)).1 hq
    have htpar : T (v₁, v₂) = t := by
      change parameter (S v₁) (S v₂) = t
      rw [← ht, parameter_flow]
    have htU : t ∈ U := htpar ▸ hAB (show (v₁, v₂) ∈ A ×ˢ B from ⟨hv₁.1.2.1, hv₂.1.2.2⟩)
    have heq : e (t, v₁) = e (0, v₂) := by
      simpa [he, boxMap, flow_zero] using ht
    exact congrArg Prod.snd (e.injOn (hUV ⟨htU, hv₁.1.1⟩)
      (hUV ⟨hU0, hv₂.1.1⟩) heq)
  let f := project ∘ S
  have hfopen (A : Set Base) (hA : IsOpen A) (hAW : A ⊆ W) : IsOpen (f '' A) :=
    section_orbit_image_open i k A hA (fun v hv => (hAW hv).2)
  let b : PartialEquiv Base Y :=
    { toFun := f
      invFun := invFunOn f W
      source := W
      target := f '' W
      map_source' := fun _ h => mem_image_of_mem _ h
      map_target' := fun _ h => invFunOn_mem h
      left_inv' := fun _ h => hf.leftInvOn_invFunOn h
      right_inv' := fun _ h => (surjOn_image f W).rightInvOn_invFunOn h }
  have hbopen : IsOpenMap (b.source.domRestrict b) := by
    intro A hA
    let A' : Set Base := Subtype.val '' A
    have hA' : IsOpen A' := hW.isOpenMap_subtype_val _ hA
    have hA'W : A' ⊆ W := by
      rintro _ ⟨w, _, rfl⟩
      exact w.2
    change IsOpen ((fun w : W => f w.val) '' A)
    simpa only [A', image_image] using hfopen A' hA' hA'W
  let c := (OpenPartialHomeomorph.ofContinuousOpenRestrict b
    (project_open.continuous.comp (differentiable_section i k).continuous).continuousOn
    hbopen hW).symm
  have hc_source : c.source = f '' W := rfl
  have hc_symm : (c.symm : Base → Y) = f := rfl
  refine ⟨⟨c, S, differentiable_section i k, hc_symm, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨w, hw, hwz⟩ := hz
    obtain ⟨t, ht⟩ := (project_eq z (S w)).1 hwz.symm
    obtain ⟨E, hE, hEs, hEd⟩ := local_box i k w hw.2
    have hSw : S w ∈ E.target := by
      simpa [hE, boxMap, flow_zero] using E.map_source hEs
    have hEsw : E.symm (S w) = (0, w) := by
      simpa [hE, boxMap, flow_zero] using E.left_inv hEs
    have ht_diff : Differentiable ℂ (flow t) :=
      differentiable_flow.comp (Differentiable.prodMk (differentiable_const t) differentiable_id)
    have hEd' : DifferentiableAt ℂ E.symm (flow t z) := by rw [ht]; exact hEd
    have hdiff : DifferentiableAt ℂ (fun z => (E.symm (flow t z)).2) z :=
      differentiableAt_snd.comp z (hEd'.comp z (ht_diff z))
    apply hdiff.congr_of_eventuallyEq
    have htarget : ∀ᶠ y in 𝓝 z, flow t y ∈ E.target :=
      ht_diff.continuous.continuousAt (E.open_target.mem_nhds (ht.symm ▸ hSw))
    have hcoords : ∀ᶠ y in 𝓝 z, (E.symm (flow t y)).2 ∈ W := by
      have hn : Prod.snd ⁻¹' W ∈ 𝓝 (E.symm (flow t z)) := by
        apply (hW.preimage continuous_snd).mem_nhds
        rwa [mem_preimage, ht, hEsw]
      have hcE : ContinuousAt E.symm (flow t z) :=
        E.symm.continuousAt (ht.symm ▸ hSw)
      exact (hcE.comp ht_diff.continuous.continuousAt) hn
    filter_upwards [htarget, hcoords] with y hy hyw
    let p := E.symm (flow t y)
    have hp : boxMap i k p = flow t y := by
      rw [← hE]
      exact E.right_inv hy
    have hproj : project y = f p.2 := by
      rw [← project_flow t y, ← hp]
      exact project_flow _ _
    change c (project y) = p.2
    rw [hproj]
    exact hf.leftInvOn_invFunOn hyw
  · rw [hc_source]
    exact ⟨v, hvW, congrArg project hSv⟩

lemma analytic_quotient : HasAnalyticQuotient (G := G) (n := 5) := by
  let C : Set (OpenPartialHomeomorph Y Base) := {c | ∃ a : SliceChart, a.chart = c}
  refine ⟨4, Y, inferInstance, ⟨quotient_t2⟩,
    ⟨TopologicalSpace.Quotient.secondCountableTopology project_open.isOpenMap⟩,
    project, C, project_open.isQuotientMap, ?_, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      exact Quotient.exact h.symm
    · intro h
      exact (Quotient.sound (s := MulAction.orbitRel G X) h).symm
  · intro y
    obtain ⟨x, rfl⟩ := project_open.surjective y
    obtain ⟨c, hc⟩ := exists_chart x
    exact ⟨c.chart, ⟨c, rfl⟩, hc⟩
  · rintro _ ⟨c, rfl⟩ _ ⟨e, rfl⟩ v hv
    have he : project (c.lift v) ∈ e.chart.source := by
      have hv' := hv.2
      rwa [mem_preimage, c.lift_inv] at hv'
    have hd := (e.proj_diff _ he).comp v (c.lift_diff v)
    apply DifferentiableAt.differentiableWithinAt
    simpa only [c.lift_inv, Function.comp_assoc] using hd
  · rintro _ ⟨c, rfl⟩ x hx
    exact (c.proj_diff x hx).differentiableWithinAt

end

end OMA.P_mo_251563

open OMA.P_mo_251563 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251563.main) := by
  intro h
  obtain ⟨f, hf, hne⟩ := h 2 5 G presentation polynomial_action analytic_quotient
    (point 0 0 0 0 0) (point 0 0 1 0 0) (by
      rintro ⟨g, hg⟩
      have hh := congrFun hg 2
      change (0 : ℂ) + g.toAdd * 0 = 1 at hh
      simp at hh)
  exact hne (invariants_equal f (fun t x => hf (Multiplicative.ofAdd t) x))
