import OMAStatements.S_mo_281755

-- Credit: @mjkang-estrella

noncomputable section
namespace HopfObstruction

open Filter Set Topology MeasureTheory OMA.S_mo_281755

abbrev W := Fin 3 → ℝ
def basis (i : Fin 3) : W := Pi.single i 1

/-- A filling of the elliptic curve z₂ = 0, in coordinates r, log radius, angle. -/
def T (x : W) : V :=
  Real.exp (x 1) • (x 0 * Complex.exp (x 2 * Complex.I), 1 - (x 0 : ℂ))

lemma smooth : ContDiff ℝ 2 T := by
  unfold T
  have hc : ∀ i : Fin 3, ContDiff ℝ 2 (fun x : W => (x i : ℂ)) :=
    fun i => Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)
  fun_prop

lemma diff : Differentiable ℝ T := smooth.differentiable (by norm_num)

lemma T_ne (x : W) : T x ≠ 0 := by
  simp +contextual [T]

def upper : W := ![1, 1, 2 * Real.pi]

lemma T_one (x : W) : T (x + upper 1 • basis 1) = deck 1 (T x) := by
  simp [T, basis, upper, deck, Real.exp_add]
  constructor <;> ring

lemma T_two (x : W) : T (x + upper 2 • basis 2) = T x := by
  simp [T, basis, upper, add_mul, Complex.exp_periodic _]

lemma dT_path {x v : W} {u : V}
    (h : HasDerivAt (fun t : ℝ => T (x + t • v)) u 0) :
    fderiv ℝ T x v = u :=
  ((diff x).hasFDerivAt.hasLineDerivAt v).unique h

lemma dT_one (x : W) : fderiv ℝ T x (basis 1) = T x := by
  apply dT_path
  have h := (((hasDerivAt_id' (0 : ℝ)).const_add (x 1)).exp).smul_const
    ((x 0 : ℂ) * Complex.exp ((x 2 : ℂ) * Complex.I), 1 - (x 0 : ℂ))
  simpa [T, basis, Pi.single_apply] using h

lemma dT_two (x : W) : fderiv ℝ T x (basis 2) =
    Real.exp (x 1) • (x 0 * (Complex.exp (x 2 * Complex.I) * Complex.I), 0) := by
  apply dT_path
  have h := ((((hasDerivAt_id' (0 : ℝ)).const_add (x 2)).ofReal_comp.mul_const
    Complex.I).cexp.const_mul (x 0 : ℂ)).prodMk
      (hasDerivAt_const (0 : ℝ) (1 - (x 0 : ℂ)))
  simpa [T, basis, Pi.single_apply, Pi.smul_def] using h.const_smul (Real.exp (x 1))

lemma dT_two_outer (x : W) (h : x 0 = 1) :
    fderiv ℝ T x (basis 2) = Complex.I • T x := by
  rw [dT_two, T, smul_comm Complex.I]
  simp [h, mul_comm Complex.I]

def pull (ω : Two) (x : W) : W [⋀^Fin 2]→L[ℝ] ℝ :=
  (ω (T x)).compContinuousLinearMap (fderiv ℝ T x)

lemma diff_pull {ω : Two} (hω : ∀ z ≠ 0, DifferentiableAt ℝ ω z) :
    Differentiable ℝ (pull ω) := fun x ↦
  ((hω _ (T_ne x)).comp x (diff x)).continuousAlternatingMapCompContinuousLinearMap
    ((smooth.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)

def face (ω : Two) (i : Fin 3) (x : W) : ℝ :=
  (-1 : ℝ) ^ i.val • pull ω x (i.removeNth basis)

lemma dface {ω : Two} (hω : ∀ z ≠ 0, DifferentiableAt ℝ ω z) (i : Fin 3) :
    Differentiable ℝ (face ω i) :=
  ((diff_pull hω).continuousAlternatingMap_apply_const (i.removeNth basis)).const_smul
    ((-1 : ℝ) ^ i.val)

lemma div_zero {ω : Two} (hω : ∀ z ≠ 0, DifferentiableAt ℝ ω z)
    (hc : ∀ z ≠ 0, extDeriv ω z = 0) :
    (fun x ↦ ∑ i : Fin 3, fderiv ℝ (face ω i) x (Pi.single i 1)) = fun _ ↦ 0 := by
  funext x
  have h : extDeriv (pull ω) x basis = 0 := by
    unfold pull
    rw [extDeriv_pullback (hω _ (T_ne x)) smooth.contDiffAt (by
      rw [minSmoothness_of_isRCLikeNormedField]), hc _ (T_ne x)]
    rfl
  rw [extDeriv_apply (diff_pull hω x)] at h
  unfold face
  simp only [fderiv_fun_const_smul ((diff_pull hω x).continuousAlternatingMap_apply_const _),
    smul_apply]
  simpa [zsmul_eq_mul, smul_eq_mul, basis] using h

lemma basis_front : (0 : Fin 3).removeNth basis = ![basis 1, basis 2] := by
  funext i
  fin_cases i <;> rfl

lemma front {ω : Two} (hpos : ∀ z ≠ 0, 0 < ω z ![z, Complex.I • z]) (x : Fin 2 → ℝ) :
    0 < face ω 0 ((0 : Fin 3).insertNth (upper 0) x) := by
  let w : W := (0 : Fin 3).insertNth (upper 0) x
  have hu : fderiv ℝ T w ∘ ![basis 1, basis 2] = ![T w, Complex.I • T w] := by
    funext i
    fin_cases i
    exacts [dT_one _, dT_two_outer _ (Fin.insertNth_apply_same ..)]
  change 0 < face ω 0 w
  rw [face, basis_front, pull, ContinuousAlternatingMap.compContinuousLinearMap_apply, hu]
  simpa using hpos _ (T_ne w)

lemma back (ω : Two) (x : Fin 2 → ℝ) :
    face ω 0 ((0 : Fin 3).insertNth 0 x) = 0 := by
  have : fderiv ℝ T ((0 : Fin 3).insertNth 0 x) (basis 2) = 0 := by simp [dT_two]
  rw [face, basis_front, pull, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.map_coord_zero _ 1 this, smul_zero]

lemma insert_step (i : Fin 3) (a : ℝ) (x : Fin 2 → ℝ) :
    i.insertNth a x = (i.insertNth 0 x : W) + a • basis i := by
  funext j
  induction j using i.succAboveCases <;> simp [basis, Fin.succAbove_ne]

lemma radial_seam {ω : Two}
    (hs : ∀ z ≠ 0, ∀ v : Fin 2 → V, ω (deck 1 z) (fderiv ℝ (deck 1) z ∘ v) = ω z v) (w : W) :
    face ω 1 (w + upper 1 • basis 1) = face ω 1 w := by
  unfold face pull
  rw [T_one, ← fderiv_comp_add_right, funext T_one,
    fderiv_fun_comp w (g := deck 1) (by unfold deck; fun_prop) (diff w)]
  exact congrArg ((-1 : ℝ) ^ (1 : Fin 3).val • ·) (hs _ (T_ne w) (fderiv ℝ T w ∘ _))

lemma angular_seam (ω : Two) (x : Fin 2 → ℝ) :
    face ω 2 ((2 : Fin 3).insertNth (upper 2) x) = face ω 2 ((2 : Fin 3).insertNth 0 x) := by
  rw [insert_step]
  unfold face pull
  rw [T_two, ← fderiv_comp_add_right, funext T_two]

/-- Stokes on the box. Both periodic pairs of faces cancel, the core contributes zero,
and the remaining face has strictly positive integral. -/
lemma no_curvature (ω : Two) (hω : ∀ z ≠ 0, DifferentiableAt ℝ ω z)
    (hc : ∀ z ≠ 0, extDeriv ω z = 0)
    (hs : ∀ z ≠ 0, ∀ v : Fin 2 → V, ω (deck 1 z) (fderiv ℝ (deck 1) z ∘ v) = ω z v)
    (hpos : ∀ z ≠ 0, 0 < ω z ![z, Complex.I • z]) : False := by
  have h := integral_divergence_of_hasFDerivAt_off_countable' (n := 2) 0 upper
    (fun i ↦ by fin_cases i <;> simp [upper, Real.pi_pos.le]) (face ω)
    (fun i ↦ fderiv ℝ (face ω i)) ∅ countable_empty
    (fun i ↦ (dface hω i).continuous.continuousOn)
    (fun x _ i ↦ (dface hω i x).hasFDerivAt)
    (by rw [div_zero hω hc]; exact integrableOn_zero)
  rw [div_zero hω hc, Fin.sum_univ_three (f := fun i : Fin 3 => _)] at h
  simp only [Pi.zero_apply, insert_step (a := upper 1), radial_seam hs, angular_seam, back,
    sub_self, integral_zero, sub_zero, add_zero] at h
  refine absurd h (ne_of_lt ?_)
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x ↦ (front hpos x).le)
    (((dface hω 0).continuous.comp (by fun_prop)).continuousOn.integrableOn_compact isCompact_Icc),
    show Function.support _ = univ from eq_univ_of_forall fun x ↦ (front hpos x).ne', univ_inter,
    Real.volume_Icc_pi, Fin.prod_univ_two]
  simp [upper, Real.pi_pos]

instance : AddAction ℤ P where
  vadd m z := ⟨deck m z, smul_ne_zero (Real.exp_ne_zero _) z.2⟩
  zero_vadd z := Subtype.ext (show deck 0 z.1 = z.1 by simp [deck])
  add_vadd m n z := Subtype.ext (show deck (m + n) z.1 = deck m (deck n z.1) by
    simp [deck, Real.exp_add, smul_smul])

/-- This coordinate changes by exactly m under the m-th deck transformation. -/
def height (z : P) := Real.log ‖z.val‖

lemma height_deck (m : ℤ) {z : V} (hz : z ≠ 0) :
    Real.log ‖deck m z‖ = m + Real.log ‖z‖ := by
  simp [deck, norm_smul, Real.log_mul, hz]

lemma height_smul (m : ℤ) (z : P) : height (m +ᵥ z) = m + height z :=
  height_deck m z.2

lemma cont_height : Continuous height :=
  continuous_subtype_val.norm.log fun z ↦ norm_ne_zero_iff.2 z.2

instance : ContinuousConstVAdd ℤ P where
  continuous_const_vadd m := (continuous_subtype_val.const_smul (Real.exp m)).subtype_mk _

instance : IsCancelVAdd ℤ P where
  right_cancel' _ _ _ e := by simpa [height_smul] using congrArg height e

instance : LocallyCompactSpace P := isOpen_compl_singleton.locallyCompactSpace

instance : ProperlyDiscontinuousVAdd ℤ P where
  finite_disjoint_inter_image hK hL :=
    (Int.isClosedEmbedding_coe_real.isCompact_preimage ((hK.prod hL).image
      ((cont_height.comp continuous_snd).sub (cont_height.comp continuous_fst)))).finite_of_discrete.subset
      fun _ ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ ⟨(z, _), ⟨hz, hy⟩, by simp [height_smul]⟩

instance : ConnectedSpace P := isConnected_iff_connectedSpace.mp
  (isConnected_compl_singleton_of_one_lt_rank (by
    rw [← Module.finrank_eq_rank]
    norm_num [V, Module.finrank_prod, Complex.finrank_real_complex]) 0)

abbrev H := Quotient (AddAction.orbitRel ℤ P)
abbrev πH : P → H := Quotient.mk _

lemma cover : IsAddQuotientCoveringMap πH ℤ :=
  isAddQuotientCoveringMap_quotientMk_of_properlyDiscontinuousVAdd

lemma surface : Surface := by
  refine ⟨⟨H, inferInstance, πH, inferInstance,
    cover.secondCountableTopology cover.isCoveringMap.isOpenMap, ⟨?_⟩,
    cover.surjective.connectedSpace cover.continuous, cover.surjective, cover.isCoveringMap,
    fun z w ↦ cover.apply_eq_iff_mem_orbit.trans
      ⟨fun ⟨m, h⟩ ↦ ⟨m, h ▸ rfl⟩, fun ⟨m, h⟩ ↦ ⟨m, Subtype.ext h.symm⟩⟩⟩,
    fun u z hz hu h ↦ ?_⟩
  · refine ((IsInducing.subtypeVal.isCompact_preimage' ((isCompact_closedBall (0 : V)
      (Real.exp 1)).inter_right (isClosed_le continuous_const continuous_norm))
      fun z ⟨_, hz⟩ ↦ ⟨⟨z, norm_pos_iff.1 (one_pos.trans_le hz)⟩, rfl⟩).image
      cover.continuous).of_isClosed_subset isClosed_univ fun x _ ↦ ?_
    obtain ⟨z, rfl⟩ := cover.surjective x
    have e : ‖(-⌊height z⌋ +ᵥ z).1‖ = Real.exp (height z - ⌊height z⌋) := by
      rw [← Real.exp_log (norm_pos_iff.2 (-⌊height z⌋ +ᵥ z).2)]
      exact congrArg Real.exp ((height_smul _ _).trans (by push_cast; ring))
    refine ⟨-⌊height z⌋ +ᵥ z, ⟨?_, ?_⟩, cover.map_vadd _⟩ <;>
      simp [e, (Int.fract_lt_one _).le]
  · obtain ⟨n, hn⟩ := h.self_of_nhds
    refine (show DifferentiableAt ℂ (deck n) z by unfold deck; fun_prop).congr_of_eventuallyEq ?_
    filter_upwards [h, eventually_ne_nhds hz, (hu.norm.log (by simp [hn, deck, hz])).sub
      (continuousAt_id.norm.log (norm_ne_zero_iff.2 hz)) (Ioo_mem_nhds (sub_one_lt _)
      (lt_add_one _))] with w ⟨m, hm⟩ hw hdw
    simp only [id, Pi.sub_apply, hm, hn, height_deck m hw, height_deck n hz, add_sub_cancel_right,
      mem_Ioo, mem_preimage] at hdw
    norm_cast at hdw
    rwa [show n = m by omega]

lemma conn {ω : Two} (h : Connection ω) (z : V) (hz : z ≠ 0) :
    DifferentiableAt ℝ ω z ∧ extDeriv ω z = 0 := by
  obtain ⟨A, hA, he⟩ := h.1 _ hz
  exact ⟨he.differentiableAt_iff.2
    ((ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ V ℝ).differentiableAt.comp z
      ((hA.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))),
    he.extDeriv_eq.trans
      (extDeriv_extDeriv_apply hA (by rw [minSmoothness_of_isRCLikeNormedField]))⟩

variable {X U : Type} [Zero U] {B : Type} [AddCommGroup B]

/-- Use L = E^m ⊗ K⁻¹ in one direction, E = K ⊗ L² in the other. -/
lemma criterion {θ : B →+ Values X U} {K : B} {forms : Set (Values X U)}
    (hf : ∀ b, θ b ∈ forms) {σ : X → Set (Values X U)} {esc : Set (ℝ → X × U)} :
    Uniform θ K forms σ esc ↔ CurvatureCriterion θ K σ esc := by
  constructor
  · rintro ⟨E, m, φ, -, -, hσ, hp, hc, hm⟩
    refine ⟨m • E - K, ?_, fun c h ↦ top_unique (hc c h ▸ lintegral_mono fun t ↦
      ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)), ?_⟩ <;>
      simp only [Positive, Majorizes, Pi.sub_apply, Pi.smul_apply, map_sub, map_nsmul,
        add_sub_cancel] at *
    · exact fun x ↦ ⟨by linarith [(hp x).1, (hm x).1],
        fun v hv ↦ by linarith [(hp x).2 v hv, (hm x).2 v hv]⟩
    · rcases eq_or_ne (c t).2 0 with e | e
      · rw [e]; linarith [(hm (c t).1).1]
      · linarith [(hm (c t).1).2 _ e]
    · exact fun p ↦ (hσ p).imp fun a ⟨ha, h⟩ ↦
        ⟨ha, fun x hx v hv ↦ by linarith [h x hx v hv, (hm x).2 v hv]⟩
  · rintro ⟨L, hp, hc, hσ⟩
    refine ⟨K + L + L, 1, θ (K + L), one_pos, hf _, ?_⟩
    simp [*]

end HopfObstruction

theorem OMA.solution : type_of% @OMA.S_mo_281755.main := by
  refine ⟨fun θ K _ hf _ ↦ ⟨fun _ ↦ HopfObstruction.criterion hf,
    (HopfObstruction.criterion hf).trans ⟨fun ⟨L, h₁, h₂, _⟩ ↦ ⟨L, h₁, h₂⟩,
      fun ⟨L, h₁, h₂⟩ ↦ ⟨L, h₁, h₂, fun _ ↦ ⟨θ K, hf K,
        fun x _ v hv ↦ lt_add_of_pos_right _ ((h₁ x).2 v hv)⟩⟩⟩⟩,
    HopfObstruction.surface, fun E K hE hK ⟨m, φ, h⟩ ↦ ?_⟩
  have dE := fun z hz ↦ (HopfObstruction.conn hE z hz).1.const_smul (m : ℝ)
  have dK := fun z hz ↦ (HopfObstruction.conn hK z hz).1.const_smul (-1 : ℝ)
  exact HopfObstruction.no_curvature _ (fun z hz ↦ (dE z hz).add (dK z hz))
    (fun z hz ↦ by
      rw [extDeriv_add (dE z hz) (dK z hz), extDeriv_smul, extDeriv_smul,
        (HopfObstruction.conn hE z hz).2, (HopfObstruction.conn hK z hz).2]
      simp)
    (fun z hz v ↦ by simp [hE.2 1 z hz v, hK.2 1 z hz v])
    fun z hz ↦ by simpa [sub_eq_add_neg] using sub_pos.2 ((h z hz z hz).1.trans (h z hz z hz).2)
