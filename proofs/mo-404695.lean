import OMAStatements.S_mo_404695

open OMA.S_mo_404695 MeasureTheory Filter Topology ComplexConjugate ComplexOrder

namespace W404695

/-- The real linear map `a dz + a' dz̄ + b dw + b' dw̄`. -/
noncomputable def Lin (a a' b b' : ℂ) : ℂ × ℂ →L[ℝ] ℂ :=
  a • ContinuousLinearMap.fst ℝ ℂ ℂ +
  a' • (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
  b • ContinuousLinearMap.snd ℝ ℂ ℂ +
  b' • (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

lemma Lin_apply (a a' b b' : ℂ) (v : ℂ × ℂ) :
    Lin a a' b b' v = a * v.1 + a' * conj v.1 + b * v.2 + b' * conj v.2 := by
  simp [Lin]

def HasW (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ) (a a' b b' : ℂ) : Prop := HasFDerivAt F (Lin a a' b b') p

lemma HasW.dz0 {F p a a' b b'} (h : HasW F p a a' b b') : dz (dir 0) F p = a := by
  rw [dz, h.fderiv, Lin_apply, Lin_apply]
  simp [dir]
  linear_combination (-(a - a') / 2) * Complex.I_sq

lemma HasW.dz1 {F p a a' b b'} (h : HasW F p a a' b b') : dz (dir 1) F p = b := by
  rw [dz, h.fderiv, Lin_apply, Lin_apply]
  simp [dir]
  linear_combination (-(b - b') / 2) * Complex.I_sq

lemma HasW.dzbar0 {F p a a' b b'} (h : HasW F p a a' b b') : dzbar (dir 0) F p = a' := by
  rw [dzbar, h.fderiv, Lin_apply, Lin_apply]
  simp [dir]
  linear_combination ((a - a') / 2) * Complex.I_sq

lemma HasW.dzbar1 {F p a a' b b'} (h : HasW F p a a' b b') : dzbar (dir 1) F p = b' := by
  rw [dzbar, h.fderiv, Lin_apply, Lin_apply]
  simp [dir]
  linear_combination ((b - b') / 2) * Complex.I_sq

lemma HasW.cast {F p a a' b b' c c' d d'} (h : HasW F p a a' b b') (h1 : a = c) (h2 : a' = c')
    (h3 : b = d) (h4 : b' = d') : HasW F p c c' d d' := by subst h1 h2 h3 h4; exact h

lemma HasW.mul {F G p a a' b b' c c' d d'} (h : HasW F p a a' b b') (k : HasW G p c c' d d') :
    HasW (fun q => F q * G q) p (F p * c + G p * a) (F p * c' + G p * a')
      (F p * d + G p * b) (F p * d' + G p * b') := by
  refine (HasFDerivAt.mul h k).congr_fderiv ?_
  ext v <;> simp [Lin_apply] <;> ring

lemma HasW.sub {F G p a a' b b' c c' d d'} (h : HasW F p a a' b b') (k : HasW G p c c' d d') :
    HasW (fun q => F q - G q) p (a - c) (a' - c') (b - d) (b' - d') := by
  refine (HasFDerivAt.sub h k).congr_fderiv ?_
  ext v <;> simp [Lin_apply] <;> ring

lemma hasW_const (c : ℂ) (p) : HasW (fun _ => c) p 0 0 0 0 := by
  refine (hasFDerivAt_const c p).congr_fderiv ?_
  ext v <;> simp [Lin_apply]

lemma hasW_z (p) : HasW (fun q => q.1) p 1 0 0 0 := by
  refine (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).congr_fderiv ?_
  ext v <;> simp [Lin_apply]

lemma hasW_zb (p) : HasW (fun q => conj q.1) p 0 1 0 0 := by
  refine ((Complex.conjCLE.toContinuousLinearMap.comp
    (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt).congr_fderiv ?_
  ext v <;> simp [Lin_apply]

lemma hasW_w (p) : HasW (fun q => q.2) p 0 0 1 0 := by
  refine (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).congr_fderiv ?_
  ext v <;> simp [Lin_apply]

lemma hasW_wb (p) : HasW (fun q => conj q.2) p 0 0 0 1 := by
  refine ((Complex.conjCLE.toContinuousLinearMap.comp
    (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt).congr_fderiv ?_
  ext v <;> simp [Lin_apply]

/-- Chain rule for a complex function of a real variable. -/
lemma HasW.comp {R : ℂ × ℂ → ℝ} {p a a' b b'} (h : HasW (fun q => (R q : ℂ)) p a a' b b')
    {φ : ℝ → ℂ} {c : ℂ} (hφ : HasDerivAt φ c (R p)) :
    HasW (fun q => φ (R q)) p (c * a) (c * a') (c * b) (c * b') := by
  have h1 : HasFDerivAt R (Complex.reCLM.comp (Lin a a' b b')) p := by
    have h0 := HasFDerivAt.comp (g := ⇑Complex.reCLM) (f := fun q => (R q : ℂ)) p
      Complex.reCLM.hasFDerivAt h
    exact h0
  have h2 : HasFDerivAt (fun q => (R q : ℂ))
      (Complex.ofRealCLM.comp (Complex.reCLM.comp (Lin a a' b b'))) p :=
    (Complex.ofRealCLM.hasFDerivAt (x := R p)).comp p h1
  have h3 := h2.unique h
  have h4 := hφ.hasFDerivAt.comp p h1
  refine HasFDerivAt.congr_fderiv h4 ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have h5 := DFunLike.congr_fun h3 v
  have h6 : (((Lin a a' b b' v).re : ℝ) : ℂ) = Lin a a' b b' v := h5
  change ((Lin a a' b b' v).re : ℝ) • c = _
  rw [Complex.real_smul, h6, Lin_apply, Lin_apply]
  ring

/-- `-log|z|`. -/
noncomputable def L (p : ℂ × ℂ) : ℝ := -Real.log ‖p.1‖

lemma L_eq (p : ℂ × ℂ) : L p = -(Real.log (Complex.normSq p.1) / 2) := by
  rw [L, Complex.normSq_eq_norm_sq, Real.log_pow]; push_cast; ring

lemma hasW_nsq (p) : HasW (fun q => ((Complex.normSq q.1 : ℝ) : ℂ)) p (conj p.1) p.1 0 0 := by
  have := (hasW_z p).mul (hasW_zb p)
  simp only [Complex.mul_conj] at this
  exact this.cast (by ring) (by ring) (by ring) (by ring)

lemma hasW_nsqw (p) : HasW (fun q => ((Complex.normSq q.2 : ℝ) : ℂ)) p 0 0 (conj p.2) p.2 := by
  have := (hasW_w p).mul (hasW_wb p)
  simp only [Complex.mul_conj] at this
  exact this.cast (by ring) (by ring) (by ring) (by ring)

lemma hasW_L {p : ℂ × ℂ} (hp : p.1 ≠ 0) :
    HasW (fun q => (L q : ℂ)) p (-1 / (2 * p.1)) (-1 / (2 * conj p.1)) 0 0 := by
  have hn : Complex.normSq p.1 ≠ 0 := by simpa using hp
  have hc : conj p.1 ≠ 0 := by simpa using hp
  have hφ : HasDerivAt (fun t : ℝ => ((-(Real.log t / 2) : ℝ) : ℂ))
      ((-((Complex.normSq p.1)⁻¹ / 2) : ℝ) : ℂ) (Complex.normSq p.1) :=
    (((Real.hasDerivAt_log hn).div_const 2).neg).ofReal_comp
  have := (hasW_nsq p).comp hφ
  simp only [← L_eq] at this
  refine this.cast ?_ ?_ (by simp) (by simp) <;>
  · push_cast
    rw [← Complex.mul_conj]
    field_simp

/-- `(-log|z|)^(1/2)` and its inverse. -/
lemma hasW_sqrt {p : ℂ × ℂ} (hp : p.1 ≠ 0) (hL : 0 < L p) :
    HasW (fun q => ((√(L q) : ℝ) : ℂ)) p (-1 / (4 * √(L p) * p.1)) (-1 / (4 * √(L p) * conj p.1)) 0 0 := by
  have hs : ((√(L p) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hL).ne'
  have hc : conj p.1 ≠ 0 := by simpa using hp
  have := (hasW_L hp).comp ((Real.hasDerivAt_sqrt hL.ne').ofReal_comp)
  refine this.cast ?_ ?_ (by simp) (by simp) <;>
  · push_cast
    field_simp
    try norm_num

lemma hasW_inv {F p a a' b b'} (h : HasW F p a a' b b') (h0 : F p ≠ 0) :
    HasW (fun q => (F q)⁻¹) p (-a / F p ^ 2) (-a' / F p ^ 2) (-b / F p ^ 2) (-b' / F p ^ 2) := by
  have h1 : HasDerivAt (fun z : ℂ => z⁻¹) (-(F p ^ 2)⁻¹) (F p) := hasDerivAt_inv h0
  have h2 := (h1.hasFDerivAt.restrictScalars ℝ).comp p h
  refine HasFDerivAt.congr_fderiv h2 ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [Lin_apply]
  field_simp
  ring

lemma u_cast (q : ℂ × ℂ) : (u q : ℂ) =
    0 - ((√(L q) : ℝ) : ℂ) * (1 - ((Complex.normSq q.2 : ℝ) : ℂ)) := by
  rw [u, Complex.normSq_eq_norm_sq, L]; push_cast; ring

/-- The domain where `u` is smooth. -/
def R : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ 0 < L p}

lemma contL {p : ℂ × ℂ} (hp : p.1 ≠ 0) : ContinuousAt L p := by
  have : ContinuousAt (fun q : ℂ × ℂ => ‖q.1‖) p := by fun_prop
  exact (this.log (norm_ne_zero_iff.2 hp)).neg

lemma R_nhds {p : ℂ × ℂ} (hp : p ∈ R) : R ∈ 𝓝 p := by
  have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, q.1 ≠ 0 := continuousAt_fst.eventually_ne hp.1
  have h2 : ∀ᶠ q in 𝓝 p, 0 < L q := (contL hp.1).eventually_const_lt hp.2
  exact h1.and h2

lemma hasW_u {p : ℂ × ℂ} (hp : p ∈ R) : HasW (fun q => (u q : ℂ)) p
    ((1 - ((Complex.normSq p.2 : ℝ) : ℂ)) / (4 * √(L p) * p.1))
    ((1 - ((Complex.normSq p.2 : ℝ) : ℂ)) / (4 * √(L p) * conj p.1))
    (√(L p) * conj p.2) (√(L p) * p.2) := by
  have h := (hasW_const 0 p).sub ((hasW_sqrt hp.1 hp.2).mul ((hasW_const 1 p).sub (hasW_nsqw p)))
  simp only [← u_cast] at h
  exact h.cast (by ring) (by ring) (by ring) (by ring)

lemma HasW.congr {F G p a a' b b'} (h : HasW F p a a' b b') (e : G =ᶠ[𝓝 p] F) :
    HasW G p a a' b b' := HasFDerivAt.congr_of_eventuallyEq h e

lemma first0 {p : ℂ × ℂ} (hp : p ∈ R) : HasW (dzbar (dir 0) fun q => (u q : ℂ)) p
    ((1 - ((Complex.normSq p.2 : ℝ) : ℂ)) / (16 * √(L p) ^ 3 * p.1 * conj p.1))
    (dzbar (dir 0) (dzbar (dir 0) fun q => (u q : ℂ)) p)
    (-conj p.2 / (4 * √(L p) * conj p.1)) (-p.2 / (4 * √(L p) * conj p.1)) := by
  have hs : ((√(L p) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hp.2).ne'
  have hc : conj p.1 ≠ 0 := by simpa using hp.1
  have h4 : (4 : ℂ) * √(L p) * conj p.1 ≠ 0 := by simp [hs, hp.1]
  have h := ((hasW_const 1 p).sub (hasW_nsqw p)).mul
    (hasW_inv (((hasW_const 4 p).mul (hasW_sqrt hp.1 hp.2)).mul (hasW_zb p)) h4)
  have h' : HasW (dzbar (dir 0) fun q => (u q : ℂ)) p _ _ _ _ := h.congr (by
    filter_upwards [R_nhds hp] with q hq
    rw [(hasW_u hq).dzbar0, div_eq_mul_inv])
  refine h'.cast ?_ h'.dzbar0.symm ?_ ?_
  · have := hp.1; field_simp; ring
  · field_simp; ring
  · field_simp; ring

lemma first1 {p : ℂ × ℂ} (hp : p ∈ R) : HasW (dzbar (dir 1) fun q => (u q : ℂ)) p
    (-p.2 / (4 * √(L p) * p.1)) (-p.2 / (4 * √(L p) * conj p.1)) (√(L p)) 0 := by
  have h := (hasW_sqrt hp.1 hp.2).mul (hasW_w p)
  have h' : HasW (dzbar (dir 1) fun q => (u q : ℂ)) p _ _ _ _ := h.congr (by
    filter_upwards [R_nhds hp] with q hq
    rw [(hasW_u hq).dzbar1])
  exact h'.cast (by ring) (by ring) (by ring) (by ring)

lemma levi_eq {p : ℂ × ℂ} (hp : p ∈ R) : levi u p =
    !![(1 - ((Complex.normSq p.2 : ℝ) : ℂ)) / (16 * √(L p) ^ 3 * p.1 * conj p.1),
        -p.2 / (4 * √(L p) * p.1);
      -conj p.2 / (4 * √(L p) * conj p.1), √(L p)] := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact (first0 hp).dz0
  · exact (first1 hp).dz0
  · exact (first0 hp).dz1
  · exact (first1 hp).dz1

lemma ma_eq {p : ℂ × ℂ} (hp : p ∈ R) :
    ma u p = (1 - 2 * ‖p.2‖ ^ 2) / (16 * ‖p.1‖ ^ 2 * L p) := by
  have hs : ((√(L p) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hp.2).ne'
  have hc : conj p.1 ≠ 0 := by simpa using hp.1
  have h1 := hp.1
  have e : (levi u p).det = (((1 - 2 * Complex.normSq p.2) / (16 * Complex.normSq p.1 * √(L p) ^ 2) : ℝ) : ℂ) := by
    rw [levi_eq hp, Matrix.det_fin_two_of]
    push_cast
    rw [← Complex.mul_conj, ← Complex.mul_conj]
    field_simp
    ring
  rw [ma, e, Complex.ofReal_re, Real.sq_sqrt hp.2.le, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]

lemma psd {p : ℂ × ℂ} (hp : p ∈ R) (hw : ‖p.2‖ ^ 2 ≤ 1 / 2) : (levi u p).PosSemidef := by
  have hs0 : 0 < √(L p) := Real.sqrt_pos.2 hp.2
  have hs : ((√(L p) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hc : conj p.1 ≠ 0 := by simpa using hp.1
  have h1 := hp.1
  have hn : 0 < Complex.normSq p.1 := Complex.normSq_pos.2 hp.1
  let c : Fin 2 → ℂ := ![-p.2 / (4 * √(L p) * p.1), √(L p)]
  let t : ℝ := (1 - 2 * Complex.normSq p.2) / (16 * √(L p) ^ 3 * Complex.normSq p.1)
  have ht : 0 ≤ t := by
    apply div_nonneg
    · rw [Complex.normSq_eq_norm_sq]; linarith
    · positivity
  have e : levi u p = (√(L p))⁻¹ • Matrix.vecMulVec c (star c) +
      Matrix.diagonal ![(t : ℂ), 0] := by
    rw [levi_eq hp]
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Complex.real_smul]
    fin_cases i <;> fin_cases j
    · simp [c, t]
      rw [← Complex.mul_conj, ← Complex.mul_conj]
      field_simp
      ring
    · simp [c]
      field_simp
    · simp [c]
      field_simp
    · simp [c]
      field_simp
  rw [e]
  refine ((Matrix.posSemidef_vecMulVec_self_star c).smul (inv_nonneg.2 hs0.le)).add
    (Matrix.PosSemidef.diagonal ?_)
  intro i
  fin_cases i
  · change (0 : ℂ) ≤ (t : ℂ); exact_mod_cast ht
  · exact le_refl _

lemma D_R {p : ℂ × ℂ} (hp : p ∈ D) : p ∈ R :=
  ⟨norm_pos_iff.1 hp.1, neg_pos.2 (Real.log_neg hp.1 hp.2.1)⟩

lemma smooth {p : ℂ × ℂ} (hp : p ∈ R) : ContDiffAt ℝ ⊤ u p := by
  have h1 : ContDiffAt ℝ ⊤ (fun q : ℂ × ℂ => ‖q.1‖) p := contDiffAt_fst.norm ℝ hp.1
  have h2 : ContDiffAt ℝ ⊤ L p := (h1.log (norm_ne_zero_iff.2 hp.1)).neg
  have h3 : ContDiffAt ℝ ⊤ (fun q => √(L q)) p := h2.sqrt hp.2.ne'
  have h4 : ContDiffAt ℝ ⊤ (fun q : ℂ × ℂ => ‖q.2‖ ^ 2) p := contDiffAt_snd.norm_sq ℝ
  exact (h3.mul (contDiffAt_const.sub h4)).neg

lemma pole (w : ℂ) (hw : ‖w‖ < 1) : Tendsto u (𝓝[{p | p.1 ≠ 0}] (0, w)) atBot := by
  have h1 : Tendsto (fun p : ℂ × ℂ => ‖p.1‖) (𝓝[{p | p.1 ≠ 0}] (0, w)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun p : ℂ × ℂ => ‖p.1‖) (0, w) := by fun_prop
      have h := this.tendsto
      simp only [norm_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact norm_pos_iff.2 hp
  have h2 : Tendsto L (𝓝[{p | p.1 ≠ 0}] (0, w)) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  have h3 : Tendsto (fun p => √(L p)) (𝓝[{p | p.1 ≠ 0}] (0, w)) atTop :=
    Real.tendsto_sqrt_atTop.comp h2
  have h4 : Tendsto (fun p : ℂ × ℂ => 1 - ‖p.2‖ ^ 2) (𝓝[{p | p.1 ≠ 0}] (0, w))
      (𝓝 (1 - ‖w‖ ^ 2)) := by
    have : ContinuousAt (fun p : ℂ × ℂ => 1 - ‖p.2‖ ^ 2) (0, w) := by fun_prop
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have h5 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  exact tendsto_neg_atTop_atBot.comp (h3.atTop_mul_pos h5 h4)

lemma local_eq (a b : ℂ × ℂ → ℝ) (p : ℂ × ℂ) (ha : ContinuousAt a p) (hb : ContinuousAt b p)
    (h : b p < a p) : ma (fun q => max (a q) (b q)) p = ma a p := by
  have e : ∀ᶠ q in 𝓝 p, (fun q => ((max (a q) (b q) : ℝ) : ℂ)) =ᶠ[𝓝 q] fun q => (a q : ℂ) := by
    refine Filter.Eventually.eventually_nhds ?_
    filter_upwards [hb.eventually_lt ha h] with q hq
    rw [max_eq_left hq.le]
  have e2 : ∀ d, dzbar d (fun q => ((max (a q) (b q) : ℝ) : ℂ)) =ᶠ[𝓝 p]
      dzbar d fun q => (a q : ℂ) := by
    intro d
    filter_upwards [e] with q hq
    rw [dzbar, dzbar, hq.fderiv_eq]
  have : levi (fun q => max (a q) (b q)) p = levi a p := by
    ext i j
    rw [levi, levi, dz, dz, (e2 (dir j)).fderiv_eq]
  rw [ma, ma, this]

lemma P_sub {r s : ℝ} (hr : r < 1) (hs : 0 < s) (hs2 : s ^ 2 < 1 / 2) : P r s ⊆ D := by
  intro p hp
  refine ⟨hp.1, hp.2.1.trans hr, lt_trans ?_ hs2⟩
  exact pow_lt_pow_left₀ hp.2.2 (norm_nonneg _) two_ne_zero

lemma meas_u : Measurable u := by unfold OMA.S_mo_404695.u; fun_prop

lemma meas_P (r s : ℝ) : MeasurableSet (P r s) := by
  have h1 : Measurable fun p : ℂ × ℂ => ‖p.1‖ := by fun_prop
  have h2 : Measurable fun p : ℂ × ℂ => ‖p.2‖ := by fun_prop
  exact (measurableSet_lt measurable_const h1).inter
    ((measurableSet_lt h1 measurable_const).inter (measurableSet_lt h2 measurable_const))

lemma P_sub_ball {r s : ℝ} : P r s ⊆ Metric.ball 0 r ×ˢ Metric.ball 0 s := fun p hp =>
  ⟨by simpa using hp.2.1, by simpa using hp.2.2⟩

lemma vol_P (r s : ℝ) : volume (P r s) < ⊤ := by
  refine (measure_mono P_sub_ball).trans_lt ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top

lemma fin_mass {r s : ℝ} (hr0 : 0 < r) (hr : r < 1) (hs : 0 < s) (hs2 : s ^ 2 < 1 / 2) (j : ℕ) :
    ∫⁻ p in P r s ∩ {p | -(j : ℝ) < u p}, ENNReal.ofReal (ma u p) < ⊤ := by
  have hlr : 0 < -Real.log r := neg_pos.2 (Real.log_neg hr0 hr)
  set C : ℝ := 1 / (16 * Real.exp (-(4 * (j : ℝ) ^ 2)) ^ 2 * (-Real.log r)) with hC
  have hb : ∀ p ∈ P r s ∩ {p | -(j : ℝ) < u p}, ENNReal.ofReal (ma u p) ≤ ENNReal.ofReal C := by
    rintro p ⟨hp, hj⟩
    have hD := P_sub hr hs hs2 hp
    have hR := D_R hD
    apply ENNReal.ofReal_le_ofReal
    rw [ma_eq hR, hC]
    have hj' : √(L p) * (1 - ‖p.2‖ ^ 2) < j := by
      have : -(j : ℝ) < -(√(L p) * (1 - ‖p.2‖ ^ 2)) := hj
      linarith
    have hw : ‖p.2‖ ^ 2 < 1 / 2 := hD.2.2
    have h1 : √(L p) < 2 * j := by nlinarith [Real.sqrt_nonneg (L p)]
    have h2 : L p < 4 * (j : ℝ) ^ 2 := by
      have := Real.sq_sqrt hR.2.le
      nlinarith [Real.sqrt_nonneg (L p)]
    have h3 : Real.exp (-(4 * (j : ℝ) ^ 2)) ≤ ‖p.1‖ := by
      rw [← Real.exp_log hp.1]
      apply Real.exp_le_exp.2
      have : L p = -Real.log ‖p.1‖ := rfl
      linarith
    have h4 : -Real.log r ≤ L p := neg_le_neg (Real.log_le_log hp.1 hp.2.1.le)
    have h5 : (0 : ℝ) ≤ ‖p.2‖ ^ 2 := by positivity
    apply div_le_div₀ (by norm_num) (by linarith) (by positivity)
    gcongr
  calc _ ≤ ∫⁻ _ in P r s ∩ {p | -(j : ℝ) < u p}, ENNReal.ofReal C :=
        setLIntegral_mono measurable_const hb
    _ = ENNReal.ofReal C * volume (P r s ∩ {p | -(j : ℝ) < u p}) := by
        rw [setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((measure_mono Set.inter_subset_left).trans_lt (vol_P r s))

/-- Annuli. -/
def An (m : ℕ) : Set ℂ := Metric.ball 0 (Real.exp (-(m : ℝ))) \ Metric.ball 0 (Real.exp (-((m : ℝ) + 1)))

lemma mem_An {m : ℕ} {z : ℂ} : z ∈ An m ↔ ‖z‖ < Real.exp (-(m : ℝ)) ∧ Real.exp (-((m : ℝ) + 1)) ≤ ‖z‖ := by
  simp [An]

lemma vol_An (m : ℕ) : volume (An m) =
    ENNReal.ofReal (Real.exp (-(m : ℝ)) ^ 2 * (1 - Real.exp (-1) ^ 2) * Real.pi) := by
  have hle : Real.exp (-((m : ℝ) + 1)) ≤ Real.exp (-(m : ℝ)) := Real.exp_le_exp.2 (by linarith)
  rw [An, measure_diff (Metric.ball_subset_ball hle) measurableSet_ball.nullMeasurableSet
    measure_ball_lt_top.ne, Complex.volume_ball, Complex.volume_ball]
  have e : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x ^ 2 * (NNReal.pi : ENNReal) =
      ENNReal.ofReal (x ^ 2 * Real.pi) := by
    intro x hx
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hx]
    congr 1
    exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm
  rw [e _ (Real.exp_pos _).le, e _ (Real.exp_pos _).le, ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  rw [show -((m : ℝ) + 1) = -(m : ℝ) + -1 by ring, Real.exp_add]
  ring

lemma inf_mass {r s : ℝ} (hr0 : 0 < r) (hr : r < 1) (hs : 0 < s) (hs2 : s ^ 2 < 1 / 2) :
    ∫⁻ p in P r s, ENNReal.ofReal (ma u p) = ⊤ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (-Real.log r)
  have hMr : Real.exp (-(M : ℝ)) < r := by
    rw [← Real.exp_log hr0]
    exact Real.exp_lt_exp.2 (by linarith)
  let A : ℕ → Set (ℂ × ℂ) := fun m => An (M + m) ×ˢ Metric.ball 0 s
  have hA : ∀ m, MeasurableSet (A m) := fun m =>
    (measurableSet_ball.diff measurableSet_ball).prod measurableSet_ball
  have hsub : ∀ m, A m ⊆ P r s := by
    rintro m ⟨z, w⟩ ⟨hz, hw⟩
    obtain ⟨h1, h2⟩ := mem_An.1 hz
    refine ⟨(Real.exp_pos _).trans_le h2, h1.trans (lt_of_le_of_lt ?_ hMr), by simpa using hw⟩
    apply Real.exp_le_exp.2
    push_cast
    have : (0 : ℝ) ≤ m := by positivity
    linarith
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    have key : ∀ i j : ℕ, i < j → Disjoint (A i) (A j) := by
      intro i j hij
      rw [Set.disjoint_left]
      rintro ⟨z, w⟩ ⟨hz, -⟩ ⟨hz', -⟩
      have h1 := (mem_An.1 hz).2
      have h2 := (mem_An.1 hz').1
      have h3 := Real.exp_lt_exp.1 (h1.trans_lt h2)
      push_cast at h3
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      linarith
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  set κ : ℝ := (1 - 2 * s ^ 2) / 16 * (1 - Real.exp (-1) ^ 2) * Real.pi with hκ
  have hκ0 : 0 < κ := by
    have h1 : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    have h2 : 0 < 1 - Real.exp (-1) ^ 2 := by nlinarith [Real.exp_pos (-1)]
    have h3 : 0 < 1 - 2 * s ^ 2 := by linarith
    positivity
  have hlow : ∀ m : ℕ, ENNReal.ofReal (κ * (1 / ((M + m : ℕ) + 1 : ℝ))) * volume (Metric.ball (0 : ℂ) s) ≤
      ∫⁻ p in A m, ENNReal.ofReal (ma u p) := by
    intro m
    set k := M + m with hk
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hb : ∀ p ∈ A m, ENNReal.ofReal ((1 - 2 * s ^ 2) / (16 * Real.exp (-(k : ℝ)) ^ 2 * (k + 1))) ≤
        ENNReal.ofReal (ma u p) := by
      intro p hp
      have hP := hsub m hp
      have hR := D_R (P_sub hr hs hs2 hP)
      apply ENNReal.ofReal_le_ofReal
      rw [ma_eq hR]
      obtain ⟨h1, h2⟩ := mem_An.1 hp.1
      have h3 : L p ≤ k + 1 := by
        have := Real.log_le_log (Real.exp_pos _) h2
        rw [Real.log_exp] at this
        have e : L p = -Real.log ‖p.1‖ := rfl
        linarith
      have h4 : ‖p.2‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hP.2.2.le 2
      have h5 : ‖p.1‖ ^ 2 ≤ Real.exp (-(k : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1.le 2
      have h6 := hP.1
      have h7 := hR.2
      apply div_le_div₀ (by linarith) (by linarith) (by positivity)
      gcongr
    calc _ = ENNReal.ofReal ((1 - 2 * s ^ 2) / (16 * Real.exp (-(k : ℝ)) ^ 2 * (k + 1))) * volume (A m) := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, vol_An, ← mul_assoc, ← ENNReal.ofReal_mul]
          · congr 2
            have := (Real.exp_pos (-(k : ℝ))).ne'
            rw [hκ, ← hk]
            field_simp
          · have : 0 < 1 - 2 * s ^ 2 := by linarith
            positivity
      _ = ∫⁻ _ in A m, ENNReal.ofReal ((1 - 2 * s ^ 2) / (16 * Real.exp (-(k : ℝ)) ^ 2 * (k + 1))) := by
          rw [setLIntegral_const]
      _ ≤ _ := setLIntegral_mono' (hA m) hb
  have hsum : ∑' m : ℕ, ENNReal.ofReal (κ * (1 / ((M + m : ℕ) + 1 : ℝ))) = ⊤ := by
    by_contra hne
    have h1 : Summable fun m : ℕ => κ * (1 / ((M + m : ℕ) + 1 : ℝ)) := by
      have := ENNReal.summable_toReal hne
      refine this.congr fun m => ENNReal.toReal_ofReal (by positivity)
    have h2 : Summable fun m : ℕ => (1 / (((m + (M + 1) : ℕ)) : ℝ)) := by
      refine ((summable_mul_left_iff hκ0.ne').1 h1).congr fun m => ?_
      push_cast
      congr 1
      ring
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (f := fun m : ℕ => 1 / (m : ℝ)) (M + 1)).1 h2)
  rw [eq_top_iff]
  calc ⊤ = ∑' m : ℕ, ENNReal.ofReal (κ * (1 / ((M + m : ℕ) + 1 : ℝ))) * volume (Metric.ball (0 : ℂ) s) := by
        rw [ENNReal.tsum_mul_right, hsum, ENNReal.top_mul (Metric.measure_ball_pos _ _ hs).ne']
    _ ≤ ∑' m, ∫⁻ p in A m, ENNReal.ofReal (ma u p) := ENNReal.tsum_le_tsum hlow
    _ = ∫⁻ p in ⋃ m, A m, ENNReal.ofReal (ma u p) := (lintegral_iUnion hA hdisj _).symm
    _ ≤ _ := lintegral_mono_set (Set.iUnion_subset hsub)

lemma lim_mass {r s : ℝ} (hr0 : 0 < r) (hr : r < 1) (hs : 0 < s) (hs2 : s ^ 2 < 1 / 2) :
    Tendsto (fun j : ℕ => ∫⁻ p in P r s ∩ {p | -(j : ℝ) < u p}, ENNReal.ofReal (ma u p))
        atTop (𝓝 ⊤) := by
  have hmono : Monotone fun j : ℕ => P r s ∩ {p | -(j : ℝ) < u p} := by
    intro i j hij p hp
    have h1 : (i : ℝ) ≤ j := by exact_mod_cast hij
    have h2 : -(i : ℝ) < u p := hp.2
    exact ⟨hp.1, show -(j : ℝ) < u p by linarith⟩
  have hU : ⋃ j : ℕ, P r s ∩ {p | -(j : ℝ) < u p} = P r s := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, exists_and_left, and_iff_left_iff_imp]
    intro _
    obtain ⟨j, hj⟩ := exists_nat_gt (-u p)
    exact ⟨j, by linarith⟩
  have hm : ∀ j : ℕ, MeasurableSet (P r s ∩ {p | -(j : ℝ) < u p}) := fun j =>
    (meas_P r s).inter (measurableSet_lt measurable_const meas_u)
  have := tendsto_measure_iUnion_atTop (μ := volume.withDensity fun p => ENNReal.ofReal (ma u p)) hmono
  rw [hU, withDensity_apply _ (meas_P r s), inf_mass hr0 hr hs hs2] at this
  refine this.congr fun j => ?_
  simp only [Function.comp, withDensity_apply _ (hm j)]

end W404695

open W404695 in
theorem OMA.solution : type_of% @OMA.S_mo_404695.main := by
  refine ⟨fun p hp => ?_, pole, local_eq, fun r s hr0 hr hs hs2 =>
    ⟨fun j => ?_, fin_mass hr0 hr hs hs2, lim_mass hr0 hr hs hs2⟩, ?_⟩
  · have hR := D_R hp
    refine ⟨smooth hR, psd hR hp.2.2.le, ma_eq hR, ?_⟩
    rw [ma_eq hR]
    have h1 := hp.1
    have h2 := hR.2
    have h3 := hp.2.2
    apply div_pos (by linarith) (by positivity)
  · refine setLIntegral_congr_fun ((meas_P r s).inter (measurableSet_lt measurable_const meas_u)) ?_
    rintro p ⟨hp, hj⟩
    change ENNReal.ofReal _ = ENNReal.ofReal _
    rw [local_eq u (fun _ => -(j : ℝ)) p (smooth (D_R (P_sub hr hs hs2 hp))).continuousAt
      continuousAt_const hj]
  · rintro ⟨μ, hμ, h⟩
    have hs2 : ((1 : ℝ) / 2) ^ 2 < 1 / 2 := by norm_num
    have h1 := h (P (1 / 2) (1 / 2)) (P_sub (by norm_num) (by norm_num) hs2) (meas_P _ _)
    rw [inf_mass (by norm_num) (by norm_num) (by norm_num) hs2] at h1
    have h2 : μ (Metric.closedBall (0 : ℂ × ℂ) (1 / 2)) < ⊤ :=
      (isCompact_closedBall _ _).measure_lt_top
    refine absurd (h1 ▸ (measure_mono ?_).trans_lt h2) (lt_irrefl _)
    intro p hp
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le hp.2.1.le hp.2.2.le
