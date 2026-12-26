import OMAStatements.S_mo_449019

open Set Filter MeasureTheory Real
open scoped Topology ContDiff ENNReal NNReal

namespace OMA.S_mo_449019

section

-- Credit: @asieke
/-!
The key observation is a conservation law for a family of currents.
For any target vector w, b = (Df)⁻¹ w is divergence free and is a Lorentz
gradient with constant Lorentz square. Testing b and a translate with the
exponential of a difference quotient gives the same conservation law for
b weighted by any exponential of a linear form on b. Approximation and a
second integration in w turn these identities into the vanishing of every
second directional derivative of f. This does not require time orientation.

The first part develops the weak Piola identity by exact cancellation on
a finite-difference grid. For the background reduction to wave and eikonal
equations see also the earlier notes by @para1lel and @alinamuliak.
-/

abbrev V (d : ℕ) := Fin (d+1) → ℝ
abbrev Perm (d : ℕ) := Equiv.Perm (Fin (d+1))
variable {d : ℕ}

noncomputable def unitV (i : Fin (d+1)) : V d := Pi.single i 1

/-- Location just before the j-th step, with the first step omitted. -/
noncomputable def pre (v : V d → V d) (σ : Perm d) (j : Fin (d+1)) : V d :=
  ∑ k, if k ≠ 0 ∧ k < j then v (unitV (σ k)) else 0

noncomputable def before (v : V d → V d) (σ : Perm d) (j : Fin (d+1)) : V d :=
  ∑ k, if k < j then v (unitV (σ k)) else 0

lemma pre_add (v : V d → V d) (σ : Perm d) {j : Fin (d+1)} (hj : j ≠ 0) :
    pre v σ j + v (unitV (σ 0)) = before v σ j := by
  unfold pre before
  conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0)]
  rw [if_pos (Fin.pos_of_ne_zero hj)]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0)]
  simp only [ne_eq, not_true_eq_false, false_and, if_false, add_zero]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  simp [show k ≠ 0 from (Finset.mem_erase.mp hk).1]

lemma pre_swap (v : V d → V d) (σ : Perm d) {i j : Fin (d+1)} (h : j ≤ i) :
    pre v (σ * Equiv.swap 0 i) j = pre v σ j := by
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hk : k ≠ 0 ∧ k < j
  · simp only [if_pos hk, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk.1
      (ne_of_lt (hk.2.trans_le h))]
  · simp only [if_neg hk]

lemma before_swap (v : V d → V d) (σ : Perm d) {i j : Fin (d+1)} (h : i < j) :
    before v (σ * Equiv.swap 0 i) j = before v σ j := by
  unfold before
  conv_rhs => rw [← Equiv.sum_comp (Equiv.swap 0 i)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hh : Equiv.swap 0 i k < j ↔ k < j := by
    by_cases hk : k = 0
    · subst k; simp [h, (Fin.zero_le i).trans_lt h]
    by_cases hi : k = i
    · subst k; simp [h, (Fin.zero_le i).trans_lt h]
    rw [Equiv.swap_apply_of_ne_of_ne hk hi]
  simp only [hh, Equiv.Perm.mul_apply]

end

section

variable {d : ℕ} (v : V d → V d) (F : V d → V d) (σ : Perm d)

noncomputable def inc (m : ℕ) (x : V d) (j : Fin (d+1)) : ℝ :=
  let y := x + if j.val < m then pre v σ j else before v σ j
  F (y + v (unitV (σ j))) j - F y j

noncomputable def face (m : ℕ) (x : V d) :=
  F x 0 * ∏ j ∈ Finset.univ.erase 0, inc v F σ m x j

lemma inc_swap (x : V d) {i j : Fin (d+1)} (hj : j ≠ 0) (hji : j ≠ i) (m : ℕ)
    (hm : i.val ≤ m) (hm' : m ≤ i.val + 1) :
    inc v F (σ * Equiv.swap 0 i) m x j = inc v F σ i.val x j := by
  rcases lt_or_gt_of_ne hji with h | h
  · simp only [inc, if_pos (show j.val < m by omega), if_pos (show j.val < i.val from h),
      pre_swap v σ h.le, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hj hji]
  · simp only [inc, if_neg (show ¬j.val < m by omega), if_neg (show ¬j.val < i.val by omega),
      before_swap v σ h, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hj hji]

lemma inc_diff (x : V d) {i : Fin (d+1)} (hi : i ≠ 0) :
    inc v F (σ * Equiv.swap 0 i) (i.val+1) x i - inc v F (σ * Equiv.swap 0 i) i.val x i =
      inc v F σ (i.val+1) x i - inc v F σ i.val x i := by
  simp only [inc, Nat.lt_succ_self, if_true, lt_self_iff_false, if_false,
    ← pre_add v _ hi, pre_swap v σ le_rfl, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  simp only [← add_assoc]
  rw [add_right_comm _ (v (unitV (σ i))) (v (unitV (σ 0)))]
  ring

lemma face_diff (x : V d) {i : Fin (d+1)} (hi : i ≠ 0) :
    face v F (σ * Equiv.swap 0 i) (i.val+1) x - face v F (σ * Equiv.swap 0 i) i.val x =
      face v F σ (i.val+1) x - face v F σ i.val x := by
  let s := (Finset.univ.erase (0:Fin (d+1))).erase i
  have prod_eq (τ : Perm d) (m : ℕ) (hm : i.val ≤ m) (hm' : m ≤ i.val + 1)
      (ht : τ = σ ∨ τ = σ * Equiv.swap 0 i) :
      face v F τ m x = F x 0 * ((∏ j ∈ s, inc v F σ i.val x j) * inc v F τ m x i) := by
    unfold face
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
    congr 2
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hji := (Finset.mem_erase.mp hj).1
    have hj' := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    rcases ht with rfl | rfl
    · unfold inc
      simp only [show j.val < m ↔ j.val < i.val by omega]
    · exact inc_swap v F σ x hj' hji m hm hm'
  rw [prod_eq _ _ (Nat.le_succ _) le_rfl (.inr rfl), prod_eq _ _ le_rfl (Nat.le_succ _) (.inr rfl),
    prod_eq _ _ (Nat.le_succ _) le_rfl (.inl rfl), prod_eq _ _ le_rfl (Nat.le_succ _) (.inl rfl),
    ← mul_sub, ← mul_sub, inc_diff v F σ x hi, mul_sub, mul_sub]

end

section

variable {d : ℕ} (v : V d → V d) (F : V d → V d) (σ : Perm d)

noncomputable def eps : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)

lemma cancel_pair {i : Fin (d+1)} (hi : i ≠ 0) (a : Perm d → ℝ)
    (h : ∀ τ, a (τ * Equiv.swap 0 i) = a τ) : (∑ τ, eps τ * a τ) = 0 := by
  have hneg (τ : Perm d) : eps (τ * Equiv.swap 0 i) = -eps τ := by
    simp [eps, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (Ne.symm hi)]
  have hh := Equiv.sum_comp (Equiv.mulRight (Equiv.swap 0 i)) (fun τ => eps τ * a τ)
  simp only [Equiv.coe_mulRight, hneg, h, neg_mul, Finset.sum_neg_distrib] at hh
  linarith

lemma face_int (hc : Continuous F) (hs : HasCompactSupport (fun x => F x 0)) (m : ℕ) :
    Integrable (face v F σ m) := by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold face inc
    fun_prop
  · exact hs.mul_right

lemma sum_face (hc : Continuous F) (hs : HasCompactSupport (fun x => F x 0))
    {m : ℕ} (hm : 1 ≤ m) (hn : m ≤ d+1) :
    (∑ τ, eps τ * ∫ x, face v F τ m x) = ∑ τ, eps τ * ∫ x, face v F τ 1 x := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    let i : Fin (d+1) := ⟨m,hn⟩
    have hi : i ≠ 0 := fun h => by
      have e : m = 0 := congrArg Fin.val h
      omega
    rw [← ih (by omega), ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    apply cancel_pair hi
    intro τ
    rw [← integral_sub (face_int _ _ _ hc hs _) (face_int _ _ _ hc hs _),
      ← integral_sub (face_int _ _ _ hc hs _) (face_int _ _ _ hc hs _)]
    exact integral_congr_ae (Eventually.of_forall fun x => face_diff v F τ x hi)

end

section

variable {d : ℕ} (v : V d → V d) (F : V d → V d) (σ : Perm d)

lemma inc_integral (hc : Continuous F) (hs : HasCompactSupport (fun x => F x 0)) :
    (∫ x, ∏ j, inc v F σ 0 x j) =
      (∫ x, face v F σ (d+1) x) - ∫ x, face v F σ 1 x := by
  let u := v (unitV (σ 0))
  rw [← integral_add_right_eq_self (face v F σ (d+1)) u,
    ← integral_sub ((face_int v F σ hc hs _).comp_add_right u) (face_int v F σ hc hs 1)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h j (hj : j ∈ Finset.univ.erase (0:Fin (d+1))) :
      inc v F σ (d+1) (x+u) j = inc v F σ 0 x j := by
    have hj' := (Finset.mem_erase.mp hj).1
    simp only [inc, if_pos j.isLt, Nat.not_lt_zero, if_false, ← pre_add v σ hj', u]
    rw [add_right_comm x _ (pre v σ j), add_assoc x (pre v σ j)]
  have h' j (hj : j ∈ Finset.univ.erase (0:Fin (d+1))) :
      inc v F σ 1 x j = inc v F σ 0 x j := by
    have hj' : 0 < j.val := Fin.pos_of_ne_zero (Finset.mem_erase.mp hj).1
    simp only [inc, if_neg (show ¬ j.val < 1 by omega), Nat.not_lt_zero, if_false]
  have h0 : inc v F σ 0 x 0 = F (x + u) 0 - F x 0 := by
    simp [inc, before, u]
  dsimp only [face]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ 0), h0,
    Finset.prod_congr rfl h, Finset.prod_congr rfl h']
  ring

lemma discrete_zero (hc : Continuous F) (hs : HasCompactSupport (fun x => F x 0)) :
    (∑ τ, eps τ * ∫ x, ∏ j, inc v F τ 0 x j) = 0 := by
  simp only [inc_integral v F _ hc hs, mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (sum_face v F hc hs (Nat.succ_pos d) le_rfl)

end

section

variable {d : ℕ} {F : V d → V d} (σ : Perm d)

noncomputable def stepV (t : ℝ) : V d → V d := fun v => t • v

lemma unit_bound (i : Fin (d+1)) : ‖unitV i‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  by_cases h : j = i <;> simp [unitV, h]

lemma before_scale (t : ℝ) (j : Fin (d+1)) :
    before (stepV t) σ j = t • before id σ j := by
  unfold before
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by simp [stepV, smul_ite]

lemma inc_tendsto {x : V d} (hx : DifferentiableAt ℝ F x) (j : Fin (d+1)) :
    Tendsto (fun t : ℝ => t⁻¹ * inc (stepV t) F σ 0 x j) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ F x (unitV (σ j)) j)) := by
  let a := before id σ j
  let b := unitV (σ j)
  have h (v : V d) := (hx.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
  have he := (h (a+b)).sub (h a)
  rw [map_add, add_sub_cancel_left] at he
  have hh := (continuous_apply j).continuousAt.tendsto.comp he
  refine hh.congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, inc, Nat.not_lt_zero,
    if_false, before_scale, a, b, smul_add, stepV, ← add_assoc]
  ring

lemma inc_bound {K : ℝ≥0} (hf : LipschitzWith K F) (x : V d) (j : Fin (d+1))
    {t : ℝ} (ht : t ≠ 0) : ‖t⁻¹ * inc (stepV t) F σ 0 x j‖ ≤ K := by
  let y := x + before (stepV t) σ j
  let u := t • unitV (σ j)
  have he : inc (stepV t) F σ 0 x j = (F (y + u) - F y) j := by
    simp [inc, stepV, y, u]
  rw [he, norm_mul, norm_inv]
  refine (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans (hf.norm_sub_le _ _))
    (by positivity)).trans ?_
  rw [add_sub_cancel_left, show u = t • unitV (σ j) from rfl, norm_smul]
  calc
    _ ≤ ‖t‖⁻¹ * (K * (‖t‖ * 1)) := by gcongr; exact unit_bound _
    _ = _ := by field_simp

end

section

variable {d : ℕ}

def window (s : Set (V d)) (a : V d) : Set (V d) :=
  (fun p : V d × ℝ => p.1 - p.2 • a) '' (s ×ˢ Icc (-1:ℝ) 1)

lemma window_compact {s : Set (V d)} (h : IsCompact s) (a : V d) :
    IsCompact (window s a) :=
  (h.prod isCompact_Icc).image (by fun_prop)

lemma in_window {s : Set (V d)} {a x : V d} {t : ℝ}
    (ht : t ∈ Icc (-1:ℝ) 1) (hx : x + t • a ∈ s) : x ∈ window s a :=
  ⟨(x + t • a,t), ⟨hx,ht⟩, add_sub_cancel_right _ _⟩

lemma in_window_zero {s : Set (V d)} {a x : V d} (hx : x ∈ s) :
    x ∈ window s a := in_window (t := 0) (by constructor <;> norm_num) (by simpa)

lemma compact_dct {s : Set (V d)} (hs : IsCompact s)
    {α : Type} {l : Filter α} [l.IsCountablyGenerated]
    {F : α → V d → ℝ} {f : V d → ℝ} (C : ℝ)
    (hm : ∀ᶠ t in l, AEStronglyMeasurable (F t) volume)
    (hb : ∀ᶠ t in l, ∀ᵐ x, ‖F t x‖ ≤ C ∧ (x ∉ s → F t x = 0))
    (ht : ∀ᵐ x, Tendsto (fun t => F t x) l (𝓝 (f x))) :
    Tendsto (fun t => ∫ x, F t x) l (𝓝 (∫ x, f x)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (s.indicator (fun _ => C)) hm ?_ ?_ ht
  · filter_upwards [hb] with t hh
    filter_upwards [hh] with x hx
    by_cases h : x ∈ s
    · simpa [h] using hx.1
    · simp [h,hx.2 h]
  · exact (integrableOn_const hs.measure_lt_top.ne).integrable_indicator hs.measurableSet

lemma small : ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 ∧ t ∈ Icc (-1:ℝ) 1 :=
  Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (Icc_mem_nhds (by norm_num) zero_lt_one))

end

section

variable {d : ℕ} {F : V d → V d} {K : ℝ≥0} (σ : Perm d)

lemma compact_integrable {E : Type} [TopologicalSpace E] [T2Space E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {s : Set E} (hs : IsCompact s) {f : E → ℝ} (C : ℝ)
    (hm : AEStronglyMeasurable f μ)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C ∧ (x ∉ s → f x = 0)) :
    Integrable f μ := by
  have hi : Integrable (s.indicator (fun _ => C)) μ :=
    (integrableOn_const hs.measure_lt_top.ne).integrable_indicator hs.measurableSet
  refine hi.mono' hm ?_
  filter_upwards [hb] with x hx
  by_cases h : x ∈ s
  · simpa [h] using hx.1
  · simp [h,hx.2 h]

noncomputable def entry (F : V d → V d) (x : V d) :=
  ∏ j, fderiv ℝ F x (unitV (σ j)) j

lemma entry_int (hf : LipschitzWith K F) (hs : HasCompactSupport (fun x => F x 0)) :
    Integrable (entry σ F) := by
  refine compact_integrable hs.isCompact ((K:ℝ)^(d+1)) ?_ ?_
  · have he := measurable_fderiv ℝ F
    unfold entry
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  filter_upwards [hf.ae_differentiableAt] with x hx
  constructor
  · unfold entry
    rw [norm_prod]
    simpa using Finset.prod_le_prod (s := Finset.univ)
      (fun j _ => norm_nonneg (fderiv ℝ F x (unitV (σ j)) j))
      (fun j _ => show ‖fderiv ℝ F x (unitV (σ j)) j‖ ≤ (K:ℝ) from
        (norm_le_pi_norm _ _).trans (((fderiv ℝ F x).le_opNorm _).trans
          ((mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hf) (unit_bound _)
            (norm_nonneg _) K.coe_nonneg).trans (mul_one _).le)))
  · intro h
    have he := fderiv_of_notMem_tsupport ℝ h
    rw [fderiv_apply hx 0] at he
    exact Finset.prod_eq_zero (Finset.mem_univ 0)
      (congrArg (fun a : V d →L[ℝ] ℝ => a (unitV (σ 0))) he)

lemma entry_limit (hf : LipschitzWith K F) (hs : HasCompactSupport (fun x => F x 0)) :
    Tendsto (fun t : ℝ => ∫ x, ∏ j, t⁻¹ * inc (stepV t) F σ 0 x j) (𝓝[≠] 0)
      (𝓝 (∫ x, entry σ F x)) := by
  refine compact_dct (window_compact hs.isCompact (unitV (σ 0))) ((K:ℝ)^(d+1)) ?_ ?_ ?_
  · refine Eventually.of_forall fun t => Continuous.aestronglyMeasurable ?_
    have hc := hf.continuous
    unfold inc
    fun_prop
  · filter_upwards [small] with t ht
    refine Eventually.of_forall fun x => ⟨?_,?_⟩
    · rw [norm_prod]
      simpa using Finset.prod_le_prod (s := Finset.univ)
        (fun j _ => norm_nonneg _) (fun j _ => inc_bound σ hf x j ht.1)
    · intro h
      have h0 : F x 0 = 0 := (notMem_tsupport_iff_eventuallyEq.mp
        (mt in_window_zero h)).eq_of_nhds
      have h1 : F (x + t • unitV (σ 0)) 0 = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp (mt (in_window ht.2) h)).eq_of_nhds
      apply Finset.prod_eq_zero (Finset.mem_univ 0)
      simp [inc, before, stepV,h0,h1]
  · filter_upwards [hf.ae_differentiableAt] with x hx
    exact tendsto_finsetProd _ fun j _ => inc_tendsto σ hx j

end

section

variable {d : ℕ}

/-- Null Lagrangian identity, requiring compact support in just one row. -/
lemma jac_zero {F : V d → V d} {K : ℝ≥0} (hf : LipschitzWith K F)
    (hs : HasCompactSupport (fun x => F x 0)) :
    (∫ x, LinearMap.det (fderiv ℝ F x).toLinearMap) = 0 := by
  have hd x : LinearMap.det (fderiv ℝ F x).toLinearMap =
      ∑ σ, eps σ * entry σ F x := by
    rw [← LinearMap.det_toMatrix', ← Matrix.det_transpose, Matrix.det_apply']
    rfl
  simp only [hd]
  rw [integral_finsetSum _ (fun σ _ => (entry_int σ hf hs).const_mul _)]
  simp only [integral_const_mul]
  have hh : Tendsto
      (fun t : ℝ => ∑ σ, eps σ * ∫ x, ∏ j, t⁻¹ * inc (stepV t) F σ 0 x j)
      (𝓝[≠] 0) (𝓝 (∑ σ, eps σ * ∫ x, entry σ F x)) :=
    tendsto_finsetSum _ fun σ _ => (entry_limit σ hf hs).const_mul _
  refine tendsto_nhds_unique hh ?_
  have hz (t : ℝ) : (∑ σ, eps σ * ∫ x, ∏ j, t⁻¹ * inc (stepV t) F σ 0 x j) = 0 := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, integral_const_mul]
    simp_rw [mul_left_comm (eps _)]
    rw [← Finset.mul_sum, discrete_zero _ _ hf.continuous hs, mul_zero]
  simp only [hz]
  exact tendsto_const_nhds

lemma fix_vector {w : V d} (hw : w ≠ 0) :
    ∃ L : V d ≃ₗ[ℝ] V d, L w = unitV 0 := by
  have he : unitV (0:Fin (d+1)) ≠ 0 := fun h => by
    have e := congrFun h 0
    simp [unitV] at e
  let s := LinearEquiv.toSpanNonzeroSingleton ℝ (V d) w hw
  let t := LinearEquiv.toSpanNonzeroSingleton ℝ (V d) _ he
  obtain ⟨L,hL⟩ := Submodule.exists_linearEquiv_restrict_eq (s.symm.trans t)
  refine ⟨L, ?_⟩
  have h := hL (s 1)
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h
  simpa [s,t] using h.symm

end

section

variable {d : ℕ}

noncomputable def form (w : V d) : V d →L[ℝ] ℝ :=
  (-w 0) • ContinuousLinearMap.proj 0 +
    ∑ i : Fin d, w i.succ • ContinuousLinearMap.proj i.succ

lemma form_apply (w u : V d) : form w u = minkowski u w := by
  simp [form,minkowski,mul_comm]

lemma form_symm (u w : V d) : form w u = form u w := by
  simp [form_apply,minkowski,mul_comm]

lemma form_unit (w : V d) (i : Fin (d+1)) :
    form w (unitV i) = if i = 0 then -w i else w i := by
  cases i using Fin.cases with
  | zero => simp [form_apply,minkowski,unitV]
  | succ i => simp [form_apply,minkowski,unitV,Pi.single_apply]

/-- This expression for the inverse extends continuously to all matrices. -/
noncomputable def back (A : V d →L[ℝ] V d) (w : V d) : V d :=
  fun i => if i = 0 then -form w (A (unitV i)) else form w (A (unitV i))

lemma back_cont :
    Continuous (fun p : (V d →L[ℝ] V d) × V d => back p.1 p.2) := by
  refine continuous_pi fun i => ?_
  by_cases h : i = 0 <;> simp only [back,h,if_true,if_false,form_apply,minkowski] <;> fun_prop

lemma left_back {A : V d →L[ℝ] V d} (ha : IsProperLorentz A) (v : V d) :
    back A (A v) = v := by
  ext i
  have hh : form (A v) (A (unitV i)) = form v (unitV i) := by
    rw [form_apply,form_apply,ha.1]
  simp only [back,hh,form_unit]
  split <;> simp

lemma right_back {A : V d →L[ℝ] V d} (ha : IsProperLorentz A) (v : V d) :
    A (back A v) = v := by
  have hi : Function.Injective A := Function.LeftInverse.injective (left_back ha)
  have hs : Function.Surjective A := LinearMap.injective_iff_surjective (f := A.toLinearMap) |>.mp hi
  obtain ⟨u,rfl⟩ := hs v
  rw [left_back ha]

lemma pairing {A : V d →L[ℝ] V d} (ha : IsProperLorentz A) (v w : V d) :
    form w (A v) = form (back A w) v := by
  rw [form_apply,form_apply,← ha.1 v (back A w), right_back ha]

end

section

variable {d : ℕ}

noncomputable def row (l : V d →ₗ[ℝ] ℝ) (A : V d →ₗ[ℝ] V d) : V d →ₗ[ℝ] V d :=
  LinearMap.pi fun i => if i = 0 then l else (LinearMap.proj i).comp A

lemma row_apply (l : V d →ₗ[ℝ] ℝ) (A : V d →ₗ[ℝ] V d) (v : V d) (i : Fin (d+1)) :
    row l A v i = if i = 0 then l v else A v i := by
  by_cases hi : i = 0 <;> simp [row,hi]

lemma row_zero (A : V d →ₗ[ℝ] V d) : LinearMap.det (row 0 A) = 0 := by
  rw [← LinearMap.det_toMatrix']
  exact Matrix.det_eq_zero_of_row_eq_zero 0 fun j => by
    simp [LinearMap.toMatrix'_apply,row_apply]

lemma row_id (l : V d →ₗ[ℝ] ℝ) :
    LinearMap.det (row l LinearMap.id) = l (unitV 0) := by
  rw [← LinearMap.det_toMatrix', Matrix.det_of_isUpperTriangular]
  · rw [Finset.prod_eq_single 0]
    · simp [LinearMap.toMatrix'_apply,row_apply,unitV]
    · intro i _ hi
      simp [LinearMap.toMatrix'_apply,row_apply,hi]
    · simp
  · intro i j h
    change j < i at h
    have hi := ne_of_gt ((Fin.zero_le _).trans_lt h)
    simp [LinearMap.toMatrix'_apply,row_apply,hi,ne_of_gt h]

lemma row_det {A : V d →L[ℝ] V d} (ha : IsProperLorentz A)
    (l : V d →ₗ[ℝ] ℝ) (L : V d ≃ₗ[ℝ] V d) {w : V d} (hw : L w = unitV 0) :
    LinearMap.det (row l (L.toLinearMap.comp A.toLinearMap)) =
      LinearMap.det L.toLinearMap * l (back A w) := by
  let B := LinearEquiv.ofBijective A.toLinearMap
    ⟨Function.LeftInverse.injective (left_back ha), Function.RightInverse.surjective (right_back ha)⟩
  let M := B.trans L
  have he : M.symm (unitV 0) = back A w := by
    apply M.injective
    rw [LinearEquiv.apply_symm_apply]
    change unitV 0 = L (A (back A w))
    rw [right_back ha, hw]
  have hr : row l (L.toLinearMap.comp A.toLinearMap) =
      (row (l.comp M.symm.toLinearMap) LinearMap.id).comp (L.toLinearMap.comp A.toLinearMap) := by
    apply LinearMap.ext
    intro v
    funext i
    change row l M.toLinearMap v i = row (l.comp M.symm.toLinearMap) LinearMap.id (M v) i
    simp [row_apply]
  rw [hr, LinearMap.det_comp, row_id, LinearMap.det_comp, ha.2, mul_one]
  simp [he,mul_comm]

end

section

variable {d : ℕ}

noncomputable def blend (φ : V d → ℝ) (g : V d → V d) (x : V d) : V d :=
  fun i => if i = 0 then φ x else g x i

lemma blend_lip {g : V d → V d} {φ : V d → ℝ} {K H : ℝ≥0}
    (hg : LipschitzWith K g) (hp : LipschitzWith H φ) :
    LipschitzWith (max K H) (blend φ g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  by_cases hi : i = 0
  · simpa [blend,hi,dist_eq_norm] using (hp.weaken (le_max_right K H)).dist_le_mul x y
  · have h := (norm_le_pi_norm (g x - g y) i).trans
      ((hg.weaken (le_max_left K H)).norm_sub_le _ _)
    simpa [blend,hi,dist_eq_norm] using h

lemma blend_diff {g : V d → V d} {φ : V d → ℝ} {x : V d}
    (hg : DifferentiableAt ℝ g x) (hb : DifferentiableAt ℝ (blend φ g) x) :
    (fderiv ℝ (blend φ g) x).toLinearMap =
      row (fderiv ℝ φ x).toLinearMap (fderiv ℝ g x).toLinearMap := by
  apply LinearMap.ext
  intro v
  funext i
  rw [row_apply]
  change fderiv ℝ (blend φ g) x v i = _
  change (ContinuousLinearMap.proj i ∘L (fderiv ℝ (blend φ g) x)) v = _
  rw [← fderiv_apply hb]
  by_cases h : i = 0
  · simp [blend,h]
  · simp [blend,h,fderiv_apply hg]

/-- Weak Piola identity with compactly supported Lipschitz tests. -/
lemma piola {U : Set (V d)} {f : V d → V d} {K : ℝ≥0} (hf : LipschitzWith K f)
    (h : ∀ᵐ x, x ∈ U → IsProperLorentz (fderiv ℝ f x)) (w : V d)
    {φ : V d → ℝ} {H : ℝ≥0} (hp : LipschitzWith H φ)
    (hs : HasCompactSupport φ) (hu : tsupport φ ⊆ U) :
    (∫ x, fderiv ℝ φ x (back (fderiv ℝ f x) w)) = 0 := by
  by_cases hw : w = 0
  · subst w
    have hz (A : V d →L[ℝ] V d) : back A 0 = 0 := by
      ext i; simp [back,form]
    simp only [hz,map_zero,integral_zero]
  obtain ⟨L,hL⟩ := fix_vector hw
  let T := L.toContinuousLinearEquiv.toContinuousLinearMap
  have ht := T.lipschitz.comp hf
  have hb := blend_lip ht hp
  have hz := jac_zero hb (by simpa [blend] using hs)
  have hn : LinearMap.det L.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  apply mul_left_cancel₀ hn
  rw [mul_zero, ← integral_const_mul, ← hz]
  refine integral_congr_ae ?_
  filter_upwards [h,hf.ae_differentiableAt,hb.ae_differentiableAt] with x hx hd he
  have hT := T.hasFDerivAt.comp x hd.hasFDerivAt
  rw [blend_diff hT.differentiableAt he, hT.fderiv]
  by_cases hu' : x ∈ U
  · exact (row_det (hx hu') (fderiv ℝ φ x).toLinearMap L hL).symm
  · rw [fderiv_of_notMem_tsupport ℝ (mt (@hu x) hu')]
    simp only [zero_apply,mul_zero,ContinuousLinearMap.toLinearMap_zero,row_zero]

end

section

variable {d : ℕ}

noncomputable def drift (f : V d → V d) (w x : V d) :=
  back (fderiv ℝ f x) w

lemma drift_meas (f : V d → V d) (w : V d) :
    Measurable (drift f w) :=
  back_cont.measurable.comp ((measurable_fderiv ℝ f).prodMk measurable_const)

lemma drift_bound {f : V d → V d} {K : ℝ≥0} (hf : LipschitzWith K f) (w : V d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖drift f w x‖ ≤ C := by
  have hc : Continuous fun A : V d →L[ℝ] V d => back A w :=
    back_cont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:V d →L[ℝ] V d) (K:ℝ)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun x => (hC (fderiv ℝ f x) ?_).trans (le_max_right _ _)⟩
  simpa [Metric.mem_closedBall] using norm_fderiv_le_of_lipschitz ℝ hf (x₀ := x)

noncomputable def dq (u : V d → ℝ) (a : V d) (t : ℝ) (x : V d) :=
  t⁻¹ * (u (x + t • a) - u x)

lemma shifted_lip {E : Type} [MetricSpace E] {f : V d → E} {K : ℝ≥0}
    (hf : LipschitzWith K f) (a : V d) : LipschitzWith K (fun x => f (x+a)) := by
  apply LipschitzWith.of_dist_le_mul
  exact fun x y => by simpa using hf.dist_le_mul (x+a) (y+a)

lemma dq_bound {K : ℝ≥0} {u : V d → ℝ} (hu : LipschitzWith K u)
    (a : V d) (t : ℝ) (x : V d) :
    ‖dq u a t x‖ ≤ K * ‖a‖ := by
  by_cases ht : t = 0
  · simp [dq,ht]; positivity
  unfold dq
  rw [norm_mul, norm_inv]
  refine (mul_le_mul_of_nonneg_left (hu.norm_sub_le _ _) (by positivity)).trans ?_
  rw [add_sub_cancel_left, norm_smul]
  exact le_of_eq (by field_simp)

lemma test_lip {φ u : V d → ℝ} (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    {K : ℝ≥0} (hu : LipschitzWith K u) (a : V d) (t : ℝ) :
    ∃ H, LipschitzWith H (fun x => φ x * exp (dq u a t x)) := by
  obtain ⟨J,hJ⟩ := hp.lipschitzWith_of_hasCompactSupport hs (by simp)
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hp.continuous
  let R : ℝ := max C (K * ‖a‖)
  have h : ∀ x, (φ x,dq u a t x) ∈ Metric.closedBall (0:ℝ×ℝ) R := by
    intro x
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le_max (hC x) (dq_bound hu a t x)
  have hh := ((ContinuousLinearMap.id ℝ ℝ).smulRight t⁻¹).lipschitz.comp
    ((shifted_lip hu (t • a)).sub hu)
  have hh' : LipschitzWith (‖(ContinuousLinearMap.id ℝ ℝ).smulRight t⁻¹‖₊ * (K+K)) (dq u a t) := by
    unfold dq
    simp_rw [mul_comm t⁻¹]
    exact hh
  let G := fun p : ℝ × ℝ => p.1 * exp p.2
  obtain ⟨B,hB⟩ := (show ContDiff ℝ 1 G by unfold G; fun_prop).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_closedBall _ _) (isCompact_closedBall (0:ℝ×ℝ) R)
  exact ⟨_, lipschitzOnWith_univ.mp (hB.comp (lipschitzOnWith_univ.mpr (hJ.prodMk hh'))
    (fun x _ => h x))⟩

end

section

variable {d : ℕ}

lemma form_diff {f : V d → V d} (w : V d) {x : V d}
    (hd : DifferentiableAt ℝ f x) (ha : IsProperLorentz (fderiv ℝ f x)) :
    HasFDerivAt (form w ∘ f) (form (drift f w x)) x ∧
    form (drift f w x) (drift f w x) = form w w := by
  have he : (form w).comp (fderiv ℝ f x) = form (drift f w x) :=
    ContinuousLinearMap.ext fun v => pairing ha v w
  constructor
  · rw [← he]
    exact (form w).hasFDerivAt.comp x hd.hasFDerivAt
  · rw [← he, ContinuousLinearMap.comp_apply]
    unfold drift
    rw [right_back ha]

/-- Exact eikonal cancellation before passage to the limit. -/
lemma cancel_exp {φ u : V d → ℝ} {x p q : V d} (a : V d) (t : ℝ)
    (hp : DifferentiableAt ℝ φ x)
    (h : HasFDerivAt u (form p) x)
    (h' : HasFDerivAt u (form q) (x + t • a)) (he : form p p = form q q) :
    fderiv ℝ (fun y => φ y * exp (dq u a t y)) x (p+q) =
      exp (dq u a t x) * fderiv ℝ φ x (p+q) := by
  have g : HasFDerivAt (fun y => u (y + t • a)) (form q) x := by
    have hd : DifferentiableAt ℝ (fun y => u (y + t • a)) x :=
      h'.differentiableAt.comp x (differentiableAt_id.add_const _)
    simpa only [fderiv_comp_add_right, h'.fderiv] using hd.hasFDerivAt
  have hq : HasFDerivAt (dq u a t) (t⁻¹ • (form q - form p)) x := (g.sub h).const_mul t⁻¹
  have hz : (form q - form p) (p+q) = 0 := by
    simp only [sub_apply,map_add, he, form_symm p q]
    ring
  change fderiv ℝ (φ * (fun y => exp (dq u a t y))) x (p+q) = _
  rw [(hp.hasFDerivAt.mul hq.exp).fderiv]
  simp [hz]

end

section

variable {d : ℕ} {K H : ℝ≥0} {f : V d → V d} {φ u : V d → ℝ}

lemma test_int (hf : LipschitzWith K f) (w : V d) (hp : LipschitzWith H φ)
    (hs : HasCompactSupport φ) : Integrable (fun x => fderiv ℝ φ x (drift f w x)) := by
  obtain ⟨B,_,hB⟩ := drift_bound hf w
  refine compact_integrable hs.isCompact (H * B) ?_ (Eventually.of_forall fun x => ⟨?_,?_⟩)
  · have h1 := measurable_fderiv ℝ φ
    have h2 := drift_meas f w
    have hc : Continuous (fun p : (V d →L[ℝ] ℝ) × V d => p.1 p.2) := by fun_prop
    exact (hc.measurable.comp (h1.prodMk h2)).aestronglyMeasurable
  · exact ((fderiv ℝ φ x).le_opNorm _).trans
      (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hp) (hB x) (norm_nonneg _) H.coe_nonneg)
  · intro hx
    rw [fderiv_of_notMem_tsupport ℝ hx]
    rfl

lemma weighted_int {J : ℝ≥0} (hu : LipschitzWith J u) (a : V d) (t : ℝ)
    (hf : LipschitzWith K f) (w : V d) (hp : LipschitzWith H φ)
    (hs : HasCompactSupport φ) :
    Integrable (fun x => exp (dq u a t x) * fderiv ℝ φ x (drift f w x)) := by
  refine (test_int hf w hp hs).bdd_mul (c := exp (J * ‖a‖)) ?_ ?_
  · have h := hu.continuous
    exact (show Continuous _ by unfold dq; fun_prop).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr ((le_abs_self _).trans (dq_bound hu a t x))

lemma translates {s U : Set (V d)} (hs : IsCompact s) (ho : IsOpen U) (hu : s ⊆ U) (a : V d) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ s, x + t • a ∈ U := by
  let G := fun p : ℝ × V d => p.2 + p.1 • a
  have h : ({0} : Set ℝ) ×ˢ s ⊆ G ⁻¹' U := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    simpa [G,ht] using hu hx
  obtain ⟨u,v,hu',_,hz,hv,hh⟩ := generalized_tube_lemma isCompact_singleton hs
    (ho.preimage (show Continuous G by unfold G; fun_prop)) h
  filter_upwards [hu'.mem_nhds (hz (mem_singleton _))] with t ht
  exact fun x hx => hh (show (t,x) ∈ u ×ˢ v from ⟨ht,hv hx⟩)

end

section

variable {d : ℕ} {U : Set (V d)} {f : V d → V d} {K : ℝ≥0} {φ : V d → ℝ}

lemma double_flux (hf : LipschitzWith K f)
    (h : ∀ᵐ x, x ∈ U → IsProperLorentz (fderiv ℝ f x))
    (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hu : tsupport φ ⊆ U)
    (w a : V d) (t : ℝ) (ht : ∀ x ∈ tsupport φ, x + t • a ∈ U) :
    let g := fun x => f (x + t • a)
    let Q := fun x => exp (dq (form w ∘ f) a t x)
    (∫ x, Q x * fderiv ℝ φ x (drift f w x)) +
    (∫ x, Q x * fderiv ℝ φ x (drift g w x)) = 0 := by
  intro g Q
  let ψ := fun x => φ x * Q x
  have hψ : tsupport ψ ⊆ tsupport φ := tsupport_mul_subset_left
  have hs' : HasCompactSupport ψ := hs.mul_right
  have hv := (form w).lipschitz.comp hf
  obtain ⟨J,hJ⟩ := test_lip hp hs hv a t
  obtain ⟨B,hB⟩ := hp.lipschitzWith_of_hasCompactSupport hs (by simp)
  change LipschitzWith J ψ at hJ
  have hg : LipschitzWith K g := shifted_lip hf (t • a)
  have he (x : V d) : fderiv ℝ g x = fderiv ℝ f (x + t • a) := fderiv_comp_add_right _
  have hu' := (measurePreserving_add_right volume (t • a)).quasiMeasurePreserving.ae h
  have h' : ∀ᵐ x, x + t • a ∈ U → IsProperLorentz (fderiv ℝ g x) :=
    hu'.mono fun x hx => by rw [he]; exact hx
  have e : (∫ x, fderiv ℝ ψ x (drift f w x)) + (∫ x, fderiv ℝ ψ x (drift g w x)) = 0 := by
    have eg := piola hg (U := {x | x + t • a ∈ U}) h' w hJ hs' (fun x hx => ht x (hψ hx))
    have ef := piola hf h w hJ hs' (hψ.trans hu)
    exact (congrArg₂ (· + ·) ef eg).trans (add_zero _)
  rw [← e, ← integral_add (weighted_int hv a t hf w hB hs) (weighted_int hv a t hg w hB hs),
    ← integral_add (test_int hf w hJ hs') (test_int hg w hJ hs')]
  refine integral_congr_ae ?_
  filter_upwards [h,hu',hf.ae_differentiableAt,
    (measurePreserving_add_right volume (t • a)).quasiMeasurePreserving.ae
      hf.ae_differentiableAt] with x hx hy hdx hdy
  by_cases hx' : x ∈ tsupport φ
  · obtain ⟨h₁,he₁⟩ := form_diff w hdx (hx (hu hx'))
    obtain ⟨h₂,he₂⟩ := form_diff w hdy (hy (ht x hx'))
    have hq := cancel_exp a t (hp.differentiable (by simp) x) h₁ h₂ (he₁.trans he₂.symm)
    have eg : drift g w x = drift f w (x + t • a) := by unfold drift; rw [he]
    simp only [eg, ← mul_add, ← map_add]
    exact hq.symm
  · have hz : fderiv ℝ ψ x = 0 := fderiv_of_notMem_tsupport ℝ (mt (@hψ x) hx')
    simp only [fderiv_of_notMem_tsupport ℝ hx',hz,zero_apply,mul_zero]

end

section

variable {d : ℕ} {U : Set (V d)} {f : V d → V d} {K : ℝ≥0} {φ : V d → ℝ}

noncomputable def flux (f : V d → V d) (φ : V d → ℝ) (w a v : V d) (t : ℝ) :=
  ∫ x, exp (dq (form w ∘ f) a t x) * fderiv ℝ φ (x + t • v) (drift f w x)

lemma flux_cancel (hf : LipschitzWith K f)
    (h : ∀ᵐ x, x ∈ U → IsProperLorentz (fderiv ℝ f x))
    (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hu : tsupport φ ⊆ U)
    (w a : V d) (t : ℝ) (ht : ∀ x ∈ tsupport φ, x + t • a ∈ U) :
    flux f φ w a 0 t + flux f φ w a a (-t) = 0 := by
  have hd := double_flux hf h hp hs hu w a t ht
  dsimp only at hd
  unfold flux
  simp only [smul_zero, add_zero]
  refine Eq.trans ?_ hd
  congr 1
  · rw [← integral_add_right_eq_self _ (t • a)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [dq,inv_neg,neg_smul,add_neg_cancel_right,drift,fderiv_comp_add_right]
    ring_nf

lemma apply_meas {E : Type} [MeasurableSpace E] {p : E → V d →L[ℝ] ℝ}
    {v : E → V d} (hp : Measurable p) (hv : Measurable v) :
    Measurable (fun x => p x (v x)) := by
  have hc : Continuous (fun z : (V d →L[ℝ] ℝ) × V d => z.1 z.2) := by fun_prop
  exact hc.measurable.comp (hp.prodMk hv)

lemma flux_limit (hf : LipschitzWith K f)
    (h : ∀ᵐ x, x ∈ U → IsProperLorentz (fderiv ℝ f x))
    (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hu : tsupport φ ⊆ U)
    (w a v : V d) :
    Tendsto (flux f φ w a v) (𝓝[≠] 0)
      (𝓝 (∫ x, exp (form (drift f w x) a) * fderiv ℝ φ x (drift f w x))) := by
  obtain ⟨H,hH⟩ := hp.lipschitzWith_of_hasCompactSupport hs (by simp)
  obtain ⟨C,hC,hb⟩ := drift_bound hf w
  have hv := (form w).lipschitz.comp hf
  have hd := hp.continuous_fderiv (by simp)
  let M : ℝ := ↑(‖form w‖₊ * K) * ‖a‖
  unfold flux
  refine compact_dct (window_compact hs.isCompact v) (exp M * (H * C)) ?_ ?_ ?_
  · refine Eventually.of_forall fun t => ?_
    have hc : Continuous (fun x => exp (dq (form w ∘ f) a t x)) := by
      have := hf.continuous
      unfold dq
      fun_prop
    exact (hc.measurable.mul (apply_meas (hd.comp
      (continuous_id.add continuous_const)).measurable (drift_meas f w))).aestronglyMeasurable
  · filter_upwards [small] with t ht
    refine Eventually.of_forall fun x => ⟨?_,?_⟩
    · rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul (exp_le_exp.mpr ((le_abs_self _).trans (dq_bound hv a t x)))
        (((fderiv ℝ φ _).le_opNorm _).trans
          (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hH) (hb x) (norm_nonneg _) H.coe_nonneg))
        (norm_nonneg _) (exp_pos _).le
    · intro hx
      rw [fderiv_of_notMem_tsupport ℝ (mt (in_window ht.2) hx), zero_apply,mul_zero]
  · filter_upwards [hf.ae_differentiableAt,h] with x hx ht
    have ht' : Tendsto (fun t : ℝ => x + t • v) (𝓝[≠] 0) (𝓝 x) :=
      by
        have hh : Continuous (fun t : ℝ => x + t • v) := by fun_prop
        simpa only [zero_smul,add_zero] using
          (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have hD := ((hd.clm_apply (continuous_const (y := drift f w x))).continuousAt.tendsto).comp ht'
    have hh := (((form w).hasFDerivAt.comp x hx.hasFDerivAt).hasLineDerivAt a).tendsto_slope_zero
    have hq : Tendsto (fun t => dq (form w ∘ f) a t x) (𝓝[≠] 0)
        (𝓝 (form w (fderiv ℝ f x a))) := hh
    by_cases hx' : x ∈ tsupport φ
    · rw [pairing (ht (hu hx'))] at hq
      exact hq.rexp.mul hD
    · simpa only [Function.comp_apply, fderiv_of_notMem_tsupport ℝ hx',zero_apply,mul_zero]
        using hq.rexp.mul hD

end

section

variable {d : ℕ} {U : Set (V d)} {f : V d → V d} {K : ℝ≥0} {φ : V d → ℝ}

lemma conserved_exp (ho : IsOpen U) (hf : LipschitzWith K f)
    (h : ∀ᵐ x, x ∈ U → IsProperLorentz (fderiv ℝ f x))
    (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hu : tsupport φ ⊆ U)
    (w a : V d) :
    (∫ x, exp (form (drift f w x) a) * fderiv ℝ φ x (drift f w x)) = 0 := by
  have ht : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuous_neg.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (a := (0:ℝ)) (s := {0}ᶜ))
    · filter_upwards [small] with t ht
      simpa using ht.1
  have hlim := (flux_limit hf h hp hs hu w a 0).add ((flux_limit hf h hp hs hu w a a).comp ht)
  have e := tendsto_nhds_unique hlim (show Tendsto _ _ (𝓝 (0:ℝ)) from by
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (translates hs.isCompact ho hu a)] with t ht
    exact (flux_cancel hf h hp hs hu w a t ht).symm)
  linarith

end

section

variable {d : ℕ}

def PolyExp (g : V d → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (a : ι → V d),
    ∀ v, g v = ∑ i, c i * exp (form v (a i))

lemma exp_const (r : ℝ) : PolyExp (fun _ : V d => r) :=
  ⟨Unit,inferInstance,fun _ => r, fun _ => 0, fun _ => by simp⟩

noncomputable def expAlg (d : ℕ) : Subalgebra ℝ C(V d,ℝ) where
  carrier := {g | PolyExp g}
  algebraMap_mem' := fun r => exp_const r
  add_mem' := by
    rintro g k ⟨ι,hι,c,a,hg⟩ ⟨κ,hκ,d,b,hk⟩
    exact ⟨ι ⊕ κ,inferInstance,Sum.elim c d,Sum.elim a b,fun v => by
      simp only [ContinuousMap.add_apply,hg,hk,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]⟩
  mul_mem' := by
    rintro g k ⟨ι,hι,c,a,hg⟩ ⟨κ,hκ,d,b,hk⟩
    refine ⟨ι × κ,inferInstance,fun p => c p.1 * d p.2,fun p => a p.1 + b p.2,fun v => ?_⟩
    simp only [ContinuousMap.mul_apply,hg,hk,Finset.sum_mul_sum,Fintype.sum_prod_type,map_add,exp_add]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma exp_sep (d : ℕ) : (expAlg d).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  let g : C(V d,ℝ) := ⟨fun v => exp (form v (unitV i)),
    by simp only [form_apply,minkowski]; fun_prop⟩
  have hg : g ∈ expAlg d :=
    ⟨Unit,inferInstance,fun _ => 1,fun _ => unitV i, fun _ => by simp [g]⟩
  refine ⟨g,⟨g,hg,rfl⟩,exp_injective.ne ?_⟩
  simp only [ne_eq,form_unit]
  split <;> simpa using hi

end

section

variable {d : ℕ} {b : V d → V d} {s : Set (V d)} {c : V d → ℝ}

lemma func_int (hs : IsCompact s) (hb : Measurable b) (hbs : ∀ x, b x ∈ s)
    (hc : Integrable c) {g : V d → ℝ} (hg : Continuous g) :
    Integrable (fun x => g (b x) * c x) := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hg.continuousOn
  exact hc.bdd_mul (hg.measurable.comp hb).aestronglyMeasurable
    (Eventually.of_forall fun x => hC _ (hbs x))

lemma weighted_dense (hs : IsCompact s) (hb : Measurable b) (hbs : ∀ x, b x ∈ s)
    (hc : Integrable c)
    (hz : ∀ a, (∫ x, exp (form (b x) a) * c x) = 0)
    {g : V d → ℝ} (hg : Continuous g) :
    (∫ x, g (b x) * c x) = 0 := by
  have hh {p : V d → ℝ} (hp : PolyExp p) : (∫ x, p (b x) * c x) = 0 := by
    obtain ⟨ι,_hι,a,u,he⟩ := hp
    have hi (i : ι) : Integrable (fun x => a i * (exp (form (b x) (u i)) * c x)) := by
      have hcont : Continuous fun v => exp (form v (u i)) := by
        simp only [form_apply,minkowski]
        fun_prop
      exact (func_int hs hb hbs hc hcont).const_mul _
    simp_rw [he,Finset.sum_mul,mul_assoc]
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp [integral_const_mul,hz]
  by_contra hn
  let I := ‖∫ x, g (b x) * c x‖
  let C := ∫ x, ‖c x‖
  have hI : 0 < I := norm_pos_iff.mpr hn
  have hC : 0 ≤ C := integral_nonneg fun x => norm_nonneg _
  let ε := I / (C+1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨p,hp,he⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    (exp_sep d) ⟨g,hg⟩ hs hε
  have hz' := hh (p := p) hp
  have hlt : ε * C < I := by
    unfold ε
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith)]
    linarith
  refine (not_le.mpr hlt) ?_
  calc
    I = ‖∫ x, p (b x) * c x - g (b x) * c x‖ := by
      rw [integral_sub (func_int hs hb hbs hc p.continuous) (func_int hs hb hbs hc hg),
        hz',zero_sub,norm_neg]
    _ ≤ ∫ x, ε * ‖c x‖ := by
      apply norm_integral_le_of_norm_le (hc.norm.const_mul ε)
      refine Eventually.of_forall fun x => ?_
      rw [← sub_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (he _ (hbs x)).le (norm_nonneg _)
    _ = ε * C := integral_const_mul _ _

end

section

variable {d : ℕ} {U : Set (V d)} {f : V d → V d} {K : ℝ≥0} {φ : V d → ℝ}

lemma conserved (ho : IsOpen U) (hf : LipschitzWith K f)
    (h : ∀ᵐ x, x ∈ U → IsProperLorentz (fderiv ℝ f x))
    (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hu : tsupport φ ⊆ U)
    (w : V d) {g : V d → ℝ} (hg : Continuous g) :
    (∫ x, g (drift f w x) * fderiv ℝ φ x (drift f w x)) = 0 := by
  obtain ⟨C,_,hc⟩ := drift_bound hf w
  obtain ⟨H,hH⟩ := hp.lipschitzWith_of_hasCompactSupport hs (by simp)
  exact weighted_dense (isCompact_closedBall 0 C) (drift_meas f w)
    (fun x => by simpa [Metric.mem_closedBall] using hc x) (test_int hf w hH hs)
    (conserved_exp ho hf h hp hs hu w) hg

abbrev Frame (d : ℕ) := (V d →L[ℝ] V d) × (V d →L[ℝ] ℝ)
noncomputable def frame (f : V d → V d) (φ : V d → ℝ) (x : V d) : Frame d :=
  (fderiv ℝ f x, fderiv ℝ φ x)

lemma frame_bound (hf : LipschitzWith K f) (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ P : Set (Frame d), IsCompact P ∧ ∀ x, frame f φ x ∈ P := by
  obtain ⟨H,hH⟩ := hp.lipschitzWith_of_hasCompactSupport hs (by simp)
  refine ⟨Metric.closedBall 0 (max (K:ℝ) H), isCompact_closedBall _ _, fun x => ?_⟩
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le_max (norm_fderiv_le_of_lipschitz ℝ hf) (norm_fderiv_le_of_lipschitz ℝ hH)

lemma kernel_int (hf : LipschitzWith K f) (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    {T : Set (V d)} (ht : IsCompact T) {G : Frame d → V d → ℝ}
    (hc : Continuous (Function.uncurry G))
    (hz : ∀ᵐ x, ∀ w, G (frame f φ x) w ≠ 0 → x ∈ tsupport φ ∧ w ∈ T) :
    Integrable (Function.uncurry fun x w => G (frame f φ x) w) (volume.prod volume) := by
  obtain ⟨P,hP,hb⟩ := frame_bound hf hp hs
  obtain ⟨C,hC⟩ := (hP.prod ht).exists_bound_of_continuousOn hc.continuousOn
  refine compact_integrable (hs.isCompact.prod ht) (max 0 C) ?_ ?_
  · have hm : Measurable (frame f φ) :=
      (measurable_fderiv ℝ f).prodMk (measurable_fderiv ℝ φ)
    exact (hc.measurable.comp ((hm.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz] with p hh
    by_cases h : G (frame f φ p.1) p.2 = 0
    · simp [Function.uncurry,h]
    have ha := hh p.2 h
    exact ⟨(hC (frame f φ p.1,p.2) ⟨hb _,ha.2⟩).trans (le_max_right _ _),
      fun hn => (hn ha).elim⟩

end

section

variable {d : ℕ} (j : Fin (d+1)) (g : V d → ℝ)

noncomputable def sourceK (P : Frame d) (z : V d) :=
  g z * (P.1 z j * P.2 z)

noncomputable def targetK (P : Frame d) (w : V d) :=
  w j * (g (back P.1 w) * P.2 (back P.1 w))

lemma source_cont (hg : Continuous g) :
    Continuous (Function.uncurry (sourceK j g)) := by
  unfold Function.uncurry sourceK
  fun_prop

lemma target_cont (hg : Continuous g) :
    Continuous (Function.uncurry (targetK j g)) := by
  have hb : Continuous (fun p : Frame d × V d => back p.1.1 p.2) :=
    back_cont.comp (continuous_fst.fst.prodMk continuous_snd)
  exact ((continuous_apply j).comp continuous_snd).mul ((hg.comp hb).mul (continuous_fst.snd.clm_apply hb))

lemma change_kernel {P : Frame d} (hg : Continuous g) (ha : IsProperLorentz P.1) :
    (∫ w, targetK j g P w) = ∫ z, sourceK j g P z := by
  have hm : Measure.map P.1 volume = volume := by
    change Measure.map P.1.toLinearMap volume = volume
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by rw [ha.2]; norm_num),ha.2]
    simp
  have hh : Continuous (targetK j g P) :=
    (target_cont j g hg).comp (continuous_const.prodMk continuous_id)
  calc
    _ = ∫ w, targetK j g P w ∂(Measure.map P.1 volume) := by rw [hm]
    _ = ∫ z, targetK j g P (P.1 z) :=
      integral_map P.1.continuous.aemeasurable hh.aestronglyMeasurable
    _ = _ := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [targetK,sourceK,left_back ha]
      ring

lemma nz_support {E : Type} [TopologicalSpace E] {f : E → ℝ} {x : E} (h : f x ≠ 0) :
    x ∈ tsupport f := subset_closure h

end

section

variable {d : ℕ} {U : Set (V d)} {f : V d → V d} {K : ℝ≥0} {φ : V d → ℝ}
variable {g : V d → ℝ} (j : Fin (d+1))

lemma target_int (hf : LipschitzWith K f)
    (h : ∀ᵐ x, x ∈ U → IsProperLorentz (fderiv ℝ f x))
    (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hu : tsupport φ ⊆ U)
    (hg : Continuous g) (hgs : HasCompactSupport g) :
    Integrable (Function.uncurry fun x w => targetK j g (frame f φ x) w) (volume.prod volume) := by
  obtain ⟨P,hP,hb⟩ := frame_bound hf hp hs
  let T := fun p : Frame d × V d => p.1.1 p.2
  apply kernel_int hf hp hs ((hP.prod hgs.isCompact).image (show Continuous T by unfold T; fun_prop))
    (target_cont j g hg)
  filter_upwards [h] with x hx w hn
  have hφ : x ∈ tsupport φ := by
    by_contra he
    exact hn (by simp [targetK,frame,fderiv_of_notMem_tsupport ℝ he])
  have hz : back (fderiv ℝ f x) w ∈ tsupport g := by
    apply nz_support
    intro he
    exact hn (by simp [targetK,frame,he])
  exact ⟨hφ, (frame f φ x,back (fderiv ℝ f x) w),⟨hb x,hz⟩,right_back (hx (hu hφ)) w⟩

lemma source_int (hf : LipschitzWith K f) (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hg : Continuous g) (hgs : HasCompactSupport g) :
    Integrable (Function.uncurry fun x z => sourceK j g (frame f φ x) z) (volume.prod volume) := by
  apply kernel_int hf hp hs hgs.isCompact (source_cont j g hg)
  refine Eventually.of_forall fun x z hn => ⟨?_,?_⟩
  · by_contra he
    exact hn (by simp [sourceK,frame,fderiv_of_notMem_tsupport ℝ he])
  · apply nz_support
    intro he
    exact hn (by simp [sourceK,he])

noncomputable def variation (f : V d → V d) (φ : V d → ℝ) (z : V d) :=
  ∫ x, fderiv ℝ f x z j * fderiv ℝ φ x z

lemma averaged (ho : IsOpen U) (hf : LipschitzWith K f)
    (h : ∀ᵐ x, x ∈ U → IsProperLorentz (fderiv ℝ f x))
    (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hu : tsupport φ ⊆ U)
    (hg : Continuous g) (hgs : HasCompactSupport g) :
    (∫ z, g z * variation j f φ z) = 0 := by
  calc
    _ = ∫ z, ∫ x, sourceK j g (frame f φ x) z := by
      simp only [sourceK,frame,variation,integral_const_mul]
    _ = ∫ x, ∫ z, sourceK j g (frame f φ x) z :=
      (integral_integral_swap (source_int j hf hp hs hg hgs)).symm
    _ = ∫ x, ∫ w, targetK j g (frame f φ x) w := by
      refine integral_congr_ae ?_
      filter_upwards [h] with x hx
      by_cases hx' : x ∈ tsupport φ
      · exact (change_kernel j g hg (P := frame f φ x) (hx (hu hx'))).symm
      · simp [sourceK,targetK,frame,fderiv_of_notMem_tsupport ℝ hx']
    _ = ∫ w, ∫ x, targetK j g (frame f φ x) w :=
      integral_integral_swap (target_int j hf h hp hs hu hg hgs)
    _ = _ := by
      have hz (w : V d) : (∫ x, targetK j g (frame f φ x) w) = 0 := by
        unfold targetK
        rw [integral_const_mul]
        exact mul_eq_zero_of_right _ (conserved ho hf h hp hs hu w hg)
      simp only [hz,integral_zero]

end

section

variable {d : ℕ} {U : Set (V d)} {f : V d → V d} {K : ℝ≥0} {φ : V d → ℝ}

lemma eval_meas (f : V d → V d) (j : Fin (d+1)) (v : V d) :
    Measurable (fun x => fderiv ℝ f x v j) := by
  have hc : Continuous (fun A : V d →L[ℝ] V d => A v j) := by fun_prop
  exact hc.measurable.comp (measurable_fderiv ℝ f)

lemma eval_bound (hf : LipschitzWith K f) (j : Fin (d+1)) (v x : V d) :
    ‖fderiv ℝ f x v j‖ ≤ K * ‖v‖ :=
  (norm_le_pi_norm _ _).trans (((fderiv ℝ f x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _)))

lemma variation_cont (hf : LipschitzWith K f)
    (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (j : Fin (d+1)) :
    Continuous (variation j f φ) := by
  obtain ⟨H,hH⟩ := hp.lipschitzWith_of_hasCompactSupport hs (by simp)
  refine continuous_iff_continuousAt.mpr fun z => ?_
  unfold ContinuousAt variation
  refine compact_dct hs.isCompact (K * (‖z‖+1) * (H * (‖z‖+1))) ?_ ?_ ?_
  · exact Eventually.of_forall fun v => ((eval_meas f j v).mul
      (apply_meas (measurable_fderiv ℝ φ) measurable_const)).aestronglyMeasurable
  · have hu : ∀ᶠ v in 𝓝 z, ‖v‖ < ‖z‖+1 :=
      (continuous_norm.tendsto z).eventually (gt_mem_nhds (by linarith))
    filter_upwards [hu] with v hv
    refine Eventually.of_forall fun x => ⟨?_,?_⟩
    · rw [norm_mul]
      exact mul_le_mul ((eval_bound hf j v x).trans (mul_le_mul_of_nonneg_left hv.le K.coe_nonneg))
        (((fderiv ℝ φ x).le_opNorm v).trans
          (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hH) hv.le (norm_nonneg _) H.coe_nonneg))
        (norm_nonneg _) (by positivity)
    · intro hx
      simp [fderiv_of_notMem_tsupport ℝ hx]
  · exact Eventually.of_forall fun x =>
      (show Continuous (fun v => fderiv ℝ f x v j * fderiv ℝ φ x v) by fun_prop).tendsto z

/-- All second directional derivatives vanish as distributions. -/
lemma variation_zero (ho : IsOpen U) (hf : LipschitzWith K f)
    (h : ∀ᵐ x, x ∈ U → IsProperLorentz (fderiv ℝ f x))
    (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hu : tsupport φ ⊆ U)
    (j : Fin (d+1)) (v : V d) : variation j f φ v = 0 := by
  have hc := variation_cont hf hp hs j
  have he : variation j f φ =ᵐ[volume] 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable
      (fun _ hg hgs => averaged j ho hf h hp hs hu hg.continuous hgs)
  exact congrFun (Measure.eq_of_ae_eq he hc continuous_const) v

end

section

variable {d : ℕ} {U : Set (V d)} {f : V d → V d} {K : ℝ≥0} {φ : V d → ℝ}

noncomputable def traceF (j : Fin (d+1)) (f : V d → V d) (φ : V d → ℝ) (v : V d) (t : ℝ) :=
  ∫ x, φ x * f (x + t • v) j

noncomputable def traceG (j : Fin (d+1)) (f : V d → V d) (φ : V d → ℝ) (v : V d) (t : ℝ) :=
  ∫ x, φ x * fderiv ℝ f (x + t • v) v j

lemma traceF_deriv (hf : LipschitzWith K f) (hp : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (j : Fin (d+1)) (v : V d) (t : ℝ) :
    HasDerivAt (traceF j f φ v) (traceG j f φ v t) t := by
  have hm (s : ℝ) : Continuous (fun x => φ x * f (x + s • v) j) := by
    have := hf.continuous
    have := hp.continuous
    fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun s x => φ x * f (x + s • v) j)
    (F' := fun x => φ x * fderiv ℝ f (x + t • v) v j)
    (bound := fun x => ‖φ x‖ * (K * ‖v‖)) (μ := volume)
    (univ_mem : univ ∈ 𝓝 t)
    (Eventually.of_forall fun s => (hm s).aestronglyMeasurable)
    ((hm t).integrable_of_hasCompactSupport hs.mul_right) ?_ ?_
    ((hp.continuous.integrable_of_hasCompactSupport hs).norm.mul_const _) ?_).2
  · exact (hp.continuous.measurable.mul
      ((eval_meas f j v).comp (measurable_id.add_const _))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [dist_eq_norm,← mul_sub,norm_mul,dist_eq_norm,Real.coe_nnabs,abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (f (x+a•v) - f (x+b•v)) j).trans
      (hf.norm_sub_le _ _)) (norm_nonneg (φ x))).trans ?_
    rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul]
    exact le_of_eq (by ring)
  · filter_upwards [(measurePreserving_add_right volume (t • v)).quasiMeasurePreserving.ae
      hf.ae_differentiableAt] with x hx
    have h1 : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using (((hasDerivAt_id t).smul_const v).const_add x)
    have h2 := hx.hasFDerivAt.comp_hasDerivAt t h1
    exact ((ContinuousLinearMap.proj j).hasFDerivAt.comp_hasDerivAt t h2).const_mul _

end

section

variable {d : ℕ} {U : Set (V d)} {f : V d → V d} {K : ℝ≥0} {φ : V d → ℝ}

noncomputable def slide (φ : V d → ℝ) (v : V d) (t : ℝ) (x : V d) :=
  φ (x + t • (-v))

lemma traceG_eq (j : Fin (d+1)) (f : V d → V d) (φ : V d → ℝ) (v : V d) :
    traceG j f φ v = fun t => ∫ x, fderiv ℝ f x v j * slide φ v t x := by
  funext t
  unfold traceG
  rw [← integral_add_right_eq_self _ (t • (-v))]
  simp [slide,mul_comm]

lemma traceG_deriv (hf : LipschitzWith K f) (hp : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (j : Fin (d+1)) (v : V d)
    {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (traceG j f φ v) (-variation j f (slide φ v t) v) t := by
  obtain ⟨H,hH⟩ := hp.lipschitzWith_of_hasCompactSupport hs (by simp)
  let S := window (tsupport φ) (-v)
  let C : ℝ := K * ‖v‖ * (H * ‖v‖)
  have hS := window_compact hs.isCompact (-v)
  have hi : Integrable (S.indicator fun _ => C) :=
    (integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.measurableSet
  have hd := hp.continuous_fderiv (by simp)
  rw [traceG_eq]
  have he : -variation j f (slide φ v t) v =
      ∫ x, fderiv ℝ f x v j * fderiv ℝ φ (x + t • (-v)) (-v) := by
    unfold variation slide
    simp only [fderiv_comp_add_right,map_neg,mul_neg,integral_neg]
  rw [he]
  have hc (s : ℝ) : Continuous (slide φ v s) :=
    hp.continuous.comp (continuous_add_const _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => fderiv ℝ f x v j * slide φ v s x)
    (F' := fun s x => fderiv ℝ f x v j * fderiv ℝ φ (x + s • (-v)) (-v))
    (μ := volume) (Icc_mem_nhds ht.1 ht.2)
    (Eventually.of_forall fun s => ((eval_meas f j v).mul (hc s).measurable).aestronglyMeasurable)
    ?_ ?_ ?_ hi ?_).2
  · have hs' : HasCompactSupport (slide φ v t) := hs.comp_homeomorph (Homeomorph.addRight _)
    exact ((hc t).integrable_of_hasCompactSupport hs').bdd_mul (eval_meas f j v).aestronglyMeasurable
      (Eventually.of_forall (eval_bound hf j v))
  · exact ((eval_meas f j v).mul (((hd.comp (continuous_add_const _)).clm_apply
      continuous_const).measurable)).aestronglyMeasurable
  · refine Eventually.of_forall fun x s hst => ?_
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,norm_mul]
      exact mul_le_mul (eval_bound hf j v x)
        (((fderiv ℝ φ _).le_opNorm _).trans
          (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hH) (norm_neg v).le
            (norm_nonneg _) H.coe_nonneg)) (norm_nonneg _) (by positivity)
    · have hz : x + s • (-v) ∉ tsupport φ := mt (in_window hst) hx
      rw [fderiv_of_notMem_tsupport ℝ hz, indicator_of_notMem hx]
      simp
  · refine Eventually.of_forall fun x s _ => ?_
    have h1 : HasDerivAt (fun r : ℝ => x + r • (-v)) (-v) s := by
      simpa using (((hasDerivAt_id s).smul_const (-v)).const_add x)
    exact (((hp.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s h1).const_mul _

end

section

variable {d : ℕ} {U : Set (V d)} {f : V d → V d} {K : ℝ≥0} {φ : V d → ℝ}

lemma trace_increment (ho : IsOpen U) (hf : LipschitzWith K f)
    (h : ∀ᵐ x, x ∈ U → IsProperLorentz (fderiv ℝ f x))
    (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (j : Fin (d+1)) (v : V d)
    (ht : ∀ x ∈ tsupport φ, ∀ t ∈ Icc (0:ℝ) 1, x + t • v ∈ U) :
    traceF j f φ v 1 - traceF j f φ v 0 = traceG j f φ v 0 := by
  have hd := traceF_deriv hf hp hs j v
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (traceF j f φ v) (traceG j f φ v)
    zero_lt_one (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  rw [sub_zero, div_one] at he
  have hz (s : ℝ) (hs' : s ∈ Icc 0 c) : HasDerivAt (traceG j f φ v) 0 s := by
    have hh : tsupport (slide φ v s) ⊆ U := by
      intro x hx
      have ha : x + s • (-v) ∈ tsupport φ := tsupport_comp_subset_preimage φ
        (continuous_add_const _) hx
      simpa using ht _ ha s ⟨hs'.1,hs'.2.trans hc.2.le⟩
    have hc' : ContDiff ℝ ∞ (slide φ v s) := by unfold slide; fun_prop
    have hs'' : HasCompactSupport (slide φ v s) := hs.comp_homeomorph (Homeomorph.addRight _)
    have hd' := traceG_deriv hf hp hs j v (t := s)
      ⟨(show (-1:ℝ) < 0 by norm_num).trans_le hs'.1, hs'.2.trans_lt hc.2⟩
    rwa [variation_zero ho hf h hc' hs'' hh,neg_zero] at hd'
  obtain ⟨t,_,he'⟩ := exists_hasDerivAt_eq_slope (traceG j f φ v) (fun _ => 0) hc.1
    (fun t ht => (hz t ht).continuousAt.continuousWithinAt)
    (fun t ht => hz t (Ioo_subset_Icc_self ht))
  rw [← he]
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he'.symm).resolve_right (sub_ne_zero.mpr hc.1.ne'))

end

section

variable {d : ℕ} {U : Set (V d)} {f : V d → V d} {K : ℝ≥0} {φ : V d → ℝ}

/-- On any open set that can be slid a full unit of time inside U,
the exact increment equals the initial differential almost everywhere. -/
lemma increment (ho : IsOpen U) (hf : LipschitzWith K f)
    (h : ∀ᵐ x, x ∈ U → IsProperLorentz (fderiv ℝ f x))
    {W : Set (V d)} (hw : IsOpen W) (j : Fin (d+1)) (v : V d)
    (ht : ∀ x ∈ W, ∀ t ∈ Icc (0:ℝ) 1, x + t • v ∈ U) :
    ∀ᵐ x, x ∈ W → f (x + v) j = f x j + fderiv ℝ f x v j := by
  let D := fun x => fderiv ℝ f x v j
  let F := fun x => f (x+v) j - f x j - D x
  have hD : LocallyIntegrable D volume :=
    (continuous_const (y := (K:ℝ) * ‖v‖)).locallyIntegrable.mono
      (eval_meas f j v).aestronglyMeasurable
      (Eventually.of_forall fun x => (eval_bound hf j v x).trans (le_abs_self _))
  have h0 : Continuous (fun x => f x j) := (continuous_apply j).comp hf.continuous
  have h1 : Continuous (fun x => f (x+v) j) := h0.comp (continuous_add_const v)
  have hF : LocallyIntegrable F volume := (h1.sub h0).locallyIntegrable.sub hD
  have hz : ∀ᵐ x, x ∈ W → F x = 0 := by
    apply hw.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hF.locallyIntegrableOn W)
    intro φ hp hs hW
    have he := trace_increment ho hf h hp hs j v fun x hx => ht x (hW hx)
    have hi : Integrable (fun x => φ x * D x) := by
      simp_rw [mul_comm (φ _)]
      exact (hp.continuous.integrable_of_hasCompactSupport hs).bdd_mul
        (eval_meas f j v).aestronglyMeasurable (Eventually.of_forall (eval_bound hf j v))
    have hi₀ := (hp.continuous.mul h0).integrable_of_hasCompactSupport hs.mul_right (μ := volume)
    have hi₁ := (hp.continuous.mul h1).integrable_of_hasCompactSupport hs.mul_right (μ := volume)
    simp only [smul_eq_mul,F,mul_sub]
    erw [integral_sub (hi₁.sub hi₀) hi, integral_sub hi₁ hi₀, sub_eq_zero]
    simpa [traceF,traceG,D] using he
  filter_upwards [hz] with x hx hw'
  specialize hx hw'
  unfold F D at hx
  linarith

end

section

variable {d : ℕ} {U : Set (V d)} {f : V d → V d} {K : ℝ≥0} {φ : V d → ℝ}

lemma locally_affine (ho : IsOpen U) (hf : LipschitzWith K f)
    (h : ∀ᵐ x, x ∈ U → IsProperLorentz (fderiv ℝ f x))
    {x : V d} (hx : x ∈ U) :
    ∃ y, f =ᶠ[𝓝 x] (fun z => f y + fderiv ℝ f y (z-y)) := by
  obtain ⟨R,hR,hu⟩ := Metric.isOpen_iff.mp ho x hx
  let W := Metric.ball x (R/2)
  let T := Metric.ball (0:V d) (R/2)
  have hw : IsOpen W := Metric.isOpen_ball
  have ht : ∀ v ∈ T, ∀ y ∈ W, ∀ t ∈ Icc (0:ℝ) 1, y + t • v ∈ U := by
    intro v hv y hy t hτ
    have hv' : ‖v‖ < R/2 := by simpa [T,Metric.mem_ball] using hv
    have hy' : dist y x < R/2 := hy
    apply hu
    rw [Metric.mem_ball]
    calc
      _ ≤ dist (y + t • v) y + dist y x := dist_triangle _ _ _
      _ = t * ‖v‖ + dist y x := by
        rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hτ.1]
      _ ≤ 1 * ‖v‖ + dist y x := by gcongr; exact hτ.2
      _ < R := by linarith
  have : Nonempty T := ⟨⟨0,Metric.mem_ball_self (half_pos hR)⟩⟩
  let D := TopologicalSpace.denseSeq T
  have hd : DenseRange D := TopologicalSpace.denseRange_denseSeq T
  have hfull : ∀ᵐ y, ∀ n : ℕ, ∀ j : Fin (d+1), y ∈ W →
      f (y + (D n).val) j = f y j + fderiv ℝ f y (D n).val j :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun j =>
      increment ho hf h hw j _ (ht _ (D n).property)
  obtain ⟨y,hy,hy'⟩ := (Measure.dense_of_ae hfull).exists_mem_open hw
    ⟨x,Metric.mem_ball_self (half_pos hR)⟩
  have he : (fun v : T => f (y+v.val)) =
      (fun v : T => f y + fderiv ℝ f y v.val) := by
    have := hf.continuous
    apply hd.equalizer (by fun_prop) (by fun_prop)
    funext n j
    exact hy n j hy'
  have hxy : x-y ∈ T := by
    rw [Metric.mem_ball,dist_zero_right,← dist_eq_norm,dist_comm]
    exact hy'
  refine ⟨y,?_⟩
  have hn : ∀ᶠ z in 𝓝 x, z-y ∈ T :=
    (continuous_id.sub continuous_const).continuousAt (Metric.isOpen_ball.mem_nhds hxy)
  filter_upwards [hn] with z hz
  simpa using congrFun he ⟨z-y,hz⟩

end

end OMA.S_mo_449019

open OMA.S_mo_449019

theorem OMA.solution : type_of% @OMA.S_mo_449019.main := by
  intro d Ω f ho hl h x hx
  obtain ⟨K,s,hs,hK⟩ := hl hx
  rw [ho.nhdsWithin_eq hx] at hs
  obtain ⟨g,hg,he⟩ := hK.extend_pi
  have ht : IsOpen (interior s ∩ Ω) := isOpen_interior.inter ho
  have ht' : x ∈ interior s ∩ Ω := ⟨mem_interior_iff_mem_nhds.mpr hs,hx⟩
  have he' (z) (hz : z ∈ interior s ∩ Ω) : f =ᶠ[𝓝 z] g :=
    Filter.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hz.1) he
  have hh : ∀ᵐ z, z ∈ interior s ∩ Ω → IsProperLorentz (fderiv ℝ g z) := by
    filter_upwards [h] with z hz hz'
    rw [← (he' z hz').fderiv_eq]
    exact hz hz'.2
  obtain ⟨y,hy⟩ := locally_affine ht hg hh ht'
  exact (ContDiffAt.congr_of_eventuallyEq (by fun_prop)
    ((he' x ht').trans hy)).contDiffWithinAt
