-- Credit: @longvvy
import OMAReductions.R_mo_53609_R1


open Filter
open scoped BigOperators Topology Pointwise

namespace OMA.MO53609.TorusTheory

abbrev Torus (d : ℕ) := Fin d → AddCircle (1 : ℝ)

def projTorus {d : ℕ} : (Fin d → ℝ) →+ Torus d where
  toFun x j := (x j : AddCircle (1 : ℝ))
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp

lemma continuous_projTorus {d : ℕ} : Continuous (projTorus (d := d)) :=
  continuous_pi fun j => continuous_quotient_mk'.comp (continuous_apply j)

lemma norm_projTorus_le {d : ℕ} (x : Fin d → ℝ) :
    ‖projTorus x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro j
  calc ‖(x j : AddCircle (1 : ℝ))‖
      ≤ |x j| := by
        simpa [Real.norm_eq_abs] using
          (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ)) (m := x j))
    _ ≤ ‖x‖ := norm_le_pi_norm x j

lemma dist_projTorus_sub_le {d : ℕ} (x y : Fin d → ℝ) :
    dist (projTorus x) (projTorus y) ≤ ‖x - y‖ := by
  rw [dist_eq_norm, ← map_sub]
  exact norm_projTorus_le (x - y)

lemma exists_int_dist_lt {d : ℕ} {x : Fin d → ℝ} {δ : ℝ}
    (h : ‖projTorus x‖ < δ) :
    ∃ z : Fin d → ℤ, ∀ j, |x j - (z j : ℝ)| < δ := by
  have hcoord : ∀ j : Fin d, ∃ z : ℤ, |x j - (z : ℝ)| < δ := by
    intro j
    have hj : ‖(x j : AddCircle (1 : ℝ))‖ < δ := (norm_le_pi_norm (projTorus x) j).trans_lt h
    rw [AddCircle.norm_eq] at hj
    refine ⟨round (x j), ?_⟩
    have := hj
    simpa [mul_one, div_one] using this
  choose z hz using hcoord
  exact ⟨z, hz⟩

/-- The Fourier character `x ↦ exp(2πi ∑ l_j x_j)` on `𝕋^d`. -/
noncomputable def charFun {d : ℕ} (l : Fin d → ℤ) : C(Torus d, ℂ) where
  toFun x := ∏ j : Fin d, (AddCircle.toCircle (x j) ^ l j : ℂ)
  continuous_toFun := by
    refine continuous_finsetProd Finset.univ fun j _ => ?_
    exact (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply j))).zpow₀
      (l j) (fun _ => Or.inl (Circle.coe_ne_zero _))

lemma charFun_apply_proj {d : ℕ} (l : Fin d → ℤ) (x : Fin d → ℝ) :
    charFun l (projTorus x) = Complex.exp (2 * Real.pi * Complex.I * ∑ j, (l j : ℂ) * (x j : ℂ)) := by
  change (∏ j : Fin d, ((AddCircle.toCircle (x j : AddCircle (1 : ℝ)) : ℂ) ^ l j)) = _
  have hterm (j : Fin d) :
      ((AddCircle.toCircle (x j : AddCircle (1 : ℝ)) : ℂ) ^ l j) =
        Complex.exp (2 * Real.pi * Complex.I * ((l j : ℂ) * (x j : ℂ))) := by
    rw [AddCircle.toCircle_apply_mk]
    simp only [div_one, Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm, ← Complex.exp_sum, ← Finset.mul_sum]

lemma charFun_zero {d : ℕ} : charFun (0 : Fin d → ℤ) = 1 := by
  ext x; simp [charFun]

lemma charFun_add {d : ℕ} (l₁ l₂ : Fin d → ℤ) :
    charFun (l₁ + l₂) = charFun l₁ * charFun l₂ := by
  ext x
  simp only [charFun, ContinuousMap.coe_mk, ContinuousMap.mul_apply, Pi.add_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zpow_add₀ (Circle.coe_ne_zero _)]

lemma star_charFun {d : ℕ} (l : Fin d → ℤ) :
    star (charFun l) = charFun (-l) := by
  ext x
  change star (∏ j : Fin d, ((AddCircle.toCircle (x j) : ℂ) ^ l j)) =
    ∏ j : Fin d, ((AddCircle.toCircle (x j) : ℂ) ^ (-l j))
  rw [star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [star_zpow₀, zpow_neg]
  change (starRingEnd ℂ) (AddCircle.toCircle (x j) : ℂ) ^ l j =
    ((AddCircle.toCircle (x j) : ℂ) ^ l j)⁻¹
  rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow]

/-- The star-subalgebra of finite trigonometric polynomials on `𝕋^d`. -/
noncomputable def trigSubalg (d : ℕ) : StarSubalgebra ℂ C(Torus d, ℂ) where
  toSubalgebra :=
    { carrier := {f | ∃ (s : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ),
        f = ∑ l ∈ s, a l • charFun l}
      mul_mem' := by
        rintro _ _ ⟨s₁, a₁, rfl⟩ ⟨s₂, a₂, rfl⟩
        classical
        refine ⟨(s₁ ×ˢ s₂).image (fun p => p.1 + p.2),
          fun l => ∑ p ∈ (s₁ ×ˢ s₂).filter (fun p => p.1 + p.2 = l), a₁ p.1 * a₂ p.2, ?_⟩
        ext x
        simp only [ContinuousMap.mul_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        have hstep (p : (Fin d → ℤ) × (Fin d → ℤ)) :
            a₁ p.1 * charFun p.1 x * (a₂ p.2 * charFun p.2 x) =
              (a₁ p.1 * a₂ p.2) * charFun (p.1 + p.2) x := by
          rw [charFun_add, ContinuousMap.mul_apply]; ring
        simp_rw [hstep]
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun p : (Fin d → ℤ) × (Fin d → ℤ) => p.1 + p.2)
          (fun p hp => Finset.mem_image_of_mem _ hp)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2]
      one_mem' := ⟨{0}, fun _ => 1, by simp [charFun_zero]⟩
      add_mem' := by
        rintro _ _ ⟨s₁, a₁, rfl⟩ ⟨s₂, a₂, rfl⟩
        classical
        refine ⟨s₁ ∪ s₂,
          fun l => (if l ∈ s₁ then a₁ l else 0) + (if l ∈ s₂ then a₂ l else 0), ?_⟩
        ext x
        simp only [ContinuousMap.add_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          ite_mul, zero_mul, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr Finset.subset_union_left,
          Finset.inter_eq_right.mpr Finset.subset_union_right]
      zero_mem' := ⟨∅, fun _ => 0, by simp⟩
      algebraMap_mem' := fun c => ⟨{0}, fun _ => c, by
        ext x; simp [charFun_zero, Algebra.algebraMap_eq_smul_one]⟩ }
  star_mem' := by
    rintro _ ⟨s, a, rfl⟩
    refine ⟨s.image Neg.neg, fun l => star (a (-l)), ?_⟩
    rw [star_sum]
    rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only
    rw [star_smul, star_charFun, neg_neg]

lemma toCircle_injective_one : Function.Injective (AddCircle.toCircle (T := (1 : ℝ))) := by
  intro x y hxy
  induction x using QuotientAddGroup.induction_on with | H a =>
  induction y using QuotientAddGroup.induction_on with | H b =>
  have h1 := congr_arg Subtype.val hxy
  simp only [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp] at h1
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) - 2 * Real.pi * Complex.I * (b : ℂ)) = 1 := by
    rw [Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1
  rw [Complex.exp_eq_one_iff] at hexp
  obtain ⟨z, hz⟩ := hexp
  have hsub : (a - b : ℝ) = z := by
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hc : ((a - b : ℝ) : ℂ) = (z : ℂ) := by
      apply mul_left_cancel₀ h2
      push_cast; linear_combination hz
    exact_mod_cast hc
  change (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ))
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨-z, ?_⟩
  simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
  linarith

lemma trigSubalg_separatesPoints (d : ℕ) : (trigSubalg d).SeparatesPoints := by
  intro x y hxy
  have hcoord : ∃ j : Fin d, x j ≠ y j := by
    by_contra h
    push Not at h
    exact hxy (funext h)
  obtain ⟨j, hj⟩ := hcoord
  let l : Fin d → ℤ := Pi.single j 1
  refine ⟨⇑(charFun l), ⟨charFun l, ?_, rfl⟩, ?_⟩
  · exact ⟨({l} : Finset (Fin d → ℤ)), fun _ => 1, by ext z; simp⟩
  · intro heq
    have hval : ∀ z : Torus d, charFun l z = (AddCircle.toCircle (z j) : ℂ) := by
      intro z
      simp only [charFun, ContinuousMap.coe_mk, l]
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hval x, hval y] at heq
    exact hj (toCircle_injective_one (Subtype.ext heq))

/-- Box average of `exp(2πi α s)` over `[-R, R]` tends to `0` when `α ≠ 0`. -/
lemma box_avg_exp_tendsto_zero {α : ℝ} (hα : α ≠ 0) :
    Tendsto (fun R : ℝ => (1 / (2 * R)) • ∫ s in (-R)..R,
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (s : ℂ)))
      atTop (𝓝 0) := by
  have hne : (2 * Real.pi * Complex.I * (α : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero, hα]
  have heval (R : ℝ) :
      ∫ s in (-R)..R, Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (s : ℂ)) =
        (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (R : ℂ)) -
         Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (-R : ℂ))) /
        (2 * Real.pi * Complex.I * (α : ℂ)) := by
    let c : ℂ := 2 * Real.pi * Complex.I * (α : ℂ)
    have hd (s : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
        (Complex.exp (c * (s : ℂ))) s := by
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul c
      have h2 := (Complex.hasDerivAt_exp (c * (s : ℂ))).comp s h1
      have h3 := h2.div_const c
      rwa [mul_div_cancel_right₀ _ hne] at h3
    have hi : IntervalIntegrable (fun s : ℝ => Complex.exp (c * (s : ℂ)))
        MeasureTheory.volume (-R) R :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi]
    simp [c, sub_div]
  have hbd : ∀ᶠ R : ℝ in atTop,
      ‖(1 / (2 * R)) • ∫ s in (-R)..R,
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (s : ℂ))‖ ≤
        1 / (2 * Real.pi * |α| * R) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [heval R, norm_smul, norm_div]
    simp only [one_div, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * R), abs_one]
    have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (R : ℂ))‖ = 1 := by
      have : 2 * Real.pi * Complex.I * (α : ℂ) * (R : ℂ) = ↑(2 * Real.pi * α * R) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (-R : ℂ))‖ = 1 := by
      have : 2 * Real.pi * Complex.I * (α : ℂ) * (-R : ℂ) = ↑(-(2 * Real.pi * α * R)) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hnum : ‖Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (R : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (-R : ℂ))‖ ≤ 2 := by
      calc _ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [h1, h2]
        _ = 2 := by norm_num
    have hden : ‖(2 : ℂ) * Real.pi * Complex.I * (α : ℂ)‖ = 2 * Real.pi * |α| := by
      simp [abs_of_pos Real.pi_pos, Complex.norm_real]
    calc (2 * R)⁻¹ * ‖(Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (R : ℂ)) -
            Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (-R : ℂ))) /
            (2 * Real.pi * Complex.I * (α : ℂ))‖
        = (2 * R)⁻¹ * (‖Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (R : ℂ)) -
            Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (-R : ℂ))‖ / (2 * Real.pi * |α|)) := by
          rw [norm_div, hden]
      _ ≤ (2 * R)⁻¹ * (2 / (2 * Real.pi * |α|)) := by gcongr
      _ = (2 * Real.pi * |α| * R)⁻¹ := by field_simp
  refine squeeze_zero_norm' hbd ?_
  have hden_pos : 0 < 2 * Real.pi * |α| := by positivity
  simpa using (tendsto_const_nhds.div_atTop
    (tendsto_id.const_mul_atTop hden_pos) : Tendsto (fun R : ℝ => 1 / (2 * Real.pi * |α| * R)) atTop (𝓝 0))

/-- Iterated 1D average over `[-R, R]^k`. -/
noncomputable def boxAvg {k : ℕ} (R : ℝ) : ((Fin k → ℝ) → ℂ) → ℂ :=
  match k with
  | 0 => fun f => f Fin.elim0
  | _ + 1 => fun f =>
      (1 / (2 * R)) • ∫ s₀ in (-R)..R, boxAvg R (fun s' => f (Fin.cons s₀ s'))

lemma boxAvg_const {k : ℕ} {R : ℝ} (hR : 0 < R) (c : ℂ) :
    boxAvg (k := k) R (fun _ => c) = c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [boxAvg, ih, intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul,
      Complex.real_smul]
    push_cast
    field_simp [hR.ne']

lemma continuous_boxAvg {α : Type*} [TopologicalSpace α] {k : ℕ} (R : ℝ)
    {f : α × (Fin k → ℝ) → ℂ} (hf : Continuous f) :
    Continuous (fun a => boxAvg R (fun s => f (a, s))) := by
  induction k generalizing α with
  | zero => exact hf.comp (continuous_id.prodMk continuous_const)
  | succ k ih =>
    simp only [boxAvg]
    refine Continuous.const_smul ?_ (1 / (2 * R) : ℝ)
    have hjoint : Continuous (fun p : α × ℝ =>
        boxAvg R (fun s' => f (p.1, Fin.cons p.2 s'))) := by
      have hcons : Continuous (fun q : (α × ℝ) × (Fin k → ℝ) => (Fin.cons q.1.2 q.2 : Fin (k + 1) → ℝ)) :=
        continuous_pi fun i => by
          cases i using Fin.cases with
          | zero => exact continuous_snd.comp continuous_fst
          | succ j => exact (continuous_apply j).comp continuous_snd
      exact ih (hf.comp ((continuous_fst.comp continuous_fst).prodMk hcons))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint (-R) R

lemma boxAvg_add {k : ℕ} (R : ℝ) {f g : (Fin k → ℝ) → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    boxAvg R (fun s => f s + g s) = boxAvg R f + boxAvg R g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [boxAvg]
    have hsub (s₀ : ℝ) :
        boxAvg R (fun s' => f (Fin.cons s₀ s') + g (Fin.cons s₀ s')) =
          boxAvg R (fun s' => f (Fin.cons s₀ s')) + boxAvg R (fun s' => g (Fin.cons s₀ s')) :=
      ih (hf.comp (continuous_const.finCons continuous_id))
         (hg.comp (continuous_const.finCons continuous_id))
    simp_rw [hsub]
    have hc1 : Continuous (fun s₀ => boxAvg R (fun s' => f (Fin.cons s₀ s'))) :=
      continuous_boxAvg R (hf.comp (continuous_fst.finCons continuous_snd))
    have hc2 : Continuous (fun s₀ => boxAvg R (fun s' => g (Fin.cons s₀ s'))) :=
      continuous_boxAvg R (hg.comp (continuous_fst.finCons continuous_snd))
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      smul_add]

lemma boxAvg_neg {k : ℕ} (R : ℝ) {g : (Fin k → ℝ) → ℂ} :
    boxAvg R (fun s => -g s) = -boxAvg R g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [boxAvg]
    have hsub (s₀ : ℝ) :
        boxAvg R (fun s' => -g (Fin.cons s₀ s')) = -boxAvg R (fun s' => g (Fin.cons s₀ s')) :=
      ih (g := fun s' => g (Fin.cons s₀ s'))
    simp_rw [hsub, intervalIntegral.integral_neg, smul_neg]

lemma boxAvg_sub {k : ℕ} (R : ℝ) {f g : (Fin k → ℝ) → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    boxAvg R (fun s => f s - g s) = boxAvg R f - boxAvg R g := by
  have : (fun s => f s - g s) = (fun s => f s + (-g) s) := by ext s; simp [sub_eq_add_neg]
  rw [this, boxAvg_add R hf hg.neg]
  change boxAvg R f + boxAvg R (fun s => -g s) = boxAvg R f - boxAvg R g
  rw [boxAvg_neg, sub_eq_add_neg]

lemma boxAvg_zero {k : ℕ} (R : ℝ) : boxAvg (k := k) R (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [boxAvg, ih]

lemma boxAvg_sum {ι : Type*} {k : ℕ} (R : ℝ) (S : Finset ι) (f : ι → (Fin k → ℝ) → ℂ)
    (hf : ∀ i ∈ S, Continuous (f i)) :
    boxAvg R (fun s => ∑ i ∈ S, f i s) = ∑ i ∈ S, boxAvg R (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact boxAvg_zero R
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hc_a : Continuous (f a) := hf a (Finset.mem_insert_self a S)
    have hc_S : Continuous (fun s => ∑ i ∈ S, f i s) :=
      continuous_finsetSum S fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [boxAvg_add R hc_a hc_S, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Norm bound on `boxAvg`. -/
lemma norm_boxAvg_le {k : ℕ} {R : ℝ} (hR : 0 < R) (f : (Fin k → ℝ) → ℂ) (M : ℝ)
    (hM : ∀ s, ‖f s‖ ≤ M) :
    ‖boxAvg R f‖ ≤ M := by
  induction k with
  | zero => exact hM _
  | succ k ih =>
    simp only [boxAvg, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * R))]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R) (C := M)
      (f := fun s₀ => boxAvg R (fun s' => f (Fin.cons s₀ s')))
      (fun s₀ _ => ih (fun s' => f (Fin.cons s₀ s')) (fun s' => hM _))
    have hlen : |R - -R| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
    rw [hlen] at hbd
    calc (1 / (2 * R)) * ‖∫ s₀ in (-R)..R, _‖
        ≤ (1 / (2 * R)) * (M * (2 * R)) := by gcongr
      _ = M := by field_simp [hR.ne']

lemma boxAvg_const_mul {k : ℕ} (R : ℝ) (a : ℂ) (f : (Fin k → ℝ) → ℂ) :
    boxAvg R (fun s => a * f s) = a * boxAvg R f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [boxAvg, ih, intervalIntegral.integral_const_mul, Complex.real_smul]
    ring

/-- Factorized `boxAvg` for an exponential of a linear form. -/
lemma boxAvg_exp_linear {d k : ℕ} (R : ℝ) (v : Fin k → Fin d → ℝ) (l : Fin d → ℤ) (c : Fin d → ℝ) :
    boxAvg R (fun s : Fin k → ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * ∑ j, (l j : ℂ) * ((c j + ∑ i, s i * v i j : ℝ) : ℂ))) =
    Complex.exp (2 * Real.pi * Complex.I * ∑ j, (l j : ℂ) * (c j : ℂ)) *
      ∏ i : Fin k, ((1 / (2 * R)) • ∫ s in (-R)..R,
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j, (l j : ℝ) * v i j : ℝ) : ℂ) * (s : ℂ))) := by
  induction k generalizing c with
  | zero => simp [boxAvg]
  | succ k ih =>
    simp only [boxAvg, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hfactor (s₀ : ℝ) :
        boxAvg R (fun s' : Fin k → ℝ =>
          Complex.exp (2 * Real.pi * Complex.I * ∑ j, (l j : ℂ) *
            ((c j + (s₀ * v 0 j + ∑ i : Fin k, s' i * v i.succ j) : ℝ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j, (l j : ℝ) * v 0 j : ℝ) : ℂ) * (s₀ : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * ∑ j, (l j : ℂ) * (c j : ℂ)) *
            ∏ i : Fin k, ((1 / (2 * R)) • ∫ s in (-R)..R,
              Complex.exp (2 * Real.pi * Complex.I *
                ((∑ j, (l j : ℝ) * v i.succ j : ℝ) : ℂ) * (s : ℂ)))) := by
      have hrw (s' : Fin k → ℝ) :
          (2 : ℂ) * Real.pi * Complex.I * ∑ j, (l j : ℂ) *
            ((c j + (s₀ * v 0 j + ∑ i : Fin k, s' i * v i.succ j) : ℝ) : ℂ) =
          (2 : ℂ) * Real.pi * Complex.I * ((∑ j, (l j : ℝ) * v 0 j : ℝ) : ℂ) * (s₀ : ℂ) +
          (2 : ℂ) * Real.pi * Complex.I * ∑ j, (l j : ℂ) *
            ((c j + ∑ i : Fin k, s' i * v i.succ j : ℝ) : ℂ) := by
        push_cast
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        rw [add_left_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_; ring
      simp_rw [hrw, Complex.exp_add]
      rw [boxAvg_const_mul, ih (fun i => v i.succ) c]
    simp_rw [hfactor]
    rw [intervalIntegral.integral_mul_const]
    simp only [Complex.real_smul]
    ring

/-- Pontryagin duality / Kronecker criterion for the span of `v` in `𝕋^d`. -/
theorem mem_closure_span_of_perp_int {d k : ℕ}
    (v : Fin k → Fin d → ℝ) (c : Fin d → ℝ)
    (hint : ∀ l : Fin d → ℤ, (∀ i, ∑ j, (l j : ℝ) * v i j = 0) →
      ∃ z : ℤ, ∑ j, (l j : ℝ) * c j = (z : ℝ)) :
    projTorus c ∈ closure (Set.range fun s : Fin k → ℝ => projTorus (∑ i, s i • v i)) := by
  let G0_sub : AddSubgroup (Torus d) :=
    AddSubgroup.closure (Set.range fun s : Fin k → ℝ => projTorus (∑ i, s i • v i))
  let G : AddSubgroup (Torus d) := G0_sub.topologicalClosure
  have hG_eq : (G : Set (Torus d)) =
      closure (Set.range fun s : Fin k → ℝ => projTorus (∑ i, s i • v i)) := by
    have hsub : (G0_sub : Set (Torus d)) =
        Set.range fun s : Fin k → ℝ => projTorus (∑ i, s i • v i) := by
      ext y
      constructor
      · intro hy
        induction hy using AddSubgroup.closure_induction with
        | mem x hx => exact hx
        | zero => exact ⟨0, by simp⟩
        | add x y _ _ hx hy =>
          rcases hx with ⟨s₁, rfl⟩
          rcases hy with ⟨s₂, rfl⟩
          refine ⟨s₁ + s₂, ?_⟩
          rw [← map_add]; simp [add_smul, Finset.sum_add_distrib]
        | neg x _ hx =>
          rcases hx with ⟨s, rfl⟩
          refine ⟨-s, ?_⟩
          rw [← map_neg]; simp [Finset.sum_neg_distrib]
      · exact fun hy => AddSubgroup.subset_closure hy
    change closure (G0_sub : Set (Torus d)) = _
    rw [hsub]
  rw [← hG_eq]
  by_contra hc
  have hG_closed : IsClosed (G : Set (Torus d)) := G0_sub.isClosed_topologicalClosure
  let H : Set (Torus d) := (fun x => projTorus c + x) '' (G : Set (Torus d))
  have hH_closed' : IsClosed H := (Homeomorph.addLeft (projTorus c)).isClosedMap _ hG_closed
  have hdisj : Disjoint (G : Set (Torus d)) H := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨y, hy, rfl⟩
    have : projTorus c = (projTorus c + y) - y := by abel
    rw [this] at hc
    exact hc (G.sub_mem hx hy)
  obtain ⟨f, hfG, hfH, hf01⟩ := exists_continuous_zero_one_of_isClosed hG_closed hH_closed' hdisj
  let fc : C(Torus d, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hdense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (trigSubalg d) (trigSubalg_separatesPoints d)
  have hmem : fc ∈ (trigSubalg d).topologicalClosure := by
    rw [hdense]; trivial
  have hnear : ∃ P ∈ trigSubalg d, ‖P - fc‖ < 1 / 4 := by
    have hmem' : fc ∈ closure ((trigSubalg d : Set C(Torus d, ℂ))) := hmem
    rw [Metric.mem_closure_iff] at hmem'
    obtain ⟨P, hP, hdist⟩ := hmem' (1 / 4) (by norm_num)
    exact ⟨P, hP, by simpa [dist_eq_norm, norm_sub_rev] using hdist⟩
  obtain ⟨P, ⟨S, a, rfl⟩, hPerr⟩ := hnear
  have hPpoint (x : Torus d) : ‖(∑ l ∈ S, a l • charFun l) x - (f x : ℂ)‖ < 1 / 4 :=
    (ContinuousMap.norm_coe_le_norm _ x).trans_lt hPerr
  -- Average of P(w(s)) and P(c + w(s)) converge to the same limit
  have hlim (b : Fin d → ℝ) :
      Tendsto (fun R : ℝ =>
        boxAvg R (fun s : Fin k → ℝ =>
          (∑ l ∈ S, a l • charFun l) (projTorus (b + ∑ i, s i • v i))))
        atTop
        (𝓝 (∑ l ∈ S, if (∀ i, ∑ j, (l j : ℝ) * v i j = 0)
          then a l * Complex.exp (2 * Real.pi * Complex.I * ∑ j, (l j : ℂ) * (b j : ℂ))
          else 0)) := by
    have heq (R : ℝ) :
        boxAvg R (fun s : Fin k → ℝ =>
          (∑ l ∈ S, a l • charFun l) (projTorus (b + ∑ i, s i • v i))) =
        ∑ l ∈ S, a l *
          (Complex.exp (2 * Real.pi * Complex.I * ∑ j, (l j : ℂ) * (b j : ℂ)) *
            ∏ i : Fin k, ((1 / (2 * R)) • ∫ s in (-R)..R,
              Complex.exp (2 * Real.pi * Complex.I *
                ((∑ j, (l j : ℝ) * v i j : ℝ) : ℂ) * (s : ℂ)))) := by
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, charFun_apply_proj]
      rw [boxAvg_sum R S _ (fun l _ => by
        refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul ?_))
        refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
        exact Complex.continuous_ofReal.comp (continuous_const.add
          (by
            have : Continuous (fun s : Fin k → ℝ => ∑ i, s i * v i j) :=
              continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
            simpa [Finset.sum_apply, Pi.smul_apply] using this)))]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [boxAvg_const_mul]
      congr 1
      have harg : (fun s : Fin k → ℝ =>
          Complex.exp (2 * Real.pi * Complex.I * ∑ j, (l j : ℂ) * (((b + ∑ i, s i • v i) j : ℝ) : ℂ))) =
        (fun s : Fin k → ℝ =>
          Complex.exp (2 * Real.pi * Complex.I * ∑ j, (l j : ℂ) * ((b j + ∑ i, s i * v i j : ℝ) : ℂ))) := by
        ext s; simp [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      rw [harg, boxAvg_exp_linear]
    simp_rw [heq]
    refine tendsto_finsetSum S fun l _ => ?_
    by_cases hperp : ∀ i, ∑ j, (l j : ℝ) * v i j = 0
    · simp only [if_pos hperp]
      have hprod (R : ℝ) (hR : 0 < R) :
          (∏ i : Fin k, ((1 / (2 * R)) • ∫ s in (-R)..R,
            Complex.exp (2 * Real.pi * Complex.I *
              ((∑ j, (l j : ℝ) * v i j : ℝ) : ℂ) * (s : ℂ)))) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        simp only [hperp i, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
          intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, Complex.real_smul, mul_one]
        push_cast; field_simp [hR.ne']
      refine (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [hprod R hR, mul_one]
    · simp only [if_neg hperp]
      push Not at hperp
      obtain ⟨i₀, hi₀⟩ := hperp
      have hprod0 :
          Tendsto (fun R : ℝ =>
            ∏ i : Fin k, ((1 / (2 * R)) • ∫ s in (-R)..R,
              Complex.exp (2 * Real.pi * Complex.I *
                ((∑ j, (l j : ℝ) * v i j : ℝ) : ℂ) * (s : ℂ))))
            atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun R : ℝ =>
            ‖(1 / (2 * R)) • ∫ s in (-R)..R,
              Complex.exp (2 * Real.pi * Complex.I *
                ((∑ j, (l j : ℝ) * v i₀ j : ℝ) : ℂ) * (s : ℂ))‖) ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
          rw [norm_prod]
          calc ∏ i : Fin k, ‖(1 / (2 * R)) • ∫ s in (-R)..R,
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((∑ j, (l j : ℝ) * v i j : ℝ) : ℂ) * (s : ℂ))‖
              = ‖(1 / (2 * R)) • ∫ s in (-R)..R,
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((∑ j, (l j : ℝ) * v i₀ j : ℝ) : ℂ) * (s : ℂ))‖ *
                ∏ i ∈ Finset.univ.erase i₀, ‖(1 / (2 * R)) • ∫ s in (-R)..R,
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((∑ j, (l j : ℝ) * v i j : ℝ) : ℂ) * (s : ℂ))‖ :=
                (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)).symm
            _ ≤ ‖(1 / (2 * R)) • ∫ s in (-R)..R,
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((∑ j, (l j : ℝ) * v i₀ j : ℝ) : ℂ) * (s : ℂ))‖ * 1 := by
                refine mul_le_mul_of_nonneg_left (Finset.prod_le_one (fun _ _ => norm_nonneg _) ?_) (norm_nonneg _)
                intro i _
                rw [norm_smul, Real.norm_of_nonneg (by positivity)]
                have hbd1 := intervalIntegral.norm_integral_le_of_norm_le_const
                  (a := -R) (b := R) (C := 1)
                  (f := fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I *
                    ((∑ j, (l j : ℝ) * v i j : ℝ) : ℂ) * (s : ℂ)))
                  (fun s _ => by
                    have : (2 : ℂ) * Real.pi * Complex.I *
                        ((∑ j, (l j : ℝ) * v i j : ℝ) : ℂ) * (s : ℂ) =
                      ↑(2 * Real.pi * (∑ j, (l j : ℝ) * v i j) * s) * Complex.I := by
                      push_cast; ring
                    rw [this, Complex.norm_exp_ofReal_mul_I])
                rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)] at hbd1
                calc (1 / (2 * R)) * ‖_‖ ≤ (1 / (2 * R)) * (1 * (2 * R)) := by gcongr
                  _ = 1 := by field_simp [hR.ne']
            _ = _ := mul_one _
        · exact tendsto_zero_iff_norm_tendsto_zero.mp (box_avg_exp_tendsto_zero hi₀)
      simpa using (hprod0.const_mul (Complex.exp (2 * Real.pi * Complex.I *
        ∑ j, (l j : ℂ) * (b j : ℂ)))).const_mul (a l)
  have hlim_eq :
      (∑ l ∈ S, if (∀ i, ∑ j, (l j : ℝ) * v i j = 0)
        then a l * Complex.exp (2 * Real.pi * Complex.I * ∑ j, (l j : ℂ) * ((0 : Fin d → ℝ) j : ℂ))
        else 0) =
      (∑ l ∈ S, if (∀ i, ∑ j, (l j : ℝ) * v i j = 0)
        then a l * Complex.exp (2 * Real.pi * Complex.I * ∑ j, (l j : ℂ) * (c j : ℂ))
        else 0) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hperp : ∀ i, ∑ j, (l j : ℝ) * v i j = 0
    · simp only [if_pos hperp, Pi.zero_apply, Complex.ofReal_zero, mul_zero,
        Finset.sum_const_zero, Complex.exp_zero, mul_one]
      obtain ⟨z, hz⟩ := hint l hperp
      have hzc : ∑ j, (l j : ℂ) * (c j : ℂ) = (z : ℂ) := by exact_mod_cast hz
      rw [hzc]
      have : Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) = 1 := by
        rw [show (2 : ℂ) * Real.pi * Complex.I * (z : ℂ) = (z : ℂ) * (2 * Real.pi * Complex.I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I z
      rw [this, mul_one]
    · simp [hperp]
  -- Compare real parts: limit at 0 is ≤ 1/4, limit at c is ≥ 3/4
  let L := ∑ l ∈ S, if (∀ i, ∑ j, (l j : ℝ) * v i j = 0)
    then a l * Complex.exp (2 * Real.pi * Complex.I * ∑ j, (l j : ℂ) * ((0 : Fin d → ℝ) j : ℂ))
    else 0
  have hL0 : L.re ≤ 1 / 4 := by
    have hre := (Complex.continuous_re.tendsto L).comp (hlim 0)
    refine le_of_tendsto hre ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hbd (s : Fin k → ℝ) :
        ‖(∑ l ∈ S, a l • charFun l) (projTorus (0 + ∑ i, s i • v i))‖ ≤ 1 / 4 := by
      have hmemG : projTorus (0 + ∑ i, s i • v i) ∈ (G : Set (Torus d)) := by
        rw [zero_add, hG_eq]
        exact subset_closure ⟨s, rfl⟩
      have h0 : f (projTorus (0 + ∑ i, s i • v i)) = 0 := hfG hmemG
      have hp := hPpoint (projTorus (0 + ∑ i, s i • v i))
      rw [h0] at hp
      have hp' : ‖(∑ l ∈ S, a l • charFun l) (projTorus (0 + ∑ i, s i • v i))‖ < 1 / 4 := by
        simpa using hp
      exact hp'.le
    calc (boxAvg R _).re ≤ ‖boxAvg R _‖ := Complex.re_le_norm _
      _ ≤ 1 / 4 := norm_boxAvg_le hR _ (1 / 4) hbd
  have hLc : 3 / 4 ≤ L.re := by
    have hlim_c : Tendsto (fun R : ℝ =>
        boxAvg R (fun s : Fin k → ℝ =>
          (∑ l ∈ S, a l • charFun l) (projTorus (c + ∑ i, s i • v i)))) atTop (𝓝 L) := by
      simpa only [L, hlim_eq] using hlim c
    have hre := (Complex.continuous_re.tendsto L).comp hlim_c
    refine ge_of_tendsto hre ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hbd (s : Fin k → ℝ) :
        ‖(∑ l ∈ S, a l • charFun l) (projTorus (c + ∑ i, s i • v i)) - 1‖ ≤ 1 / 4 := by
      have hmemH : projTorus (c + ∑ i, s i • v i) ∈ H := by
        refine ⟨projTorus (∑ i, s i • v i), ?_, by rw [map_add]⟩
        rw [hG_eq]; exact subset_closure ⟨s, rfl⟩
      have h1 : f (projTorus (c + ∑ i, s i • v i)) = 1 := hfH hmemH
      have hp := hPpoint (projTorus (c + ∑ i, s i • v i))
      rw [h1] at hp
      have hp' : ‖(∑ l ∈ S, a l • charFun l) (projTorus (c + ∑ i, s i • v i)) - 1‖ < 1 / 4 := by
        simpa using hp
      exact hp'.le
    have hsub :
        boxAvg R (fun s => (∑ l ∈ S, a l • charFun l) (projTorus (c + ∑ i, s i • v i))) - 1 =
        boxAvg R (fun s => (∑ l ∈ S, a l • charFun l) (projTorus (c + ∑ i, s i • v i)) - 1) := by
      have hcontP : Continuous (fun s : Fin k → ℝ =>
          (∑ l ∈ S, a l • charFun l) (projTorus (c + ∑ i, s i • v i))) :=
        (∑ l ∈ S, a l • charFun l).continuous.comp
          (continuous_projTorus.comp (continuous_const.add
            (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)))
      rw [boxAvg_sub R hcontP continuous_const, boxAvg_const hR (1 : ℂ)]
    have hnorm := norm_boxAvg_le hR
      (fun s => (∑ l ∈ S, a l • charFun l) (projTorus (c + ∑ i, s i • v i)) - 1) (1 / 4) hbd
    rw [← hsub] at hnorm
    have := (Complex.abs_re_le_norm _).trans hnorm
    simp only [Complex.sub_re, Complex.one_re] at this
    change 3 / 4 ≤ (boxAvg R (fun s => (∑ l ∈ S, a l • charFun l) (projTorus (c + ∑ i, s i • v i)))).re
    linarith [abs_le.mp this]
  linarith

/-- Uniform recurrence of a one-parameter ray on the closure of its orbit in `𝕋^d`. -/
lemma uniform_recurrence_ray {d : ℕ} (v : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (a : ℝ) (g : Torus d),
      g ∈ closure (Set.range fun t : ℝ => projTorus (t • v)) →
      ∃ t ∈ Set.Icc a (a + M), dist (projTorus (t • v)) g < ε := by
  let G := closure (Set.range fun t : ℝ => projTorus (t • v))
  have hG_compact : IsCompact G := isClosed_closure.isCompact
  have hG_add : ∀ x ∈ G, ∀ y ∈ G, x + y ∈ G := by
    intro x hx y hy
    have hmem : x + y ∈ (fun p : Torus d × Torus d => p.1 + p.2) ''
        closure ((Set.range fun t : ℝ => projTorus (t • v)) ×ˢ
                 (Set.range fun t : ℝ => projTorus (t • v))) := by
      refine ⟨(x, y), ?_, rfl⟩
      rw [closure_prod_eq]; exact ⟨hx, hy⟩
    refine closure_mono ?_ (image_closure_subset_closure_image continuous_add hmem)
    rintro _ ⟨⟨_, _⟩, ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩, rfl⟩
    exact ⟨s + t, by dsimp only; rw [add_smul, map_add]⟩
  have hG_neg : ∀ x ∈ G, -x ∈ G := by
    intro x hx
    refine closure_mono ?_ (image_closure_subset_closure_image continuous_neg ⟨x, hx, rfl⟩)
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨-t, by dsimp only; rw [neg_smul, map_neg]⟩
  have hG_zero : (0 : Torus d) ∈ G := subset_closure ⟨0, by simp⟩
  -- Positive recurrence: for any L > 0 and δ > 0, ∃ p ≥ L with ‖projTorus (p • v)‖ < δ.
  have hrec_ge : ∀ (L δ : ℝ), 0 < δ → ∃ p : ℝ, L ≤ p ∧ ‖projTorus (p • v)‖ < δ := by
    intro L δ hδ
    let step : ℝ := max 1 L
    obtain ⟨F, hFfin, hF⟩ := (isCompact_univ (X := Torus d)).elim_finite_subcover_image
      (c := fun y : Torus d => Metric.ball y (δ / 2))
      (fun y _ => Metric.isOpen_ball)
      (fun x _ => Set.mem_biUnion (Set.mem_univ x) (Metric.mem_ball_self (half_pos hδ)))
    -- Re-extract using finite_cover
    let f : ℕ → Torus d := fun n => projTorus (((n : ℝ) * step) • v)
    obtain ⟨F0, hF0sub, hF0fin, hF0⟩ := (isCompact_univ (X := Torus d)).elim_finite_subcover_image
      (c := fun y : Torus d => Metric.ball y (δ / 2))
      (fun y _ => Metric.isOpen_ball)
      (fun x _ => Set.mem_biUnion (Set.mem_univ x) (Metric.mem_ball_self (half_pos hδ)))
    have hmemF : ∀ n : ℕ, ∃ y : F0, dist (f n) y.1 < δ / 2 := by
      intro n
      have := hF0 (Set.mem_univ (f n))
      rw [Set.mem_iUnion₂] at this
      obtain ⟨y, hy, hby⟩ := this
      exact ⟨⟨y, hy⟩, Metric.mem_ball.mp hby⟩
    choose g hgd using hmemF
    have : Finite F0 := hF0fin.to_subtype
    obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite g
    wlog hlt : m < n generalizing m n
    · exact this n m hmn.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)
    refine ⟨((n - m : ℕ) : ℝ) * step, ?_, ?_⟩
    · have h1 : (1 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
      calc L ≤ step := le_max_right _ _
        _ = 1 * step := (one_mul _).symm
        _ ≤ ((n - m : ℕ) : ℝ) * step := by gcongr
    · have hsub : projTorus ((((n - m : ℕ) : ℝ) * step) • v) = f n - f m := by
        simp only [f, ← map_sub, ← sub_smul, ← sub_mul, Nat.cast_sub hlt.le]
      rw [hsub, ← dist_eq_norm]
      have htri := dist_triangle (f n) (g n).1 (f m)
      have hgm : dist (g n).1 (f m) < δ / 2 := by
        rw [← heq, dist_comm]; exact hgd m
      linarith [hgd n]
  -- Cover G by finitely many open balls of radius ε/4 centered at points of the ray.
  classical
  obtain ⟨F, hFsub, hFfin, hFcov⟩ :=
    hG_compact.elim_finite_subcover_image
      (c := fun y : Torus d => Metric.ball y (ε / 4))
      (fun y _ => Metric.isOpen_ball)
      (fun g hg => Set.mem_biUnion hg (Metric.mem_ball_self (by linarith)))
  have hpts : ∀ y ∈ F, ∃ s : ℝ, dist (projTorus (s • v)) y < ε / 4 := by
    intro y hy
    have hmem := hFsub hy
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨_, ⟨s, rfl⟩, hd⟩ := hmem (ε / 4) (by linarith)
    exact ⟨s, by rwa [dist_comm]⟩
  choose s hs using fun y : F => hpts y.1 y.2
  have hnonemp : (hFfin.toFinset).Nonempty := by
    have h0 := hFcov hG_zero
    rw [Set.mem_iUnion₂] at h0
    obtain ⟨y, hy, _⟩ := h0
    exact ⟨y, hFfin.mem_toFinset.mpr hy⟩
  -- Make all s_y ≥ 0 using a single large positive return time p ≥ -s_y with ‖projTorus (p • v)‖ < ε / 4.
  have hshift : ∃ t : F → ℝ, (∀ y, 0 ≤ t y) ∧ ∀ y, dist (projTorus (t y • v)) y.1 < ε / 2 := by
    have hone : ∀ y : F, ∃ ty : ℝ, 0 ≤ ty ∧ dist (projTorus (ty • v)) y.1 < ε / 2 := by
      intro y
      by_cases hsy : 0 ≤ s y
      · exact ⟨s y, hsy, (hs y).trans (by linarith)⟩
      · obtain ⟨p, hpL, hpn⟩ := hrec_ge (-s y) (ε / 4) (by linarith)
        refine ⟨s y + p, by linarith, ?_⟩
        have hd1 : dist (projTorus ((s y + p) • v)) (projTorus (s y • v)) < ε / 4 := by
          rw [add_smul, map_add, dist_eq_norm, add_sub_cancel_left]
          exact hpn
        linarith [dist_triangle (projTorus ((s y + p) • v)) (projTorus (s y • v)) y.1, hs y]
    choose t ht0 htd using hone
    exact ⟨t, ht0, htd⟩
  obtain ⟨t, ht0, htd⟩ := hshift
  let M : ℝ := 1 + (hFfin.toFinset.sup' hnonemp (fun y => if h : y ∈ F then t ⟨y, h⟩ else 0))
  refine ⟨M, ?_, ?_⟩
  · have ⟨y, hy⟩ := hnonemp
    have hy' := hFfin.mem_toFinset.mp hy
    have h1 : (if h : y ∈ F then t ⟨y, h⟩ else 0) ≤
        hFfin.toFinset.sup' hnonemp (fun y => if h : y ∈ F then t ⟨y, h⟩ else 0) :=
      Finset.le_sup' (s := hFfin.toFinset) (f := fun y => if h : y ∈ F then t ⟨y, h⟩ else 0) hy
    rw [dif_pos hy'] at h1
    linarith [ht0 ⟨y, hy'⟩]
  · intro a g hg
    have hdiff : g - projTorus (a • v) ∈ G := by
      rw [sub_eq_add_neg]
      exact hG_add _ hg _ (hG_neg _ (subset_closure ⟨a, rfl⟩))
    have h0 := hFcov hdiff
    rw [Set.mem_iUnion₂] at h0
    obtain ⟨y, hyF, hball⟩ := h0
    refine ⟨a + t ⟨y, hyF⟩, ?_, ?_⟩
    · refine ⟨by linarith [ht0 ⟨y, hyF⟩], ?_⟩
      have h1 : (if h : y ∈ F then t ⟨y, h⟩ else 0) ≤
          hFfin.toFinset.sup' hnonemp (fun y => if h : y ∈ F then t ⟨y, h⟩ else 0) :=
        Finset.le_sup' (s := hFfin.toFinset) (f := fun y => if h : y ∈ F then t ⟨y, h⟩ else 0)
          (hFfin.mem_toFinset.mpr hyF)
      rw [dif_pos hyF] at h1
      linarith
    · have hd1 : dist (projTorus ((a + t ⟨y, hyF⟩) • v)) (projTorus (a • v) + y) < ε / 2 := by
        rw [add_smul, map_add, dist_add_left]
        exact htd ⟨y, hyF⟩
      have hd2 : dist (projTorus (a • v) + y) g < ε / 4 := by
        rw [dist_eq_norm, show projTorus (a • v) + y - g = y - (g - projTorus (a • v)) by abel,
          ← dist_eq_norm, dist_comm]
        exact Metric.mem_ball.mp hball
      linarith [dist_triangle (projTorus ((a + t ⟨y, hyF⟩) • v)) (projTorus (a • v) + y) g]

/-- Escalating continuous curves are dense in the closure of `K + span(v)` mod `ℤ^d`. -/
theorem escalating_dense {d : ℕ} :
    ∀ {k : ℕ} (K : AddSubgroup (Torus d)), IsClosed (K : Set (Torus d)) →
    ∀ (v : Fin k → Fin d → ℝ) (R : ℝ) (t : Fin k → ℝ → ℝ),
      (∀ i, ContinuousOn (t i) (Set.Ici R)) →
      (∀ i, Tendsto (t i) atTop atTop) →
      (∀ i : Fin k, ∃ R' ≥ R, StrictMonoOn (t i) (Set.Ici R')) →
      (∀ i j : Fin k, i.val < j.val → ∀ M : ℝ,
        ∃ R' ≥ R, StrictMonoOn (fun u => t i u - M * t j u) (Set.Ici R')) →
      ∀ (g : Torus d),
        g ∈ closure ((K : Set (Torus d)) +
          Set.range fun s : Fin k → ℝ => projTorus (∑ i, s i • v i)) →
        ∀ (ε : ℝ), 0 < ε → ∀ (R₀ : ℝ), R ≤ R₀ →
        ∃ u ≥ R₀, ∃ y ∈ K, dist (projTorus (∑ i, t i u • v i) + y) g < ε
  | 0, K, hK, v, _, _, _, _, _, _, g, hg, ε, hε, R₀, _ => by
    have hset : ((K : Set (Torus d)) +
        Set.range fun s : Fin 0 → ℝ => projTorus (∑ i, s i • v i)) = (K : Set (Torus d)) := by
      ext x; simp
    rw [hset, hK.closure_eq] at hg
    exact ⟨R₀, le_rfl, g, hg, by simpa using hε⟩
  | k + 1, K, hK, v, R, t, hcont, htend, hmono, hinc, g, hg, ε, hε, R₀, hR₀ => by
    let G0 : Set (Torus d) := closure (Set.range fun s : ℝ => projTorus (s • v 0))
    let K0 : AddSubgroup (Torus d) :=
      K ⊔ AddSubgroup.closure (Set.range fun s : ℝ => projTorus (s • v 0))
    let K' : AddSubgroup (Torus d) := K0.topologicalClosure
    have hK'_closed : IsClosed (K' : Set (Torus d)) := K0.isClosed_topologicalClosure
    have hK'_eq : (K' : Set (Torus d)) =
        closure ((K : Set (Torus d)) + Set.range fun s : ℝ => projTorus (s • v 0)) := by
      have hsup : ((K ⊔ AddSubgroup.closure (Set.range fun s : ℝ => projTorus (s • v 0)) :
            AddSubgroup (Torus d)) : Set (Torus d)) =
          (K : Set (Torus d)) + Set.range fun s : ℝ => projTorus (s • v 0) := by
        have hray : ((AddSubgroup.closure (Set.range fun s : ℝ => projTorus (s • v 0)) :
              AddSubgroup (Torus d)) : Set (Torus d)) =
            Set.range fun s : ℝ => projTorus (s • v 0) := by
          ext x
          constructor
          · intro hx
            induction hx using AddSubgroup.closure_induction with
            | mem y hy => exact hy
            | zero => exact ⟨0, by simp⟩
            | add y z _ _ hy hz =>
              rcases hy with ⟨a, rfl⟩; rcases hz with ⟨b, rfl⟩
              exact ⟨a + b, by dsimp only; rw [add_smul, map_add]⟩
            | neg y _ hy =>
              rcases hy with ⟨a, rfl⟩
              exact ⟨-a, by dsimp only; rw [neg_smul, map_neg]⟩
          · exact fun hx => AddSubgroup.subset_closure hx
        ext x
        rw [Set.mem_add]
        constructor
        · intro hx
          change x ∈ (K ⊔ AddSubgroup.closure _) at hx
          rw [AddSubgroup.mem_sup] at hx
          rcases hx with ⟨a, ha, b, hb, rfl⟩
          exact ⟨a, ha, b, by rwa [← hray], rfl⟩
        · rintro ⟨a, ha, b, hb, rfl⟩
          exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left ha)
            (AddSubgroup.mem_sup_right (AddSubgroup.subset_closure hb))
      change closure ((K ⊔ AddSubgroup.closure _ : AddSubgroup (Torus d)) : Set (Torus d)) = _
      rw [hsup]
    have hg' : g ∈ closure ((K' : Set (Torus d)) +
        Set.range fun s : Fin k → ℝ => projTorus (∑ i : Fin k, s i • v i.succ)) := by
      refine closure_mono ?_ hg
      rintro _ ⟨y, hyK, _, ⟨s, rfl⟩, rfl⟩
      refine ⟨y + projTorus (s 0 • v 0), ?_, projTorus (∑ i : Fin k, s i.succ • v i.succ),
        ⟨fun i => s i.succ, rfl⟩, ?_⟩
      · exact K0.le_topologicalClosure (AddSubgroup.add_mem _
          (AddSubgroup.mem_sup_left hyK)
          (AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ⟨s 0, rfl⟩)))
      · dsimp only
        rw [Fin.sum_univ_succ, map_add]; abel
    have hmono' : ∀ i : Fin k, ∃ R' ≥ R, StrictMonoOn (t i.succ) (Set.Ici R') :=
      fun i => hmono i.succ
    have hinc' : ∀ i j : Fin k, i.val < j.val → ∀ M : ℝ,
        ∃ R' ≥ R, StrictMonoOn (fun u => t i.succ u - M * t j.succ u) (Set.Ici R') :=
      fun i j hij M => hinc i.succ j.succ (by simp [hij]) M
    obtain ⟨M, hMpos, hrec⟩ := uniform_recurrence_ray (v 0) (show 0 < ε / 6 by linarith)
    cases k with
    | zero =>
      -- Base step k + 1 = 1: K' + 0 = K', just use IVT on t 0!
      have hset : ((K' : Set (Torus d)) +
          Set.range fun s : Fin 0 → ℝ => projTorus (∑ i : Fin 0, s i • v i.succ)) =
          (K' : Set (Torus d)) := by
        ext x; constructor
        · rintro ⟨y, hy, _, ⟨s, rfl⟩, rfl⟩; simpa using hy
        · intro hx; exact ⟨x, hx, 0, ⟨Fin.elim0, by simp⟩, by simp⟩
      rw [hset, hK'_closed.closure_eq] at hg'
      have hg_near : ∃ y ∈ K, ∃ z0 ∈ G0, dist (y + z0) g < ε / 2 := by
        have hgm : g ∈ (K' : Set (Torus d)) := hg'
        rw [hK'_eq, Metric.mem_closure_iff] at hgm
        obtain ⟨_, ⟨y, hyK, _, ⟨s, rfl⟩, rfl⟩, hd⟩ := hgm (ε / 2) (by linarith)
        exact ⟨y, hyK, projTorus (s • v 0), subset_closure ⟨s, rfl⟩, by rwa [dist_comm]⟩
      obtain ⟨y, hyK, z0, hz0, hyz⟩ := hg_near
      obtain ⟨τ, hτ, hτd⟩ := hrec (t 0 R₀) z0 hz0
      obtain ⟨u2, htu2, hu2⟩ := ((htend 0).eventually (eventually_ge_atTop (t 0 R₀ + M)) |>.and
        (eventually_ge_atTop R₀)).exists
      have hmemIcc : τ ∈ Set.Icc (t 0 R₀) (t 0 u2) := ⟨hτ.1, hτ.2.trans htu2⟩
      obtain ⟨u, huI, huval⟩ := intermediate_value_Icc hu2
        ((hcont 0).mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hR₀))) hmemIcc
      refine ⟨u, huI.1, y, hyK, ?_⟩
      have hsum : (∑ i : Fin 1, t i u • v i) = τ • v 0 := by
        simp [huval]
      rw [hsum, add_comm _ y]
      have hd1 : dist (y + projTorus (τ • v 0)) (y + z0) < ε / 6 := by
        rw [dist_add_left]; exact hτd
      linarith [dist_triangle (y + projTorus (τ • v 0)) (y + z0) g]
    | succ m =>
      -- Step k + 1 = m + 2: peel off v 0, use IH on K' with (v 1, ..., v_{m+1})!
      let normSum : ℝ := 1 + ∑ i : Fin (m + 1), ‖v i.succ‖
      have hns_pos : 0 < normSum := by
        have : 0 ≤ ∑ i : Fin (m + 1), ‖v i.succ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        linarith
      let δ : ℝ := ε / (6 * normSum)
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨Ra, hRa, hmono01⟩ := hinc 0 1 (by simp) (M / δ)
      choose Rtail hRtail htail using fun j : Fin (m + 1) => hmono j.succ
      choose Rdiff hRdiff hdiff using fun j : Fin m => hinc 1 j.succ.succ (by simp) 1
      let R1 : ℝ := max (max R₀ Ra)
        (max (Finset.univ.sup' Finset.univ_nonempty Rtail)
             (if h : 0 < m then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) Rdiff else R))
      have hR1_R : R ≤ R1 := le_trans hR₀ (le_trans (le_max_left _ _) (le_max_left _ _))
      have hR1_R0 : R₀ ≤ R1 := le_trans (le_max_left _ _) (le_max_left _ _)
      have hR1_Ra : Ra ≤ R1 := le_trans (le_max_right _ _) (le_max_left _ _)
      have hR1_tail (j : Fin (m + 1)) : Rtail j ≤ R1 :=
        le_trans (Finset.le_sup' Rtail (Finset.mem_univ j))
          (le_trans (le_max_left _ _) (le_max_right _ _))
      obtain ⟨u1, hu1, y', hy'K', hdist1⟩ :=
        escalating_dense K' hK'_closed (fun i => v i.succ) R (fun i => t i.succ)
          (fun i => hcont i.succ) (fun i => htend i.succ) hmono' hinc' g hg' (ε / 3) (by linarith) R1 hR1_R
      have hy'_near : ∃ y ∈ K, ∃ z0 ∈ G0, dist (y + z0) y' < ε / 6 := by
        have hy'mem : y' ∈ (K' : Set (Torus d)) := hy'K'
        rw [hK'_eq, Metric.mem_closure_iff] at hy'mem
        obtain ⟨_, ⟨y, hyK, _, ⟨s, rfl⟩, rfl⟩, hd⟩ := hy'mem (ε / 6) (by linarith)
        exact ⟨y, hyK, projTorus (s • v 0), subset_closure ⟨s, rfl⟩, by rwa [dist_comm]⟩
      obtain ⟨y, hyK, z0, hz0, hyz⟩ := hy'_near
      obtain ⟨u_hi, ht_hi, hu_hi⟩ := ((htend 1).eventually (eventually_ge_atTop (t 1 u1 + δ)) |>.and
        (eventually_ge_atTop u1)).exists
      have hmem_t1 : t 1 u1 + δ ∈ Set.Icc (t 1 u1) (t 1 u_hi) := ⟨by linarith, ht_hi⟩
      obtain ⟨u2, hu2I, hu2eq⟩ := intermediate_value_Icc hu_hi
        ((hcont 1).mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (le_trans hR1_R hu1))))
        hmem_t1
      have hu1_lt_u2 : u1 < u2 := by
        rcases eq_or_lt_of_le hu2I.1 with rfl | hlt
        · linarith
        · exact hlt
      have hgap0 : t 0 u1 + M < t 0 u2 := by
        have hsm := hmono01 (le_trans hR1_Ra hu1) (le_trans hR1_Ra (hu1.trans hu2I.1)) hu1_lt_u2
        have hMδ : M / δ * (t 1 u2 - t 1 u1) = M := by
          rw [hu2eq, add_sub_cancel_left]; field_simp [hδ_pos.ne']
        linarith
      obtain ⟨τ, hτ, hτd⟩ := hrec (t 0 u1) z0 hz0
      obtain ⟨u, huI, huval⟩ := intermediate_value_Icc hu2I.1
        ((hcont 0).mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (le_trans hR1_R hu1))))
        ⟨hτ.1, hτ.2.trans hgap0.le⟩
      refine ⟨u, le_trans hR1_R0 (le_trans hu1 huI.1), y, hyK, ?_⟩
      have htail_move : dist (projTorus (∑ j : Fin (m + 1), t j.succ u • v j.succ))
          (projTorus (∑ j : Fin (m + 1), t j.succ u1 • v j.succ)) < ε / 3 := by
        refine (dist_projTorus_sub_le _ _).trans_lt ?_
        calc ‖(∑ j : Fin (m + 1), t j.succ u • v j.succ) -
                (∑ j : Fin (m + 1), t j.succ u1 • v j.succ)‖
            = ‖∑ j : Fin (m + 1), (t j.succ u - t j.succ u1) • v j.succ‖ := by
              simp [← Finset.sum_sub_distrib, sub_smul]
          _ ≤ ∑ j : Fin (m + 1), ‖(t j.succ u - t j.succ u1) • v j.succ‖ := norm_sum_le _ _
          _ = ∑ j : Fin (m + 1), |t j.succ u - t j.succ u1| * ‖v j.succ‖ := by
              simp [norm_smul]
          _ ≤ ∑ j : Fin (m + 1), δ * ‖v j.succ‖ := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hj0 : t j.succ u1 ≤ t j.succ u :=
                (htail j).monotoneOn (le_trans (hR1_tail j) hu1)
                  (le_trans (hR1_tail j) (hu1.trans huI.1)) huI.1
              have hj1 : t j.succ u - t j.succ u1 ≤ δ := by
                have hju2 : t j.succ u ≤ t j.succ u2 :=
                  (htail j).monotoneOn (le_trans (hR1_tail j) (hu1.trans huI.1))
                    (le_trans (hR1_tail j) (hu1.trans hu2I.1)) huI.2
                cases j using Fin.cases with
                | zero =>
                  change t 1 u - t 1 u1 ≤ δ
                  change t 1 u ≤ t 1 u2 at hju2
                  linarith [hu2eq]
                | succ j' =>
                  have hm_pos : 0 < m := Nat.zero_lt_of_lt j'.isLt
                  have hR1_d : Rdiff j' ≤ R1 := by
                    refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
                    rw [dif_pos hm_pos]
                    exact Finset.le_sup' Rdiff (Finset.mem_univ j')
                  have hsd := (hdiff j').monotoneOn (le_trans hR1_d hu1)
                    (le_trans hR1_d (hu1.trans hu2I.1)) hu2I.1
                  linarith [hu2eq]
              rw [abs_of_nonneg (sub_nonneg.mpr hj0)]
              exact mul_le_mul_of_nonneg_right hj1 (norm_nonneg _)
          _ = δ * ∑ j : Fin (m + 1), ‖v j.succ‖ := (Finset.mul_sum _ _ _).symm
          _ < δ * normSum := by
              apply mul_lt_mul_of_pos_left _ hδ_pos
              simp [normSum]
          _ = ε / 6 := by simp [δ]; field_simp [hns_pos.ne']
          _ < ε / 3 := by linarith
      rw [Fin.sum_univ_succ, map_add, huval]
      let A := projTorus (∑ j : Fin (m + 1), t j.succ u • v j.succ)
      let B := projTorus (∑ j : Fin (m + 1), t j.succ u1 • v j.succ)
      have htri1 : dist (projTorus (τ • v 0) + A + y) (z0 + B + y) ≤
          dist (projTorus (τ • v 0)) z0 + dist A B := by
        rw [dist_eq_norm,
          show projTorus (τ • v 0) + A + y - (z0 + B + y) =
            (projTorus (τ • v 0) - z0) + (A - B) by abel]
        simpa [dist_eq_norm] using norm_add_le (projTorus (τ • v 0) - z0) (A - B)
      have htri2 : dist (z0 + B + y) (B + y') < ε / 6 := by
        rw [dist_eq_norm, show z0 + B + y - (B + y') = (y + z0) - y' by abel, ← dist_eq_norm]
        exact hyz
      have hfin := dist_triangle (projTorus (τ • v 0) + A + y) (z0 + B + y) g
      have hfin2 := dist_triangle (z0 + B + y) (B + y') g
      linarith

/-- Main Part 1 theorem: an escalating curve approaches `ℤ^d` arbitrarily closely. -/
theorem exists_close_int_of_escalating_curve {d k : ℕ}
    (v : Fin k → Fin d → ℝ) (c : Fin d → ℝ)
    (hint : ∀ l : Fin d → ℤ, (∀ i, ∑ j, (l j : ℝ) * v i j = 0) →
      ∃ z : ℤ, ∑ j, (l j : ℝ) * c j = (z : ℝ))
    (R : ℝ) (x : ℝ → Fin d → ℝ) (t : Fin k → ℝ → ℝ)
    (hcont : ∀ i, ContinuousOn (t i) (Set.Ici R))
    (htend : ∀ i, Tendsto (t i) atTop atTop)
    (hmono : ∀ i : Fin k, ∃ R' ≥ R, StrictMonoOn (t i) (Set.Ici R'))
    (hinc : ∀ i j : Fin k, i.val < j.val → ∀ M : ℝ,
      ∃ R' ≥ R, StrictMonoOn (fun u => t i u - M * t j u) (Set.Ici R'))
    (herr : ∀ δ > 0, ∃ R' ≥ R, ∀ u ≥ R', ∑ l, (x u l - c l - ∑ i, t i u * v i l)^2 < δ^2) :
    ∀ ε > 0, ∃ u ≥ R, ∃ z : Fin d → ℤ, ∑ l, (x u l - (z l : ℝ))^2 < ε^2 := by
  intro ε hε
  let δ : ℝ := ε / (4 * (Real.sqrt (d : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨R', hR', herr'⟩ := herr δ hδ
  have hmc : projTorus (-c) ∈ closure (((⊥ : AddSubgroup (Torus d)) : Set (Torus d)) +
      Set.range fun s : Fin k → ℝ => projTorus (∑ i, s i • v i)) := by
    have : projTorus (-c) ∈ closure (Set.range fun s : Fin k → ℝ => projTorus (∑ i, s i • v i)) := by
      refine mem_closure_span_of_perp_int v (-c) fun l hl => ?_
      obtain ⟨z, hz⟩ := hint l hl
      exact ⟨-z, by simp [mul_neg, Finset.sum_neg_distrib, hz]⟩
    simpa [Set.mem_add] using this
  obtain ⟨u, hu, y, hy, hdist⟩ := escalating_dense ⊥ isClosed_singleton v R t hcont htend hmono hinc
    (projTorus (-c)) hmc δ hδ R' hR'
  have hy0 : y = 0 := hy
  rw [hy0, add_zero, dist_eq_norm, map_neg, sub_neg_eq_add, ← map_add] at hdist
  obtain ⟨z, hz⟩ := exists_int_dist_lt hdist
  refine ⟨u, hR'.trans hu, z, ?_⟩
  have herr_u : ∑ l, (x u l - c l - ∑ i, t i u * v i l)^2 < δ^2 := herr' u hu
  have hcoord_err (l : Fin d) : |x u l - c l - ∑ i, t i u * v i l| < δ := by
    have hsq : (x u l - c l - ∑ i, t i u * v i l)^2 < δ^2 :=
      (Finset.single_le_sum (f := fun j : Fin d => (x u j - c j - ∑ i, t i u * v i j)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ l)).trans_lt herr_u
    exact (sq_lt_sq₀ (abs_nonneg _) hδ.le).mp (by rwa [sq_abs])
  have hcoord_tot (l : Fin d) : |x u l - (z l : ℝ)| < 2 * δ := by
    have h1 := hz l
    have h2 := hcoord_err l
    have htri : |x u l - (z l : ℝ)| ≤
        |x u l - c l - ∑ i, t i u * v i l| + |((∑ i, t i u • v i) + c) l - (z l : ℝ)| := by
      have heq : x u l - (z l : ℝ) =
          (x u l - c l - ∑ i, t i u * v i l) + (((∑ i, t i u • v i) + c) l - (z l : ℝ)) := by
        simp [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]; ring
      rw [heq]; exact abs_add_le _ _
    linarith
  calc ∑ l : Fin d, (x u l - (z l : ℝ))^2
      ≤ ∑ _l : Fin d, (2 * δ)^2 := by
        refine Finset.sum_le_sum fun l _ => ?_
        have := (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mpr (hcoord_tot l)
        rw [sq_abs] at this; exact this.le
    _ = (d : ℝ) * (4 * δ^2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ < ε^2 := by
        have hd_le : (d : ℝ) < (Real.sqrt (d : ℝ) + 1)^2 := by
          have hs := Real.sq_sqrt (Nat.cast_nonneg d)
          nlinarith [Real.sqrt_nonneg (d : ℝ)]
        have hcalc : (Real.sqrt (d : ℝ) + 1)^2 * (4 * δ^2) = ε^2 / 4 := by
          simp only [δ]
          have hpos : (Real.sqrt (d : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hpos]
        have : (d : ℝ) * (4 * δ^2) < (Real.sqrt (d : ℝ) + 1)^2 * (4 * δ^2) :=
          mul_lt_mul_of_pos_right hd_le (by positivity)
        have hε2 : 0 < ε^2 := sq_pos_of_pos hε
        linarith

end OMA.MO53609.TorusTheory



open Filter Polynomial
open scoped BigOperators Topology

namespace OMA.MO53609.CAD

/-! ### Section 1: Algebraic function germs on `(R, ∞)` and eventual strict monotonicity -/

/-- A function `f : ℝ → ℝ` is algebraic over `ℝ(X)` on `(R, ∞)`. -/
def IsAlgFn (R : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ Q : Polynomial (Polynomial ℝ), Q ≠ 0 ∧
    ∀ u, R < u → (Q.map (Polynomial.evalRingHom u)).eval (f u) = 0

lemma IsAlgFn.mono {R R' : ℝ} {f : ℝ → ℝ} (h : IsAlgFn R f) (hRR' : R ≤ R') :
    IsAlgFn R' f := by
  obtain ⟨Q, hQ, hzero⟩ := h
  exact ⟨Q, hQ, fun u hu => hzero u (hRR'.trans_lt hu)⟩

/-- Convert a nonzero polynomial over `RatFunc ℝ` to a nonzero polynomial over `ℝ[X]`
by clearing denominators. -/
lemma exists_clear_denom (P : Polynomial (RatFunc ℝ)) (hP : P ≠ 0) :
    ∃ (d : Polynomial ℝ) (Q : Polynomial (Polynomial ℝ)),
      d ≠ 0 ∧ Q ≠ 0 ∧
      Q.map (algebraMap (Polynomial ℝ) (RatFunc ℝ)) =
        Polynomial.C (algebraMap _ (RatFunc ℝ) d) * P := by
  classical
  have hden : ∀ i : ℕ, ∃ (a b : Polynomial ℝ), b ≠ 0 ∧
      P.coeff i = algebraMap (Polynomial ℝ) (RatFunc ℝ) a /
        algebraMap (Polynomial ℝ) (RatFunc ℝ) b := by
    intro i
    obtain ⟨a, b, hb, heq⟩ := IsFractionRing.div_surjective (A := Polynomial ℝ) (P.coeff i)
    exact ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, heq.symm⟩
  choose num den hden_ne hcoeff using hden
  let d : Polynomial ℝ := ∏ i ∈ P.support, den i
  have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hden_ne i
  let qcoeff (i : ℕ) : Polynomial ℝ :=
    if i ∈ P.support then num i * ∏ j ∈ P.support.erase i, den j else 0
  let Q : Polynomial (Polynomial ℝ) := ∑ i ∈ P.support, Polynomial.monomial i (qcoeff i)
  have hmap : Q.map (algebraMap (Polynomial ℝ) (RatFunc ℝ)) =
      Polynomial.C (algebraMap (Polynomial ℝ) (RatFunc ℝ) d) * P := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
    by_cases hi : i ∈ P.support
    · simp only [if_pos hi, qcoeff, map_mul, map_prod]
      have hd_eq : algebraMap (Polynomial ℝ) (RatFunc ℝ) d =
          algebraMap (Polynomial ℝ) (RatFunc ℝ) (den i) *
            ∏ j ∈ P.support.erase i, algebraMap (Polynomial ℝ) (RatFunc ℝ) (den j) := by
        simp only [d, map_prod]
        exact (Finset.mul_prod_erase P.support _ hi).symm
      rw [hcoeff i, hd_eq]
      have hden_i : algebraMap (Polynomial ℝ) (RatFunc ℝ) (den i) ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective _ _)
          (mem_nonZeroDivisors_iff_ne_zero.mpr (hden_ne i))
      field_simp [hden_i]
    · simp only [if_neg hi, map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hmap
    have hdK : algebraMap (Polynomial ℝ) (RatFunc ℝ) d ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective _ _)
        (mem_nonZeroDivisors_iff_ne_zero.mpr hd_ne)
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hdK) hP) hmap.symm
  exact ⟨d, Q, hd_ne, hQ_ne, hmap⟩

/-- Any nonzero real polynomial is nonzero on `(M, ∞)` for some `M : ℝ`. -/
lemma exists_gt_poly_ne_zero {p : Polynomial ℝ} (hp : p ≠ 0) (R : ℝ) :
    ∃ M ≥ R, ∀ u > M, p.eval u ≠ 0 := by
  classical
  by_cases he : p.roots.toFinset.Nonempty
  · refine ⟨max R (p.roots.toFinset.max' he), le_max_left _ _, fun u hu hz => ?_⟩
    have hmem : u ∈ p.roots.toFinset := by simpa [Polynomial.mem_roots hp] using hz
    exact (le_trans (Finset.le_max' _ _ hmem) (le_max_right _ _)).not_gt hu
  · refine ⟨R, le_rfl, fun u _ hz => he ⟨u, by simpa [Polynomial.mem_roots hp] using hz⟩⟩

/-- Formal `u`-derivative of a polynomial in `ℝ[u][y]`. -/
noncomputable def derivU (F : Polynomial (Polynomial ℝ)) : Polynomial (Polynomial ℝ) :=
  ∑ i ∈ F.support, Polynomial.monomial i (F.coeff i).derivative

@[simp] lemma coeff_derivU (F : Polynomial (Polynomial ℝ)) (i : ℕ) :
    (derivU F).coeff i = (F.coeff i).derivative := by
  simp only [derivU, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  by_cases hi : i ∈ F.support
  · simp [hi]
  · simp [hi, Polynomial.notMem_support_iff.mp hi]

lemma natDegree_derivU_le (F : Polynomial (Polynomial ℝ)) :
    (derivU F).natDegree ≤ F.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [coeff_derivU, Polynomial.coeff_eq_zero_of_natDegree_lt hi, Polynomial.derivative_zero]

/-- Two univariate polynomials agreeing on a ray `(M, ∞)` are equal. -/
lemma poly_eq_of_eq_on_Ioi {p q : Polynomial ℝ} {M : ℝ}
    (h : ∀ u > M, p.eval u = q.eval u) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨M', hM', hne'⟩ := exists_gt_poly_ne_zero hsub M
  exact hne' (M' + 1) (by linarith) (by simp [h (M' + 1) (by linarith [hM'])])

lemma isCoprime_unit_mul_left {K : Type*} [Field K] {u a b : Polynomial K}
    (hu : IsUnit u) (h : IsCoprime a b) : IsCoprime (u * a) b := by
  obtain ⟨s, t, hst⟩ := h
  obtain ⟨v, hv⟩ := hu
  refine ⟨s * ↑v⁻¹, t, ?_⟩
  rw [← hv]
  calc s * ↑v⁻¹ * (↑v * a) + t * b = s * a * (↑v⁻¹ * ↑v) + t * b := by ring
    _ = s * a + t * b := by simp
    _ = 1 := hst

/-- A `C¹` / differentiable algebraic function tending to `+∞` is eventually strictly increasing. -/
theorem IsAlgFn.strictMonoOn_eventually {R : ℝ} {h : ℝ → ℝ}
    (halg : IsAlgFn R h)
    (hdiff : DifferentiableOn ℝ h (Set.Ioi R))
    (htend : Tendsto h atTop atTop) :
    ∃ R' ≥ R, StrictMonoOn h (Set.Ici R') := by
  classical
  let PropQ (n : ℕ) : Prop :=
    ∃ (R₁ : ℝ) (Q : Polynomial (Polynomial ℝ)),
      R ≤ R₁ ∧ Q ≠ 0 ∧ Q.natDegree = n ∧
      ∀ u, R₁ < u → (Q.map (Polynomial.evalRingHom u)).eval (h u) = 0
  have hex : ∃ n, PropQ n := by
    obtain ⟨Q, hQ, hz⟩ := halg
    exact ⟨Q.natDegree, R, Q, le_rfl, hQ, rfl, hz⟩
  let n₀ := Nat.find hex
  obtain ⟨R₁, Q, hR₁, hQ_ne, hQ_deg, hQ_zero⟩ := Nat.find_spec hex
  have hQ_deg' : Q.natDegree = n₀ := hQ_deg
  have hmin : ∀ (R₂ : ℝ) (Q' : Polynomial (Polynomial ℝ)),
      R₁ ≤ R₂ → Q' ≠ 0 →
      (∀ u, R₂ < u → (Q'.map (Polynomial.evalRingHom u)).eval (h u) = 0) →
      n₀ ≤ Q'.natDegree := by
    intro R₂ Q' hR₂ hQ' hz'
    exact Nat.find_min' hex ⟨R₂, Q', hR₁.trans hR₂, hQ', rfl, hz'⟩
  -- n₀ ≥ 1 since a nonzero polynomial in ℝ[u] cannot vanish on a ray.
  have hn₀_pos : 1 ≤ n₀ := by
    by_contra h0
    have hdeg0 : Q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hQ_ne hQ_zero
    have hc_ne : Q.coeff 0 ≠ 0 := by simpa using hQ_ne
    obtain ⟨M, hM, hne⟩ := exists_gt_poly_ne_zero hc_ne R₁
    exact hne (M + 1) (by linarith) (by simpa using hQ_zero (M + 1) (by linarith [hM]))
  -- Move to RatFunc ℝ and make P monic of degree n₀.
  let φ : Polynomial ℝ →+* RatFunc ℝ := algebraMap (Polynomial ℝ) (RatFunc ℝ)
  let QK : Polynomial (RatFunc ℝ) := Q.map φ
  have hφ_inj : Function.Injective φ := IsFractionRing.injective _ _
  have hQK_ne : QK ≠ 0 := by
    intro h0; exact hQ_ne (Polynomial.map_injective φ hφ_inj (by simpa [QK] using h0))
  have hQK_deg : QK.natDegree = n₀ := by
    rw [← hQ_deg']
    exact Polynomial.natDegree_map_eq_of_injective hφ_inj Q
  let P : Polynomial (RatFunc ℝ) := Polynomial.C (QK.leadingCoeff)⁻¹ * QK
  have hP_monic : P.Monic := by
    have hlc : QK.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQK_ne
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  have hP_deg : P.natDegree = n₀ := by
    have hlc : QK.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQK_ne
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc), hQK_deg]
  -- P is irreducible over RatFunc ℝ (by minimality of n₀ + connectedness of (R₂, ∞)).
  have hP_irred : Irreducible P := by
    rw [irreducible_iff]
    refine ⟨fun hu => ?_, ?_⟩
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    · intro A B hAB
      by_contra hneither
      push Not at hneither
      have hA_ne : A ≠ 0 := fun hz => hP_monic.ne_zero (by rw [hAB, hz, zero_mul])
      have hB_ne : B ≠ 0 := fun hz => hP_monic.ne_zero (by rw [hAB, hz, mul_zero])
      have hA_pos : 0 < A.natDegree := by
        by_contra h0
        exact hneither.1 ((Polynomial.isUnit_iff_degree_eq_zero).mpr
          (by rw [Polynomial.degree_eq_natDegree hA_ne, Nat.eq_zero_of_not_pos h0]; rfl))
      have hB_pos : 0 < B.natDegree := by
        by_contra h0
        exact hneither.2 ((Polynomial.isUnit_iff_degree_eq_zero).mpr
          (by rw [Polynomial.degree_eq_natDegree hB_ne, Nat.eq_zero_of_not_pos h0]; rfl))
      have hdeg_sum : A.natDegree + B.natDegree = n₀ := by
        rw [← Polynomial.natDegree_mul hA_ne hB_ne, ← hAB, hP_deg]
      have hA_lt : A.natDegree < n₀ := by omega
      have hB_lt : B.natDegree < n₀ := by omega
      -- Ensure A and B are coprime; if not, replace A by gcd A B (or divide out common factor).
      -- Actually, take the squarefree part of P: P cannot have repeated factors by minimality!
      have hsqfree_step : ∀ (U V : Polynomial (RatFunc ℝ)),
          U ≠ 0 → V ≠ 0 → 0 < U.natDegree → U.natDegree < n₀ → V.natDegree < n₀ →
          IsCoprime U V → (∃ c : RatFunc ℝ, c ≠ 0 ∧ QK = Polynomial.C c * (U * V)) → False := by
        intro U V hU_ne hV_ne hU_pos hU_lt hV_lt hcop ⟨c, hc_ne, hfac⟩
        obtain ⟨dU, QU, hdU, hQU_ne, hQU_map⟩ := exists_clear_denom U hU_ne
        obtain ⟨dV, QV, hdV, hQV_ne, hQV_map⟩ := exists_clear_denom V hV_ne
        have hresK : Polynomial.resultant (QU.map φ) (QV.map φ) ≠ 0 := by
          rw [hQU_map, hQV_map]
          have hdUK : φ dU ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _ hφ_inj
            (mem_nonZeroDivisors_iff_ne_zero.mpr hdU)
          have hdVK : φ dV ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _ hφ_inj
            (mem_nonZeroDivisors_iff_ne_zero.mpr hdV)
          have hcop' : IsCoprime (Polynomial.C (φ dU) * U) (Polynomial.C (φ dV) * V) :=
            (isCoprime_unit_mul_left (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hdVK))
              (isCoprime_unit_mul_left (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hdUK)) hcop).symm).symm
          exact Polynomial.resultant_ne_zero _ _ hcop'
        have hres_ne : Polynomial.resultant QU QV ≠ 0 := by
          intro h0
          have hdQU : (QU.map φ).natDegree = QU.natDegree :=
            Polynomial.natDegree_map_eq_of_injective hφ_inj QU
          have hdQV : (QV.map φ).natDegree = QV.natDegree :=
            Polynomial.natDegree_map_eq_of_injective hφ_inj QV
          have hm : Polynomial.resultant (QU.map φ) (QV.map φ) = φ (Polynomial.resultant QU QV) := by
            have h := Polynomial.resultant_map_map QU QV QU.natDegree QV.natDegree φ
            show Polynomial.resultant (QU.map φ) (QV.map φ) (QU.map φ).natDegree (QV.map φ).natDegree = _
            rwa [hdQU, hdQV]
          rw [h0, map_zero] at hm
          exact hresK hm
        obtain ⟨cn, cd, hcd, hceq⟩ := IsFractionRing.div_surjective (A := Polynomial ℝ) c
        have hcd_ne : cd ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hcd
        have hcn_ne : cn ≠ 0 := by
          intro h0; apply hc_ne; rw [← hceq, h0, map_zero, zero_div]
        -- Polynomial equality over ℝ[u]: cd * dU * dV * Q = cn * QU * QV
        have hpoly_eq : Polynomial.C (cd * dU * dV) * Q = Polynomial.C cn * (QU * QV) := by
          apply Polynomial.map_injective φ hφ_inj
          simp only [Polynomial.map_mul, Polynomial.map_C, map_mul]
          rw [hQU_map, hQV_map]
          have hcdK : φ cd ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _ hφ_inj
            (mem_nonZeroDivisors_iff_ne_zero.mpr hcd_ne)
          show Polynomial.C (φ cd) * Polynomial.C (φ dU) * Polynomial.C (φ dV) * QK =
            Polynomial.C (φ cn) * (Polynomial.C (φ dU) * U * (Polynomial.C (φ dV) * V))
          rw [hfac, ← hceq]
          have hcancel : Polynomial.C (φ cd) * Polynomial.C (φ cn / φ cd) = Polynomial.C (φ cn) := by
            rw [← Polynomial.C_mul, mul_div_cancel₀ _ hcdK]
          calc Polynomial.C (φ cd) * Polynomial.C (φ dU) * Polynomial.C (φ dV) *
                (Polynomial.C (φ cn / φ cd) * (U * V))
              = (Polynomial.C (φ cd) * Polynomial.C (φ cn / φ cd)) *
                (Polynomial.C (φ dU) * U * (Polynomial.C (φ dV) * V)) := by ring
            _ = Polynomial.C (φ cn) * (Polynomial.C (φ dU) * U * (Polynomial.C (φ dV) * V)) := by
                rw [hcancel]
        let bad := cd * dU * dV * cn * QU.leadingCoeff * QV.leadingCoeff * Polynomial.resultant QU QV
        have hbad_ne : bad ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (mul_ne_zero (mul_ne_zero hcd_ne hdU) hdV) hcn_ne)
            (Polynomial.leadingCoeff_ne_zero.mpr hQU_ne))
            (Polynomial.leadingCoeff_ne_zero.mpr hQV_ne)) hres_ne
        obtain ⟨R₂, hR₂, hne_bad⟩ := exists_gt_poly_ne_zero hbad_ne R₁
        let sU : Set ℝ := {u ∈ Set.Ioi R₂ | (QU.map (Polynomial.evalRingHom u)).eval (h u) = 0}
        let sV : Set ℝ := {u ∈ Set.Ioi R₂ | (QV.map (Polynomial.evalRingHom u)).eval (h u) = 0}
        have hcont_fn (F : Polynomial (Polynomial ℝ)) :
            ContinuousOn (fun u => (F.map (Polynomial.evalRingHom u)).eval (h u)) (Set.Ioi R₂) := by
          have : (fun u => (F.map (Polynomial.evalRingHom u)).eval (h u)) =
              (fun u => ∑ i ∈ F.support, (F.coeff i).eval u * h u ^ i) := by
            ext u
            rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
            symm
            refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr
              (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))) fun i _ hi => ?_
            simp [Polynomial.notMem_support_iff.mp hi]
          rw [this]
          refine continuousOn_finsetSum F.support fun i _ => ?_
          exact (F.coeff i).continuous.continuousOn.mul
            ((hdiff.continuousOn.mono fun u hu => hR₁.trans_lt (hR₂.trans_lt hu)).pow i)
        have hcov : Set.Ioi R₂ ⊆ sU ∪ sV := by
          intro u hu
          have hmul := congr_arg (fun F => (F.map (Polynomial.evalRingHom u)).eval (h u)) hpoly_eq
          simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
            Polynomial.eval_C, hQ_zero u (hR₂.trans_lt hu), mul_zero] at hmul
          have hcn_u : cn.eval u ≠ 0 := fun hz =>
            hne_bad u hu (by simp [bad, hz])
          have hprod0 := (mul_eq_zero.mp hmul.symm).resolve_left hcn_u
          rcases mul_eq_zero.mp hprod0 with h1 | h2
          · exact Or.inl ⟨hu, h1⟩
          · exact Or.inr ⟨hu, h2⟩
        have hdisj : Disjoint sU sV := by
          rw [Set.disjoint_left]
          intro u ⟨hu, h1⟩ ⟨_, h2⟩
          have hQU_lc : (QU.map (Polynomial.evalRingHom u)).natDegree = QU.natDegree := by
            apply le_antisymm Polynomial.natDegree_map_le
            exact Polynomial.le_natDegree_of_ne_zero (by
              rw [Polynomial.coeff_map]; intro hz
              exact hne_bad u hu (by
                have : QU.leadingCoeff.eval u = 0 := hz
                simp [bad, this]))
          have hQV_lc : (QV.map (Polynomial.evalRingHom u)).natDegree = QV.natDegree := by
            apply le_antisymm Polynomial.natDegree_map_le
            exact Polynomial.le_natDegree_of_ne_zero (by
              rw [Polynomial.coeff_map]; intro hz
              exact hne_bad u hu (by
                have : QV.leadingCoeff.eval u = 0 := hz
                simp [bad, this]))
          have hres_u0 : Polynomial.resultant (QU.map (Polynomial.evalRingHom u))
              (QV.map (Polynomial.evalRingHom u)) = 0 := by
            rw [Polynomial.resultant_eq_zero_iff]
            have hdQU_pos : 0 < QU.natDegree := by
              rw [← Polynomial.natDegree_map_eq_of_injective hφ_inj QU, hQU_map]
              have hdUK : φ dU ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _ hφ_inj
                (mem_nonZeroDivisors_iff_ne_zero.mpr hdU)
              rw [Polynomial.natDegree_C_mul hdUK]
              exact hU_pos
            refine ⟨Or.inl (fun hz => by rw [hz, Polynomial.natDegree_zero] at hQU_lc; omega), ?_⟩
            intro hcop_u
            have hdvd_x : (Polynomial.X - Polynomial.C (h u)) ∣
                EuclideanDomain.gcd (QU.map (Polynomial.evalRingHom u))
                  (QV.map (Polynomial.evalRingHom u)) :=
              EuclideanDomain.dvd_gcd (Polynomial.dvd_iff_isRoot.mpr h1)
                (Polynomial.dvd_iff_isRoot.mpr h2)
            have hunit_x := hcop_u.isUnit_of_dvd'
              (hdvd_x.trans (EuclideanDomain.gcd_dvd_left _ _))
              (hdvd_x.trans (EuclideanDomain.gcd_dvd_right _ _))
            have := Polynomial.natDegree_eq_zero_of_isUnit hunit_x
            simp at this
          have hrm : Polynomial.resultant (QU.map (Polynomial.evalRingHom u))
              (QV.map (Polynomial.evalRingHom u)) =
              (Polynomial.resultant QU QV).eval u := by
            have h := Polynomial.resultant_map_map QU QV QU.natDegree QV.natDegree (Polynomial.evalRingHom u)
            show Polynomial.resultant (QU.map (Polynomial.evalRingHom u))
              (QV.map (Polynomial.evalRingHom u))
              (QU.map (Polynomial.evalRingHom u)).natDegree
              (QV.map (Polynomial.evalRingHom u)).natDegree = _
            rwa [hQU_lc, hQV_lc]
          rw [hres_u0] at hrm
          exact hne_bad u hu (by simp [bad, ← hrm])
        -- Connectedness of Ioi R₂: since sU and sV are relatively closed and disjoint, one equals Ioi R₂!
        have hopenU : IsOpen (Set.Ioi R₂ \ sV) := by
          have : Set.Ioi R₂ \ sV =
              Set.Ioi R₂ ∩ (fun u => (QV.map (Polynomial.evalRingHom u)).eval (h u)) ⁻¹' {0}ᶜ := by
            ext u
            exact ⟨fun ⟨hu, hnv⟩ => ⟨hu, fun hz => hnv ⟨hu, hz⟩⟩,
                   fun ⟨hu, hnz⟩ => ⟨hu, fun ⟨_, hz⟩ => hnz hz⟩⟩
          rw [this]
          exact (hcont_fn QV).isOpen_inter_preimage isOpen_Ioi isOpen_compl_singleton
        have hopenV : IsOpen (Set.Ioi R₂ \ sU) := by
          have : Set.Ioi R₂ \ sU =
              Set.Ioi R₂ ∩ (fun u => (QU.map (Polynomial.evalRingHom u)).eval (h u)) ⁻¹' {0}ᶜ := by
            ext u
            exact ⟨fun ⟨hu, hnu⟩ => ⟨hu, fun hz => hnu ⟨hu, hz⟩⟩,
                   fun ⟨hu, hnz⟩ => ⟨hu, fun ⟨_, hz⟩ => hnz hz⟩⟩
          rw [this]
          exact (hcont_fn QU).isOpen_inter_preimage isOpen_Ioi isOpen_compl_singleton
        have hsU_eq : sU = Set.Ioi R₂ \ sV := by
          ext u; constructor
          · intro hu; exact ⟨hu.1, Set.disjoint_left.mp hdisj hu⟩
          · intro ⟨hu, hnv⟩; exact (hcov hu).resolve_right hnv
        have hsV_eq : sV = Set.Ioi R₂ \ sU := by
          ext u; constructor
          · intro hu; exact ⟨hu.1, Set.disjoint_right.mp hdisj hu⟩
          · intro ⟨hu, hnu⟩; exact (hcov hu).resolve_left hnu
        rw [← hsU_eq] at hopenU
        rw [← hsV_eq] at hopenV
        have hsub_or : Set.Ioi R₂ ⊆ sU ∨ Set.Ioi R₂ ⊆ sV := by
          have hne := isPreconnected_Ioi (a := R₂)
          by_cases hU : (Set.Ioi R₂ ∩ sU).Nonempty
          · by_cases hV : (Set.Ioi R₂ ∩ sV).Nonempty
            · exfalso
              obtain ⟨x, hxR, hxU, hxV⟩ := hne sU sV hopenU hopenV hcov hU hV
              exact Set.disjoint_left.mp hdisj hxU hxV
            · left
              intro u hu
              rcases hcov hu with huU | huV
              · exact huU
              · exact False.elim (hV ⟨u, hu, huV⟩)
          · right
            intro u hu
            rcases hcov hu with huU | huV
            · exact False.elim (hU ⟨u, hu, huU⟩)
            · exact huV
        rcases hsub_or with hsubU | hsubV
        · have hdQU : QU.natDegree = U.natDegree := by
            rw [← Polynomial.natDegree_map_eq_of_injective hφ_inj QU, hQU_map]
            have hdUK : φ dU ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _ hφ_inj
              (mem_nonZeroDivisors_iff_ne_zero.mpr hdU)
            exact Polynomial.natDegree_C_mul hdUK
          have := hmin R₂ QU hR₂ hQU_ne (fun u hu => (hsubU hu).2)
          omega
        · have hdQV : QV.natDegree = V.natDegree := by
            rw [← Polynomial.natDegree_map_eq_of_injective hφ_inj QV, hQV_map]
            have hdVK : φ dV ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _ hφ_inj
              (mem_nonZeroDivisors_iff_ne_zero.mpr hdV)
            exact Polynomial.natDegree_C_mul hdVK
          have := hmin R₂ QV hR₂ hQV_ne (fun u hu => (hsubV hu).2)
          omega
      -- Split P into either a pure power F^k (k ≥ 2) or a proper coprime factorization U * V.
      obtain ⟨F, hF_irred, hF_dvd⟩ :=
        Polynomial.exists_irreducible_of_natDegree_pos (by omega : 0 < P.natDegree)
      let k : ℕ := multiplicity F P
      have hF_not_unit : ¬IsUnit F := hF_irred.not_isUnit
      have hk_fin : FiniteMultiplicity F P := by
        refine ⟨P.natDegree, fun hdvd => ?_⟩
        have hle := Polynomial.natDegree_le_of_dvd hdvd hP_monic.ne_zero
        rw [Polynomial.natDegree_pow] at hle
        have hF_pos : 0 < F.natDegree := by
          by_contra h0
          exact hF_not_unit ((Polynomial.isUnit_iff_degree_eq_zero).mpr
            (by rw [Polynomial.degree_eq_natDegree hF_irred.ne_zero, Nat.eq_zero_of_not_pos h0]; rfl))
        nlinarith
      have hk_eq : F ^ k ∣ P := pow_multiplicity_dvd F P
      have hk_pos : 1 ≤ k := hk_fin.le_multiplicity_of_pow_dvd (by simpa using hF_dvd)
      obtain ⟨V, hV_eq⟩ := hk_eq
      have hV_ne : V ≠ 0 := fun hz => hP_monic.ne_zero (by rw [hV_eq, hz, mul_zero])
      have hF_not_dvd_V : ¬F ∣ V := by
        intro ⟨W, hW⟩
        have : F ^ (k + 1) ∣ P := ⟨W, by rw [hV_eq, hW, pow_succ]; ring⟩
        have := hk_fin.le_multiplicity_of_pow_dvd this
        omega
      have hF_pos : 0 < F.natDegree := by
        by_contra h0
        exact hF_not_unit ((Polynomial.isUnit_iff_degree_eq_zero).mpr
          (by rw [Polynomial.degree_eq_natDegree hF_irred.ne_zero, Nat.eq_zero_of_not_pos h0]; rfl))
      by_cases hV_deg0 : V.natDegree = 0
      · -- P = F^k * V with V constant nonzero, and k ≥ 2 since P is reducible!
        have hV_unit : IsUnit V := (Polynomial.isUnit_iff_degree_eq_zero).mpr
          (by rw [Polynomial.degree_eq_natDegree hV_ne, hV_deg0]; rfl)
        have hF_lt : F.natDegree < n₀ := by
          have hk2 : 2 ≤ k := by
            by_contra hlt2
            have hk1 : k = 1 := by omega
            rw [hk1, pow_one] at hV_eq
            have hPirr : Irreducible P := hV_eq ▸ (associated_mul_unit_right F V hV_unit).irreducible hF_irred
            rcases hPirr.isUnit_or_isUnit hAB with ha | hb
            · exact hneither.1 ha
            · exact hneither.2 hb
          have hdeg_eq : k * F.natDegree = n₀ := by
            have := congr_arg Polynomial.natDegree hV_eq
            rw [hP_deg, Polynomial.natDegree_mul (pow_ne_zero _ hF_irred.ne_zero) hV_ne,
              hV_deg0, add_zero, Polynomial.natDegree_pow] at this
            exact this.symm
          nlinarith
        obtain ⟨dF, QF, hdF, hQF_ne, hQF_map⟩ := exists_clear_denom F hF_irred.ne_zero
        obtain ⟨cn, cd, hcd, hceq⟩ := IsFractionRing.div_surjective (A := Polynomial ℝ)
          (QK.leadingCoeff * V.coeff 0)
        have hcd_ne : cd ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hcd
        have hV_eq_C : V = Polynomial.C (V.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero hV_deg0
        have hpoly_eq : Polynomial.C (cd * dF ^ k) * Q = Polynomial.C cn * QF ^ k := by
          apply Polynomial.map_injective φ hφ_inj
          simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_mul, map_pow]
          rw [hQF_map]
          change Polynomial.C (φ cd) * Polynomial.C (φ dF) ^ k * QK =
            Polynomial.C (φ cn) * (Polynomial.C (φ dF) * F) ^ k
          have hlc : QK.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQK_ne
          have hQ_eq : QK = Polynomial.C QK.leadingCoeff * P := by
            simp [P, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc]
          have hcdK : φ cd ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _ hφ_inj
            (mem_nonZeroDivisors_iff_ne_zero.mpr hcd_ne)
          have hceq' : φ cn = φ cd * (QK.leadingCoeff * V.coeff 0) :=
            ((div_eq_iff hcdK).mp hceq).trans (mul_comm _ _)
          rw [hQ_eq, hV_eq, hV_eq_C, mul_pow]
          have hmulC : Polynomial.C (φ cd) * Polynomial.C QK.leadingCoeff * Polynomial.C (V.coeff 0) =
              Polynomial.C (φ cn) := by
            rw [← map_mul, ← map_mul, mul_assoc, ← hceq']
          calc Polynomial.C (φ cd) * Polynomial.C (φ dF) ^ k *
                (Polynomial.C QK.leadingCoeff * (F ^ k * Polynomial.C (V.coeff 0)))
              = (Polynomial.C (φ cd) * Polynomial.C QK.leadingCoeff * Polynomial.C (V.coeff 0)) *
                  (Polynomial.C (φ dF) ^ k * F ^ k) := by ring
            _ = Polynomial.C (φ cn) * (Polynomial.C (φ dF) ^ k * F ^ k) := by rw [hmulC]
        have hcn_ne : cn ≠ 0 := by
          intro hz
          have hVc : V.coeff 0 ≠ 0 := fun h0 => hV_ne (by rw [hV_eq_C, h0, map_zero])
          have hprod := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQK_ne) hVc
          apply hprod; rw [← hceq, hz, map_zero, zero_div]
        obtain ⟨R₂, hR₂, hne_cn⟩ := exists_gt_poly_ne_zero hcn_ne R₁
        have hQF_zero : ∀ u, R₂ < u → (QF.map (Polynomial.evalRingHom u)).eval (h u) = 0 := by
          intro u hu
          have hmul := congr_arg (fun G => (G.map (Polynomial.evalRingHom u)).eval (h u)) hpoly_eq
          simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
            Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
            hQ_zero u (hR₂.trans_lt hu), mul_zero] at hmul
          exact pow_eq_zero_iff (n := k) (by omega : k ≠ 0) |>.mp
            ((mul_eq_zero.mp hmul.symm).resolve_left (hne_cn u hu))
        have := hmin R₂ QF hR₂ hQF_ne hQF_zero
        have hdQF : QF.natDegree = F.natDegree := by
          rw [← Polynomial.natDegree_map_eq_of_injective hφ_inj QF, hQF_map]
          have hdFK : φ dF ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _ hφ_inj
            (mem_nonZeroDivisors_iff_ne_zero.mpr hdF)
          exact Polynomial.natDegree_C_mul hdFK
        omega
      · -- Proper coprime factorization P = F^k * V!
        have hcop_FV : IsCoprime (F ^ k) V := (hF_irred.coprime_iff_not_dvd.mpr hF_not_dvd_V).pow_left
        have hdeg_sum' : (F ^ k).natDegree + V.natDegree = n₀ := by
          rw [← Polynomial.natDegree_mul (pow_ne_zero _ hF_irred.ne_zero) hV_ne, ← hV_eq, hP_deg]
        have hV_pos : 0 < V.natDegree := Nat.pos_of_ne_zero hV_deg0
        have hFk_pos : 0 < (F ^ k).natDegree := by
          rw [Polynomial.natDegree_pow]; exact Nat.mul_pos (by omega) hF_pos
        have hlc : QK.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQK_ne
        exact hsqfree_step (F ^ k) V (pow_ne_zero _ hF_irred.ne_zero) hV_ne
          hFk_pos (by omega) (by omega) hcop_FV
          ⟨QK.leadingCoeff, hlc, by
            rw [← hV_eq]
            simp [P, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc]⟩
  -- Define Rpoly = lc(Q) * derivU Q - lc(Q)' * Q.
  let dUQ := derivU Q
  let Rpoly : Polynomial (Polynomial ℝ) :=
    Polynomial.C Q.leadingCoeff * dUQ - Polynomial.C Q.leadingCoeff.derivative * Q
  have hR_deg : Rpoly.natDegree < n₀ := by
    have hcoeff_n₀ : Rpoly.coeff n₀ = 0 := by
      simp only [Rpoly, dUQ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_derivU]
      rw [← hQ_deg', Polynomial.coeff_natDegree]
      ring
    have hle : Rpoly.natDegree ≤ n₀ := by
      calc Rpoly.natDegree
          ≤ max (Polynomial.C Q.leadingCoeff * dUQ).natDegree
                (Polynomial.C Q.leadingCoeff.derivative * Q).natDegree := Polynomial.natDegree_sub_le _ _
        _ ≤ n₀ := max_le
            ((Polynomial.natDegree_C_mul_le _ _).trans ((natDegree_derivU_le Q).trans hQ_deg'.le))
            ((Polynomial.natDegree_C_mul_le _ _).trans hQ_deg'.le)
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      by_cases hR0 : Rpoly = 0
      · rw [hR0, Polynomial.natDegree_zero] at heq; omega
      · exact (Polynomial.leadingCoeff_ne_zero.mpr hR0)
          (by rw [Polynomial.leadingCoeff, heq]; exact hcoeff_n₀)
    · exact hlt
  have hR_ne : Rpoly ≠ 0 := by
    intro h0
    have hlc_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    obtain ⟨M, hM, hne_lc⟩ := exists_gt_poly_ne_zero hlc_ne R₁
    have hconst (i : ℕ) : ∃ c : ℝ, Q.coeff i = Polynomial.C c * Q.leadingCoeff := by
      have hi : Q.leadingCoeff * (Q.coeff i).derivative -
          Q.leadingCoeff.derivative * Q.coeff i = 0 := by
        have := congr_arg (fun F => F.coeff i) h0
        simpa [Rpoly, dUQ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_derivU] using this
      have hd_zero (u : ℝ) (hu : M < u) :
          HasDerivAt (fun t : ℝ => (Q.coeff i).eval t / Q.leadingCoeff.eval t) 0 u := by
        have hd := ((Q.coeff i).hasDerivAt u).div (Q.leadingCoeff.hasDerivAt u) (hne_lc u hu)
        have hnum : (Q.coeff i).derivative.eval u * Q.leadingCoeff.eval u -
            (Q.coeff i).eval u * Q.leadingCoeff.derivative.eval u = 0 := by
          have := congr_arg (Polynomial.eval u) hi
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero] at this
          linarith
        have hdiv0 : ((Q.coeff i).derivative.eval u * Q.leadingCoeff.eval u -
            (Q.coeff i).eval u * Q.leadingCoeff.derivative.eval u) /
            Q.leadingCoeff.eval u ^ 2 = 0 := by rw [hnum, zero_div]
        exact (hd.congr_deriv hdiv0)
      let c : ℝ := (Q.coeff i).eval (M + 1) / Q.leadingCoeff.eval (M + 1)
      have hdiff_ray : DifferentiableOn ℝ (fun t : ℝ => (Q.coeff i).eval t / Q.leadingCoeff.eval t) (Set.Ioi M) :=
        fun t ht => (hd_zero t ht).differentiableAt.differentiableWithinAt
      have hf0 : ∀ t ∈ Set.Ioi M, deriv (fun s : ℝ => (Q.coeff i).eval s / Q.leadingCoeff.eval s) t = 0 :=
        fun t ht => (hd_zero t ht).deriv
      refine ⟨c, poly_eq_of_eq_on_Ioi (M := M) fun u hu => ?_⟩
      have hcv := (convex_Ioi M).is_const_of_fderivWithin_eq_zero hdiff_ray
        (fun t ht => by
          rw [fderivWithin_of_isOpen isOpen_Ioi ht]
          exact (hd_zero t ht).hasFDerivAt.fderiv.trans (by ext; simp))
        hu (show M < M + 1 by linarith)
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      exact (div_eq_iff (hne_lc u hu)).mp hcv
    choose c hc using hconst
    let Q0 : Polynomial ℝ := ∑ i ∈ Q.support, Polynomial.monomial i (c i)
    have hQ_fac : Q = Polynomial.C Q.leadingCoeff * Q0.map Polynomial.C := by
      ext i
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
      simp only [Q0, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
      by_cases hi : i ∈ Q.support
      · simp [hi, hc i, mul_comm]
      · simp [hi, Polynomial.notMem_support_iff.mp hi]
    have hQ0_ne : Q0 ≠ 0 := by
      intro hz
      apply hQ_ne
      rw [hQ_fac, hz, Polynomial.map_zero, mul_zero]
    obtain ⟨B, _, hB⟩ := exists_gt_poly_ne_zero hQ0_ne 0
    obtain ⟨u, hhu, huM⟩ := ((htend.eventually (eventually_gt_atTop B)).and
      (eventually_gt_atTop M)).exists
    have hz_u : Q0.eval (h u) = 0 := by
      have := hQ_zero u (hM.trans_lt huM)
      rw [hQ_fac, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
        Polynomial.eval_C] at this
      have hmap0 : (Q0.map (Polynomial.C : ℝ →+* Polynomial ℝ)).map (Polynomial.evalRingHom u) = Q0 := by
        ext i; simp
      rw [hmap0] at this
      exact (mul_eq_zero.mp this).resolve_left (hne_lc u huM)
    exact hB (h u) hhu hz_u
  -- Since P is irreducible over RatFunc ℝ and deg Rpoly < deg P, resultant Q Rpoly ≠ 0 in ℝ[u].
  have hRK_ne : Rpoly.map φ ≠ 0 :=
    fun h0 => hR_ne (Polynomial.map_injective φ hφ_inj (by simpa using h0))
  have hres_ne : Polynomial.resultant Q Rpoly ≠ 0 := by
    have hcop : IsCoprime P (Rpoly.map φ) := by
      refine hP_irred.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have hle := Polynomial.natDegree_le_of_dvd hdvd hRK_ne
      have := Polynomial.natDegree_map_eq_of_injective hφ_inj Rpoly
      omega
    have hcopQ : IsCoprime QK (Rpoly.map φ) := by
      have hlc : QK.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQK_ne
      have hQ_eq : QK = Polynomial.C QK.leadingCoeff * P := by
        simp [P, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc]
      rw [hQ_eq]
      exact isCoprime_unit_mul_left (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hlc)) hcop
    have hresK_ne : Polynomial.resultant QK (Rpoly.map φ) ≠ 0 :=
      Polynomial.resultant_ne_zero QK (Rpoly.map φ) hcopQ
    have hres_map : Polynomial.resultant QK (Rpoly.map φ) = φ (Polynomial.resultant Q Rpoly) := by
      have hdQ : QK.natDegree = Q.natDegree := Polynomial.natDegree_map_eq_of_injective hφ_inj Q
      have hdR : (Rpoly.map φ).natDegree = Rpoly.natDegree := Polynomial.natDegree_map_eq_of_injective hφ_inj Rpoly
      calc QK.resultant (Rpoly.map φ)
          = (Q.map φ).resultant (Rpoly.map φ) Q.natDegree Rpoly.natDegree := by
            simp [QK, hdQ, hdR]
        _ = φ (Polynomial.resultant Q Rpoly) :=
            Polynomial.resultant_map_map Q Rpoly Q.natDegree Rpoly.natDegree φ
    intro h0
    rw [h0, map_zero] at hres_map
    exact hresK_ne hres_map
  -- Pick R' > R₁ larger than all real roots of resultant Q Rpoly, Q.leadingCoeff, and Rpoly.leadingCoeff.
  have hlc_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
  have hRlc_ne : Rpoly.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR_ne
  obtain ⟨M1, hM1, hres_gt⟩ := exists_gt_poly_ne_zero hres_ne R₁
  obtain ⟨M2, hM2, hlc_gt⟩ := exists_gt_poly_ne_zero hlc_ne M1
  obtain ⟨M3, hM3, hRlc_gt⟩ := exists_gt_poly_ne_zero hRlc_ne M2
  let R' : ℝ := M3 + 1
  have hR'_gt : R₁ < R' := by linarith
  refine ⟨R', hR₁.trans hR'_gt.le, ?_⟩
  have hderiv_ne : ∀ u ≥ R', deriv h u ≠ 0 := by
    intro u hu hd0
    have huM3 : M3 < u := by linarith
    have huM2 : M2 < u := hM3.trans_lt huM3
    have huM1 : M1 < u := hM2.trans_lt huM2
    have huR1 : R₁ < u := hM1.trans_lt huM1
    have hfn_eq : (fun t => (Q.map (Polynomial.evalRingHom t)).eval (h t)) =
        (fun t => ∑ i ∈ Q.support, (Q.coeff i).eval t * h t ^ i) := by
      ext t; rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      symm
      refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))) fun i _ hi => ?_
      simp [Polynomial.notMem_support_iff.mp hi]
    have hhd : HasDerivAt h 0 u := by
      have hd := (hdiff.differentiableAt (isOpen_Ioi.mem_nhds (hR₁.trans_lt huR1))).hasDerivAt
      rwa [hd0] at hd
    have hsum_hd : HasDerivAt (fun t => ∑ i ∈ Q.support, (Q.coeff i).eval t * h t ^ i)
        ((dUQ.map (Polynomial.evalRingHom u)).eval (h u)) u := by
      have hterm (i : ℕ) : HasDerivAt (fun t => (Q.coeff i).eval t * h t ^ i)
          ((Q.coeff i).derivative.eval u * h u ^ i) u := by
        have h1 : HasDerivAt (fun t => (Q.coeff i).eval t) ((Q.coeff i).derivative.eval u) u :=
          (Q.coeff i).hasDerivAt u
        have h2 : HasDerivAt (fun t => h t ^ i) 0 u := by
          have := hhd.pow i
          exact this.congr_deriv (by simp)
        exact (h1.mul h2).congr_deriv (by simp)
      have htot := HasDerivAt.fun_sum fun i (_ : i ∈ Q.support) => hterm i
      refine htot.congr_deriv ?_
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      refine Finset.sum_congr_of_eq_on_inter ?_ ?_ (fun i _ _ => ?_)
      · intro i hi hni
        simp only [Finset.mem_range] at hni
        have hc0 : dUQ.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hcd0 : (Q.coeff i).derivative = 0 := by simpa [dUQ, coeff_derivU] using hc0
        simp [hcd0]
      · intro i hi hni
        have h0 : dUQ.coeff i = 0 := by
          rw [show dUQ.coeff i = (Q.coeff i).derivative from coeff_derivU Q i]
          rw [Polynomial.notMem_support_iff.mp hni, Polynomial.derivative_zero]
        simp [h0]
      · simp [dUQ, coeff_derivU]
    have hconst0 : (fun t => ∑ i ∈ Q.support, (Q.coeff i).eval t * h t ^ i) =ᶠ[𝓝 u] (fun _ => 0) := by
      filter_upwards [isOpen_Ioi.mem_nhds huR1] with t ht
      rw [← congr_fun hfn_eq t]; exact hQ_zero t ht
    have hdUQ_zero : (dUQ.map (Polynomial.evalRingHom u)).eval (h u) = 0 :=
      hsum_hd.unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hconst0)
    have hQ_u_zero : (Q.map (Polynomial.evalRingHom u)).eval (h u) = 0 := hQ_zero u huR1
    have hR_u_zero : (Rpoly.map (Polynomial.evalRingHom u)).eval (h u) = 0 := by
      simp [Rpoly, hQ_u_zero, hdUQ_zero]
    have hres_u0 : Polynomial.resultant (Q.map (Polynomial.evalRingHom u))
        (Rpoly.map (Polynomial.evalRingHom u)) = 0 := by
      have hQu_deg : (Q.map (Polynomial.evalRingHom u)).natDegree = Q.natDegree :=
        le_antisymm Polynomial.natDegree_map_le
          (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hlc_gt u huM2))
      have hRu_deg : (Rpoly.map (Polynomial.evalRingHom u)).natDegree = Rpoly.natDegree :=
        le_antisymm Polynomial.natDegree_map_le
          (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hRlc_gt u huM3))
      have hQu_ne : Q.map (Polynomial.evalRingHom u) ≠ 0 := by
        intro hz; rw [hz, Polynomial.natDegree_zero] at hQu_deg; omega
      rw [Polynomial.resultant_eq_zero_iff]
      refine ⟨Or.inl hQu_ne, fun hcopQ => ?_⟩
      have hdvd : (Polynomial.X - Polynomial.C (h u)) ∣
          EuclideanDomain.gcd (Q.map (Polynomial.evalRingHom u)) (Rpoly.map (Polynomial.evalRingHom u)) :=
        EuclideanDomain.dvd_gcd (Polynomial.dvd_iff_isRoot.mpr hQ_u_zero)
          (Polynomial.dvd_iff_isRoot.mpr hR_u_zero)
      have hu_unit := hcopQ.isUnit_of_dvd'
        (hdvd.trans (EuclideanDomain.gcd_dvd_left _ _))
        (hdvd.trans (EuclideanDomain.gcd_dvd_right _ _))
      have := Polynomial.natDegree_eq_zero_of_isUnit hu_unit
      simp at this
    have hrm : Polynomial.resultant (Q.map (Polynomial.evalRingHom u))
        (Rpoly.map (Polynomial.evalRingHom u)) =
        (Polynomial.resultant Q Rpoly).eval u := by
      have hQu_deg : (Q.map (Polynomial.evalRingHom u)).natDegree = Q.natDegree :=
        le_antisymm Polynomial.natDegree_map_le
          (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hlc_gt u huM2))
      have hRu_deg : (Rpoly.map (Polynomial.evalRingHom u)).natDegree = Rpoly.natDegree :=
        le_antisymm Polynomial.natDegree_map_le
          (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hRlc_gt u huM3))
      have h := Polynomial.resultant_map_map Q Rpoly Q.natDegree Rpoly.natDegree (Polynomial.evalRingHom u)
      show Polynomial.resultant (Q.map (Polynomial.evalRingHom u))
        (Rpoly.map (Polynomial.evalRingHom u))
        (Q.map (Polynomial.evalRingHom u)).natDegree
        (Rpoly.map (Polynomial.evalRingHom u)).natDegree = _
      rwa [hQu_deg, hRu_deg]
    rw [hres_u0] at hrm
    exact hres_gt u huM1 hrm.symm
  -- By Rolle's theorem, h is injective on [R', ∞); being continuous and tending to +∞, it is strictly increasing!
  have hinj : Set.InjOn h (Set.Ici R') := by
    intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcont_ab : ContinuousOn h (Set.Icc a b) :=
        hdiff.continuousOn.mono (fun x hx => hR₁.trans_lt (hR'_gt.trans_le (ha.trans hx.1)))
      obtain ⟨c, hcI, hcd⟩ := exists_deriv_eq_zero hlt hcont_ab hab
      exact hderiv_ne c (ha.trans hcI.1.le) hcd
    · have hcont_ab : ContinuousOn h (Set.Icc b a) :=
        hdiff.continuousOn.mono (fun x hx => hR₁.trans_lt (hR'_gt.trans_le (hb.trans hx.1)))
      obtain ⟨c, hcI, hcd⟩ := exists_deriv_eq_zero hgt hcont_ab hab.symm
      exact hderiv_ne c (hb.trans hcI.1.le) hcd
  have hcont_ray : ContinuousOn h (Set.Ici R') :=
    hdiff.continuousOn.mono (fun x hx => hR₁.trans_lt (hR'_gt.trans_le hx))
  intro a ha b hb hab
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · exact hab.ne (hinj ha hb heq.symm)
  · obtain ⟨c, hc_ge, hc_gt⟩ := ((htend.eventually (eventually_ge_atTop (h a))).and
      (eventually_gt_atTop b)).exists
    have hmem : h a ∈ Set.Icc (h b) (h c) := ⟨hgt.le, hc_ge⟩
    obtain ⟨d, hdI, hdeq⟩ := intermediate_value_Icc hc_gt.le
      (hcont_ray.mono (fun x hx => hb.trans hx.1)) hmem
    have : d = a := hinj (hb.trans hdI.1) ha hdeq
    linarith [hdI.1]

/-! ### Section 2: Complex polynomial root continuity via Maximum Modulus Principle -/

/-- If `p ∈ ℂ[X]` has a root `r` and no roots on the circle `|z - r| = δ`, then any `q ∈ ℂ[X]`
sufficiently close to `p` on the closed disk `closedBall r δ` has a root in `ball r δ`. -/
lemma exists_root_in_ball_of_close {p : Polynomial ℂ} {r : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hr : p.eval r = 0)
    (hsph : ∀ z, dist z r = δ → p.eval z ≠ 0) :
    ∃ η > 0, ∀ q : Polynomial ℂ,
      (∀ z ∈ Metric.closedBall r δ, ‖q.eval z - p.eval z‖ < η) →
      ∃ z ∈ Metric.ball r δ, q.eval z = 0 := by
  have hs_ne : (Metric.sphere r δ).Nonempty := by
    refine ⟨r + δ, ?_⟩
    simp [abs_of_pos hδ]
  have hs_comp : IsCompact (Metric.sphere r δ) := isCompact_sphere r δ
  obtain ⟨z₀, hz₀, hmin⟩ := hs_comp.exists_isMinOn hs_ne p.continuous.continuousOn.norm
  let m : ℝ := ‖p.eval z₀‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hsph z₀ (Metric.mem_sphere.mp hz₀))
  refine ⟨m / 2, half_pos hm_pos, fun q hq => ?_⟩
  by_contra hno
  push Not at hno
  have hq_ne_cl : ∀ z ∈ Metric.closedBall r δ, q.eval z ≠ 0 := by
    intro z hz
    rcases eq_or_lt_of_le (Metric.mem_closedBall.mp hz) with heq | hlt
    · have hpz : m ≤ ‖p.eval z‖ := hmin (Metric.mem_sphere.mpr heq)
      have hdz : ‖q.eval z - p.eval z‖ < m / 2 := hq z hz
      intro hqz
      rw [hqz, zero_sub, norm_neg] at hdz
      linarith
    · exact hno z (Metric.mem_ball.mpr hlt)
  let g : ℂ → ℂ := fun z => (q.eval z)⁻¹
  have hg_diff : DiffContOnCl ℂ g (Metric.ball r δ) := by
    refine ⟨?_, ?_⟩
    · intro z hz
      exact ((q.differentiableAt (x := z)).inv (hq_ne_cl z (Metric.ball_subset_closedBall hz))).differentiableWithinAt
    · intro z hz
      rw [closure_ball r hδ.ne'] at hz
      exact ((q.continuous.continuousAt).inv₀ (hq_ne_cl z hz)).continuousWithinAt
  have hfront : ∀ z ∈ frontier (Metric.ball r δ), ‖g z‖ ≤ (m / 2)⁻¹ := by
    intro z hz
    rw [frontier_ball r hδ.ne'] at hz
    have hcl : z ∈ Metric.closedBall r δ := Metric.sphere_subset_closedBall hz
    have hpz : m ≤ ‖p.eval z‖ := hmin hz
    have hdz : ‖q.eval z - p.eval z‖ < m / 2 := hq z hcl
    have hqz : m / 2 < ‖q.eval z‖ := by
      have := norm_sub_norm_le (p.eval z) (q.eval z)
      rw [norm_sub_rev] at this
      linarith
    simp only [g, norm_inv]
    exact inv_anti₀ (half_pos hm_pos) hqz.le
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball (x := r) (r := δ))
    hg_diff hfront (Metric.mem_ball_self hδ |> subset_closure)
  have hqr : ‖q.eval r‖ < m / 2 := by
    have := hq r (Metric.mem_closedBall_self hδ.le)
    simpa [hr] using this
  have hinv_gt : (m / 2)⁻¹ < ‖g r‖ := by
    simp only [g, norm_inv]
    exact inv_strictAnti₀ (norm_pos_iff.mpr (hq_ne_cl r (Metric.mem_closedBall_self hδ.le))) hqr
  linarith

end OMA.MO53609.CAD



open Filter Polynomial
open scoped BigOperators Topology

namespace OMA.MO53609.AlgSylvester

open OMA.MO53609.CAD

/-- Equivalence of functions on some ray `(R, ∞)`. -/
def GermRel (f g : ℝ → ℝ) : Prop := ∃ R : ℝ, ∀ u, R < u → f u = g u

lemma GermRel.refl (f : ℝ → ℝ) : GermRel f f := ⟨0, fun _ _ => rfl⟩
lemma GermRel.symm {f g : ℝ → ℝ} (h : GermRel f g) : GermRel g f := by
  obtain ⟨R, hR⟩ := h; exact ⟨R, fun u hu => (hR u hu).symm⟩
lemma GermRel.trans {f g h : ℝ → ℝ} (h1 : GermRel f g) (h2 : GermRel g h) : GermRel f h := by
  obtain ⟨R1, hR1⟩ := h1; obtain ⟨R2, hR2⟩ := h2
  exact ⟨max R1 R2, fun u hu => (hR1 u ((le_max_left _ _).trans_lt hu)).trans
    (hR2 u ((le_max_right _ _).trans_lt hu))⟩

def germSetoid : Setoid (ℝ → ℝ) where
  r := GermRel
  iseqv := ⟨GermRel.refl, GermRel.symm, GermRel.trans⟩

def Germ := Quotient germSetoid

namespace Germ

def mk (f : ℝ → ℝ) : Germ := Quotient.mk germSetoid f

instance : Zero Germ := ⟨mk 0⟩
instance : One Germ := ⟨mk 1⟩
instance : Add Germ := ⟨Quotient.map₂ (· + ·) fun _ _ ⟨R1, h1⟩ _ _ ⟨R2, h2⟩ =>
  ⟨max R1 R2, fun u hu => by simp [h1 u ((le_max_left _ _).trans_lt hu), h2 u ((le_max_right _ _).trans_lt hu)]⟩⟩
instance : Neg Germ := ⟨Quotient.map (- ·) fun _ _ ⟨R, h⟩ =>
  ⟨R, fun u hu => by simp [h u hu]⟩⟩
instance : Mul Germ := ⟨Quotient.map₂ (· * ·) fun _ _ ⟨R1, h1⟩ _ _ ⟨R2, h2⟩ =>
  ⟨max R1 R2, fun u hu => by simp [h1 u ((le_max_left _ _).trans_lt hu), h2 u ((le_max_right _ _).trans_lt hu)]⟩⟩

lemma mk_zero : mk 0 = 0 := rfl
lemma mk_one : mk 1 = 1 := rfl
lemma mk_add (f g : ℝ → ℝ) : mk (f + g) = mk f + mk g := rfl
lemma mk_neg (f : ℝ → ℝ) : mk (-f) = -mk f := rfl
lemma mk_mul (f g : ℝ → ℝ) : mk (f * g) = mk f * mk g := rfl

lemma mk_eq_mk_iff {f g : ℝ → ℝ} : mk f = mk g ↔ GermRel f g :=
  Quotient.eq (r := germSetoid)

instance : CommRing Germ where
  add_assoc a b c := by
    induction a using Quotient.inductionOn with | _ f =>
    induction b using Quotient.inductionOn with | _ g =>
    induction c using Quotient.inductionOn with | _ h =>
    exact mk_eq_mk_iff.mpr ⟨0, fun u _ => add_assoc _ _ _⟩
  zero_add a := by
    induction a using Quotient.inductionOn with | _ f =>
    exact mk_eq_mk_iff.mpr ⟨0, fun u _ => zero_add _⟩
  add_zero a := by
    induction a using Quotient.inductionOn with | _ f =>
    exact mk_eq_mk_iff.mpr ⟨0, fun u _ => add_zero _⟩
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    induction a using Quotient.inductionOn with | _ f =>
    exact mk_eq_mk_iff.mpr ⟨0, fun u _ => neg_add_cancel _⟩
  add_comm a b := by
    induction a using Quotient.inductionOn with | _ f =>
    induction b using Quotient.inductionOn with | _ g =>
    exact mk_eq_mk_iff.mpr ⟨0, fun u _ => add_comm _ _⟩
  mul_assoc a b c := by
    induction a using Quotient.inductionOn with | _ f =>
    induction b using Quotient.inductionOn with | _ g =>
    induction c using Quotient.inductionOn with | _ h =>
    exact mk_eq_mk_iff.mpr ⟨0, fun u _ => mul_assoc _ _ _⟩
  one_mul a := by
    induction a using Quotient.inductionOn with | _ f =>
    exact mk_eq_mk_iff.mpr ⟨0, fun u _ => one_mul _⟩
  mul_one a := by
    induction a using Quotient.inductionOn with | _ f =>
    exact mk_eq_mk_iff.mpr ⟨0, fun u _ => mul_one _⟩
  left_distrib a b c := by
    induction a using Quotient.inductionOn with | _ f =>
    induction b using Quotient.inductionOn with | _ g =>
    induction c using Quotient.inductionOn with | _ h =>
    exact mk_eq_mk_iff.mpr ⟨0, fun u _ => left_distrib _ _ _⟩
  right_distrib a b c := by
    induction a using Quotient.inductionOn with | _ f =>
    induction b using Quotient.inductionOn with | _ g =>
    induction c using Quotient.inductionOn with | _ h =>
    exact mk_eq_mk_iff.mpr ⟨0, fun u _ => right_distrib _ _ _⟩
  zero_mul a := by
    induction a using Quotient.inductionOn with | _ f =>
    exact mk_eq_mk_iff.mpr ⟨0, fun u _ => zero_mul _⟩
  mul_zero a := by
    induction a using Quotient.inductionOn with | _ f =>
    exact mk_eq_mk_iff.mpr ⟨0, fun u _ => mul_zero _⟩
  mul_comm a b := by
    induction a using Quotient.inductionOn with | _ f =>
    induction b using Quotient.inductionOn with | _ g =>
    exact mk_eq_mk_iff.mpr ⟨0, fun u _ => mul_comm _ _⟩

lemma mk_sum {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℝ) :
    ∑ i ∈ S, mk (g i) = mk (fun u => ∑ i ∈ S, g i u) := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, ih, ← mk_add]
    exact mk_eq_mk_iff.mpr ⟨0, fun u _ => by simp [Finset.sum_insert ha]⟩

lemma mk_pow (f : ℝ → ℝ) (n : ℕ) : (mk f) ^ n = mk (fun u => f u ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih, ← mk_mul]
    exact mk_eq_mk_iff.mpr ⟨0, fun u _ => by simp [pow_succ]⟩

def ofPoly : Polynomial ℝ →+* Germ where
  toFun p := mk (fun u => p.eval u)
  map_one' := mk_eq_mk_iff.mpr ⟨0, fun _ _ => by simp⟩
  map_mul' p q := mk_eq_mk_iff.mpr ⟨0, fun _ _ => by simp⟩
  map_zero' := mk_eq_mk_iff.mpr ⟨0, fun _ _ => by simp⟩
  map_add' p q := mk_eq_mk_iff.mpr ⟨0, fun _ _ => by simp⟩

@[simp] lemma ofPoly_apply (p : Polynomial ℝ) : ofPoly p = mk (fun u => p.eval u) := rfl

lemma ofPoly_isUnit {p : Polynomial ℝ} (hp : p ∈ nonZeroDivisors (Polynomial ℝ)) :
    IsUnit (ofPoly p) := by
  have hne : p ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hp
  have hnz : ∃ M : ℝ, ∀ u > M, p.eval u ≠ 0 := by
    classical
    by_cases he : p.roots.toFinset.Nonempty
    · refine ⟨p.roots.toFinset.max' he, fun u hu hz => ?_⟩
      exact (Finset.le_max' _ _ (by simpa [Polynomial.mem_roots hne] using hz)).not_gt hu
    · exact ⟨0, fun u _ hz => he ⟨u, by simpa [Polynomial.mem_roots hne] using hz⟩⟩
  obtain ⟨M, hM⟩ := hnz
  refine ⟨⟨ofPoly p, mk (fun u => (p.eval u)⁻¹), ?_, ?_⟩, rfl⟩
  · change mk (fun u => p.eval u) * mk (fun u => (p.eval u)⁻¹) = mk 1
    exact mk_eq_mk_iff.mpr ⟨M, fun u hu => by simp [mul_inv_cancel₀ (hM u hu)]⟩
  · change mk (fun u => (p.eval u)⁻¹) * mk (fun u => p.eval u) = mk 1
    exact mk_eq_mk_iff.mpr ⟨M, fun u hu => by simp [inv_mul_cancel₀ (hM u hu)]⟩

noncomputable def ofRatFunc : RatFunc ℝ →+* Germ :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial ℝ)) (g := ofPoly) (fun y => ofPoly_isUnit y.2)

lemma ofRatFunc_comp_algebraMap :
    ofRatFunc.comp (algebraMap (Polynomial ℝ) (RatFunc ℝ)) = ofPoly :=
  IsLocalization.lift_comp (M := nonZeroDivisors (Polynomial ℝ)) (g := ofPoly)
    (fun y => ofPoly_isUnit y.2)

noncomputable instance : Algebra (RatFunc ℝ) Germ := ofRatFunc.toAlgebra

lemma algebraMap_ratFunc_C (c : ℝ) :
    algebraMap (RatFunc ℝ) Germ (algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.C c)) =
      mk (fun _ => c) := by
  change ofRatFunc (algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.C c)) = _
  rw [show ofRatFunc (algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.C c)) =
    (ofRatFunc.comp (algebraMap (Polynomial ℝ) (RatFunc ℝ))) (Polynomial.C c) from rfl,
    ofRatFunc_comp_algebraMap, ofPoly_apply]
  simp

lemma isIntegral_of_isAlgFn {R : ℝ} {f : ℝ → ℝ} (hf : IsAlgFn R f) :
    IsIntegral (RatFunc ℝ) (mk f) := by
  obtain ⟨Q, hQ_ne, hQ_zero⟩ := hf
  let φ : Polynomial ℝ →+* RatFunc ℝ := algebraMap (Polynomial ℝ) (RatFunc ℝ)
  have hφ_inj : Function.Injective φ := IsFractionRing.injective _ _
  let QK : Polynomial (RatFunc ℝ) := Q.map φ
  have hQK_ne : QK ≠ 0 := fun h0 =>
    hQ_ne (Polynomial.map_injective φ hφ_inj (by simpa [QK] using h0))
  let P : Polynomial (RatFunc ℝ) := Polynomial.C (QK.leadingCoeff)⁻¹ * QK
  have hP_monic : P.Monic := by
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hQK_ne
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  refine ⟨P, hP_monic, ?_⟩
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
  suffices h0 : Polynomial.eval₂ (algebraMap (RatFunc ℝ) Germ) (mk f) QK = 0 by
    simp [h0]
  have hcomp : (algebraMap (RatFunc ℝ) Germ).comp φ = ofPoly := ofRatFunc_comp_algebraMap
  rw [Polynomial.eval₂_map, hcomp, Polynomial.eval₂_eq_sum_range]
  simp_rw [mk_pow, ofPoly_apply, ← mk_mul]
  rw [mk_sum]
  refine mk_eq_mk_iff.mpr ⟨R, fun u hu => ?_⟩
  have hz := hQ_zero u hu
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range] at hz
  exact hz

noncomputable def algSubalg : Subalgebra (RatFunc ℝ) Germ :=
  integralClosure (RatFunc ℝ) Germ

lemma isAlgFn_of_mem_algSubalg {f : ℝ → ℝ} (h : mk f ∈ algSubalg) :
    ∃ R : ℝ, IsAlgFn R f := by
  obtain ⟨P, hP_monic, hP_eval⟩ := h
  obtain ⟨d, Q, hd_ne, hQ_ne, hQ_map⟩ := exists_clear_denom P hP_monic.ne_zero
  have hQ_eval : Polynomial.eval₂ ofPoly (mk f) Q = 0 := by
    rw [← ofRatFunc_comp_algebraMap, ← Polynomial.eval₂_map, hQ_map,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change ofRatFunc _ * Polynomial.eval₂ (algebraMap (RatFunc ℝ) Germ) (mk f) P = 0
    rw [hP_eval, mul_zero]
  rw [Polynomial.eval₂_eq_sum_range] at hQ_eval
  simp_rw [mk_pow, ofPoly_apply, ← mk_mul] at hQ_eval
  rw [mk_sum] at hQ_eval
  obtain ⟨R, hR⟩ := mk_eq_mk_iff.mp hQ_eval
  refine ⟨R, Q, hQ_ne, fun u hu => ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact hR u hu

lemma isAlgFn_const (c : ℝ) : IsAlgFn 0 (fun _ => c) :=
  ⟨Polynomial.X - Polynomial.C (Polynomial.C c),
    Polynomial.X_sub_C_ne_zero _,
    fun _ _ => by simp⟩

lemma isAlgFn_id : IsAlgFn 0 (fun u => u) :=
  ⟨Polynomial.X - Polynomial.C Polynomial.X,
    Polynomial.X_sub_C_ne_zero _,
    fun _ _ => by simp⟩

lemma isAlgFn_add {R1 R2 : ℝ} {f g : ℝ → ℝ}
    (hf : IsAlgFn R1 f) (hg : IsAlgFn R2 g) : ∃ R, IsAlgFn R (fun u => f u + g u) :=
  isAlgFn_of_mem_algSubalg (algSubalg.add_mem (isIntegral_of_isAlgFn hf) (isIntegral_of_isAlgFn hg))

lemma isAlgFn_sub {R1 R2 : ℝ} {f g : ℝ → ℝ}
    (hf : IsAlgFn R1 f) (hg : IsAlgFn R2 g) : ∃ R, IsAlgFn R (fun u => f u - g u) :=
  isAlgFn_of_mem_algSubalg (algSubalg.sub_mem (isIntegral_of_isAlgFn hf) (isIntegral_of_isAlgFn hg))

lemma isAlgFn_mul {R1 R2 : ℝ} {f g : ℝ → ℝ}
    (hf : IsAlgFn R1 f) (hg : IsAlgFn R2 g) : ∃ R, IsAlgFn R (fun u => f u * g u) :=
  isAlgFn_of_mem_algSubalg (algSubalg.mul_mem (isIntegral_of_isAlgFn hf) (isIntegral_of_isAlgFn hg))

lemma isAlgFn_div_const {R : ℝ} {f : ℝ → ℝ} (hf : IsAlgFn R f) (c : ℝ) :
    ∃ R', IsAlgFn R' (fun u => f u / c) := by
  have : (fun u => f u / c) = (fun u => f u * c⁻¹) := by ext u; ring
  rw [this]
  exact isAlgFn_mul hf (isAlgFn_const c⁻¹)

/-- If `f` satisfies a polynomial equation `P(g(u), f(u)) = 0` on `(R, ∞)` of exact degree `d₀`
with leading coefficient nonzero for all `u > R`, and each `g i` is `IsAlgFn R`, then
`f` is `IsAlgFn R'` on some ray `(R', ∞)`. -/
lemma isAlgFn_of_mvpoly_root {m : ℕ} {R : ℝ}
    (P : Polynomial (MvPolynomial (Fin m) ℝ)) (d₀ : ℕ)
    (g : Fin m → ℝ → ℝ) (f : ℝ → ℝ)
    (hg : ∀ i, IsAlgFn R (g i))
    (hroot : ∀ u, R < u →
      (P.map (MvPolynomial.eval (fun i => g i u))).eval (f u) = 0)
    (hdeg : ∀ j > d₀, ∀ u, R < u → MvPolynomial.eval (fun i => g i u) (P.coeff j) = 0)
    (hlc : ∀ u, R < u → MvPolynomial.eval (fun i => g i u) (P.coeff d₀) ≠ 0) :
    ∃ R' ≥ R, IsAlgFn R' f := by
  classical
  let gG : Fin m → Germ := fun i => mk (g i)
  let A : Subalgebra (RatFunc ℝ) Germ := Algebra.adjoin (RatFunc ℝ) (Set.range gG)
  have hA_fin : Module.Finite (RatFunc ℝ) A := by
    have hfg : A.toSubmodule.FG :=
      fg_adjoin_of_finite (Set.finite_range gG) (fun x ⟨i, hi⟩ => hi ▸ isIntegral_of_isAlgFn (hg i))
    exact Module.Finite.iff_fg.mpr hfg
  let baseHom : ℝ →+* Germ :=
    (algebraMap (RatFunc ℝ) Germ).comp ((algebraMap (Polynomial ℝ) (RatFunc ℝ)).comp Polynomial.C)
  let evA : MvPolynomial (Fin m) ℝ →+* Germ := MvPolynomial.eval₂Hom baseHom gG
  have hevA_eq (q : MvPolynomial (Fin m) ℝ) :
      evA q = mk (fun u => MvPolynomial.eval (fun i => g i u) q) := by
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [show evA (MvPolynomial.C c) = baseHom c from MvPolynomial.eval₂Hom_C _ _ _]
      change (algebraMap (RatFunc ℝ) Germ) (algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.C c)) =
        mk (fun u => MvPolynomial.eval (fun i => g i u) (MvPolynomial.C c))
      simpa [MvPolynomial.eval_C, RatFunc.algebraMap_C] using algebraMap_ratFunc_C c
    | add p q hp hq =>
      rw [map_add, hp, hq, ← mk_add]
      exact mk_eq_mk_iff.mpr ⟨0, fun u _ => by simp⟩
    | mul_X p i hp =>
      rw [map_mul, hp]
      have hX : evA (MvPolynomial.X i) = mk (g i) := MvPolynomial.eval₂Hom_X' _ _ _
      rw [hX, ← mk_mul]
      exact mk_eq_mk_iff.mpr ⟨0, fun u _ => by simp⟩
  have hevA_mem (q : MvPolynomial (Fin m) ℝ) : evA q ∈ A := by
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [show evA (MvPolynomial.C c) = baseHom c from MvPolynomial.eval₂Hom_C _ _ _]
      exact A.algebraMap_mem _
    | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      have hX : evA (MvPolynomial.X i) = gG i := MvPolynomial.eval₂Hom_X' _ _ _
      rw [hX]
      exact A.mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  -- The leading coefficient c := evA (P.coeff d₀) is a unit in Germ, hence a unit in A!
  let cG : A := ⟨evA (P.coeff d₀), hevA_mem _⟩
  have hc_unit_germ : IsUnit (cG : Germ) := by
    refine ⟨⟨cG, mk (fun u => (MvPolynomial.eval (fun i => g i u) (P.coeff d₀))⁻¹), ?_, ?_⟩, rfl⟩
    · change evA (P.coeff d₀) * _ = 1
      rw [hevA_eq, ← mk_mul]
      exact mk_eq_mk_iff.mpr ⟨R, fun u hu => by simp [mul_inv_cancel₀ (hlc u hu)]⟩
    · change _ * evA (P.coeff d₀) = 1
      rw [hevA_eq, ← mk_mul]
      exact mk_eq_mk_iff.mpr ⟨R, fun u hu => by simp [inv_mul_cancel₀ (hlc u hu)]⟩
  have hc_inv_mem : ∃ b : A, cG * b = 1 := by
    let L : A →ₗ[RatFunc ℝ] A := LinearMap.mulLeft (RatFunc ℝ) cG
    have hLinj : Function.Injective L := by
      intro x y hxy
      apply Subtype.ext
      have h1 : (cG : Germ) * (x : Germ) = (cG : Germ) * (y : Germ) := congr_arg Subtype.val hxy
      exact hc_unit_germ.mul_left_cancel h1
    have hLsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hLinj
    obtain ⟨b, hb⟩ := hLsurj 1
    exact ⟨b, hb⟩
  obtain ⟨cInv, hcInv⟩ := hc_inv_mem
  -- Truncate P to degree d₀ and normalize by cInv to obtain a monic polynomial over A vanishing at mk f!
  let PA : Polynomial A := ∑ i ∈ Finset.range (d₀ + 1),
    Polynomial.monomial i (⟨evA (P.coeff i), hevA_mem _⟩ : A)
  let Pmon : Polynomial A := Polynomial.C cInv * PA
  have hPmon_monic : Pmon.Monic := by
    have hdeg_PA : PA.natDegree ≤ d₀ := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      simp [PA, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
        show ¬i < d₀ + 1 by omega]
    have hcoeff_d₀ : PA.coeff d₀ = cG := by
      simp [PA, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, cG]
    have hPA_deg_eq : Pmon.natDegree ≤ d₀ :=
      (Polynomial.natDegree_C_mul_le cInv PA).trans hdeg_PA
    have hPmon_coeff_d₀ : Pmon.coeff d₀ = 1 := by
      rw [Polynomial.coeff_C_mul, hcoeff_d₀, mul_comm, hcInv]
    have hdeg_eq : Pmon.natDegree = d₀ :=
      le_antisymm hPA_deg_eq (Polynomial.le_natDegree_of_ne_zero (by
        rw [hPmon_coeff_d₀]
        intro h10
        have := congr_arg Subtype.val h10
        change (1 : Germ) = 0 at this
        obtain ⟨M, hM⟩ := mk_eq_mk_iff.mp this
        exact one_ne_zero (hM (M + 1) (by linarith))))
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hPmon_coeff_d₀]
  have hPmon_eval : Polynomial.eval₂ (algebraMap A Germ) (mk f) Pmon = 0 := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    suffices h0 : Polynomial.eval₂ (algebraMap A Germ) (mk f) PA = 0 by simp [h0]
    simp only [PA, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
    have hterm (i : ℕ) : (algebraMap A Germ) ⟨evA (P.coeff i), hevA_mem _⟩ * mk f ^ i =
        mk (fun u => MvPolynomial.eval (fun j => g j u) (P.coeff i) * f u ^ i) := by
      change evA (P.coeff i) * mk f ^ i = _
      rw [hevA_eq, mk_pow, ← mk_mul]
      exact mk_eq_mk_iff.mpr ⟨0, fun u _ => rfl⟩
    simp_rw [hterm, mk_sum]
    refine mk_eq_mk_iff.mpr ⟨R, fun u hu => ?_⟩
    have hz := hroot u hu
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range] at hz
    have hsame : ∑ i ∈ Finset.range (d₀ + 1), MvPolynomial.eval (fun j => g j u) (P.coeff i) * f u ^ i =
        ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.eval (fun j => g j u) (P.coeff i) * f u ^ i := by
      refine Finset.sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
      · intro i hi hni
        simp only [Finset.mem_range] at hi hni
        have : P.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [this]
      · intro i hi hni
        simp only [Finset.mem_range] at hi hni
        simp [hdeg i (by omega) u hu]
    change ∑ i ∈ Finset.range (d₀ + 1), MvPolynomial.eval (fun j => g j u) (P.coeff i) * f u ^ i = 0
    rw [hsame, hz]
  have hf_int_A : IsIntegral A (mk f) := ⟨Pmon, hPmon_monic, hPmon_eval⟩
  have hA_int : Algebra.IsIntegral (RatFunc ℝ) A := Algebra.IsIntegral.of_finite (RatFunc ℝ) A
  have hf_int : IsIntegral (RatFunc ℝ) (mk f) := isIntegral_trans _ hf_int_A
  obtain ⟨R', hR'⟩ := isAlgFn_of_mem_algSubalg hf_int
  exact ⟨max R R', le_max_left _ _, hR'.mono (le_max_right _ _)⟩

end Germ

/-! ### Part B: `deg(gcd(f, g)) = m + n - rank(sylvester f g m n)` over any field -/

/-- The rank of the Sylvester matrix equals `m + n - (gcd f g).natDegree` when
`f.natDegree = m`, `g.natDegree = n`, and both are nonzero. -/
theorem sylvester_rank_add_gcd_deg {K : Type*} [Field K] [DecidableEq K]
    (f g : Polynomial K) (m n : ℕ)
    (hf : f.natDegree = m) (hg : g.natDegree = n)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) :
    (Polynomial.sylvester f g m n).rank + (EuclideanDomain.gcd f g).natDegree = m + n := by
  let S := Polynomial.sylvesterMap f g hf.le hg.le
  let eCol : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  let bDom := (Polynomial.degreeLT.basis K m).prod (Polynomial.degreeLT.basis K n)
  let bCod := Polynomial.degreeLT.basis K (m + n)
  have hmat_sub : (S.toMatrix bDom bCod).submatrix id eCol.symm = Polynomial.sylvester f g m n := by
    have h := Polynomial.toMatrix_sylvesterMap f g hf.le hg.le
    ext i j
    change (S.toMatrix bDom bCod) i (eCol.symm j) = _
    rw [h]
    simp [Polynomial.sylvester, Matrix.of_apply, eCol]
  have hrank_eq : (Polynomial.sylvester f g m n).rank = Module.finrank K (LinearMap.range S) := by
    have hre : Matrix.reindex (Equiv.refl (Fin (m + n))) eCol (S.toMatrix bDom bCod) =
        Polynomial.sylvester f g m n := by
      ext i j; simpa [Matrix.reindex_apply] using congr_fun (congr_fun hmat_sub i) j
    rw [← hre, Matrix.rank_reindex, Matrix.rank]
    have hlin : (S.toMatrix bDom bCod).mulVecLin =
        bCod.equivFun.toLinearMap.comp (S.comp bDom.equivFun.symm.toLinearMap) := by
      apply LinearMap.ext; intro v
      ext i
      have h1 := LinearMap.toMatrix_mulVec_repr bDom bCod S (bDom.equivFun.symm v)
      have hv : ⇑(bDom.repr (bDom.equivFun.symm v)) = v := by
        ext j; change bDom.equivFun (bDom.equivFun.symm v) j = v j
        cases j <;> simp [Finsupp.single_apply]
      rw [hv] at h1
      simpa [Matrix.mulVecLin_apply] using congr_fun h1 i
    rw [hlin, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr bDom.equivFun.symm.surjective)]
    exact LinearEquiv.finrank_map_eq bCod.equivFun (LinearMap.range S)
  -- Show dim ker S = (gcd f g).natDegree.
  let d := EuclideanDomain.gcd f g
  have hd_ne : d ≠ 0 := by
    intro h0; exact hf0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left f g))
  obtain ⟨f₁, hf₁⟩ := EuclideanDomain.gcd_dvd_left f g
  obtain ⟨g₁, hg₁⟩ := EuclideanDomain.gcd_dvd_right f g
  have hf₁_ne : f₁ ≠ 0 := fun h0 => hf0 (by rw [hf₁, h0, mul_zero])
  have hg₁_ne : g₁ ≠ 0 := fun h0 => hg0 (by rw [hg₁, h0, mul_zero])
  have hdeg_f₁ : f₁.natDegree + d.natDegree = m := by
    rw [← Polynomial.natDegree_mul hf₁_ne hd_ne, mul_comm, ← hf₁, hf]
  have hdeg_g₁ : g₁.natDegree + d.natDegree = n := by
    rw [← Polynomial.natDegree_mul hg₁_ne hd_ne, mul_comm, ← hg₁, hg]
  have hcop : IsCoprime f₁ g₁ := by
    let c := EuclideanDomain.gcd f₁ g₁
    have hc_ne : c ≠ 0 := fun h0 => hf₁_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left f₁ g₁))
    have hdc_dvd_f : d * c ∣ f := by
      rw [hf₁]; exact mul_dvd_mul_left d (EuclideanDomain.gcd_dvd_left f₁ g₁)
    have hdc_dvd_g : d * c ∣ g := by
      rw [hg₁]; exact mul_dvd_mul_left d (EuclideanDomain.gcd_dvd_right f₁ g₁)
    have hdc_dvd_d : d * c ∣ d := EuclideanDomain.dvd_gcd hdc_dvd_f hdc_dvd_g
    have hc_dvd_1 : c ∣ 1 := by
      obtain ⟨q, hq⟩ := hdc_dvd_d
      refine ⟨q, mul_left_cancel₀ hd_ne ?_⟩
      calc d * 1 = d := mul_one d
        _ = d * c * q := hq
        _ = d * (c * q) := mul_assoc d c q
    have hunit : IsUnit c := isUnit_of_dvd_one hc_dvd_1
    have := EuclideanDomain.gcd_isUnit_iff.mp hunit
    exact this
  let toKer : Polynomial.degreeLT K d.natDegree →ₗ[K] LinearMap.ker S :=
    { toFun := fun h =>
        ⟨(⟨h.1 * f₁, by
            rw [Polynomial.mem_degreeLT]
            by_cases hh : h.1 = 0
            · simp [hh]
            · rw [Polynomial.degree_eq_natDegree (mul_ne_zero hh hf₁_ne),
                Polynomial.natDegree_mul hh hf₁_ne]
              have hdlt : h.1.natDegree < d.natDegree := by
                have := Polynomial.mem_degreeLT.mp h.2
                rw [Polynomial.degree_eq_natDegree hh] at this
                exact_mod_cast this
              exact_mod_cast (by omega : h.1.natDegree + f₁.natDegree < m)⟩,
          ⟨-(h.1 * g₁), by
            rw [Polynomial.mem_degreeLT]
            by_cases hh : h.1 = 0
            · simp [hh]
            · rw [Polynomial.degree_neg, Polynomial.degree_eq_natDegree (mul_ne_zero hh hg₁_ne),
                Polynomial.natDegree_mul hh hg₁_ne]
              have hdlt : h.1.natDegree < d.natDegree := by
                have := Polynomial.mem_degreeLT.mp h.2
                rw [Polynomial.degree_eq_natDegree hh] at this
                exact_mod_cast this
              exact_mod_cast (by omega : h.1.natDegree + g₁.natDegree < n)⟩),
          by
            rw [LinearMap.mem_ker]
            apply Subtype.ext
            change f * (-(h.1 * g₁)) + g * (h.1 * f₁) = 0
            calc f * (-(h.1 * g₁)) + g * (h.1 * f₁)
                = (d * f₁) * (-(h.1 * g₁)) + (d * g₁) * (h.1 * f₁) := by rw [← hf₁, ← hg₁]
              _ = 0 := by ring⟩
      map_add' := fun a b => by
        apply Subtype.ext; apply Prod.ext <;> (apply Subtype.ext; simp [add_mul]; try ring)
      map_smul' := fun r a => by
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> simp }
  have hbij : Function.Bijective toKer := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have h1 : a.1 * f₁ = b.1 * f₁ := by
        have := congr_arg (fun z => z.1.1.1) hab
        simpa [toKer] using this
      exact mul_right_cancel₀ hf₁_ne h1
    · rintro ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, hker⟩
      have heq0 : p * g + q * f = 0 := by
        have := congr_arg Subtype.val hker
        change f * q + g * p = 0 at this
        linear_combination this
      have heq1 : p * g₁ + q * f₁ = 0 := by
        apply mul_left_cancel₀ hd_ne
        calc d * (p * g₁ + q * f₁) = p * (d * g₁) + q * (d * f₁) := by ring
          _ = p * g + q * f := by rw [← hg₁, ← hf₁]
          _ = 0 := heq0
          _ = d * 0 := (mul_zero d).symm
      have hf1_dvd_p : f₁ ∣ p := by
        have : f₁ ∣ p * g₁ := ⟨-q, by linear_combination heq1⟩
        exact hcop.dvd_of_dvd_mul_right this
      obtain ⟨h, hh⟩ := hf1_dvd_p
      have hq_eq : q = -(h * g₁) := by
        apply mul_left_cancel₀ hf₁_ne
        calc f₁ * q = q * f₁ := mul_comm _ _
          _ = -(p * g₁) := by linear_combination heq1
          _ = -(f₁ * h * g₁) := by rw [hh]
          _ = f₁ * (-(h * g₁)) := by ring
      have hh_mem : h ∈ Polynomial.degreeLT K d.natDegree := by
        rw [Polynomial.mem_degreeLT]
        by_cases hh0 : h = 0
        · simp [hh0]
        · have hp0 : p ≠ 0 := by rw [hh]; exact mul_ne_zero hf₁_ne hh0
          rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hp0] at hp
          have hplt : p.natDegree < m := by exact_mod_cast hp
          rw [hh, Polynomial.natDegree_mul hf₁_ne hh0] at hplt
          rw [Polynomial.degree_eq_natDegree hh0]
          exact_mod_cast (by omega : h.natDegree < d.natDegree)
      refine ⟨⟨h, hh_mem⟩, ?_⟩
      apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
      · change h * f₁ = p; rw [mul_comm, ← hh]
      · change -(h * g₁) = q; exact hq_eq.symm
  have hker_dim : Module.finrank K (LinearMap.ker S) = d.natDegree := by
    have heq := LinearEquiv.ofBijective toKer hbij
    rw [← heq.finrank_eq]
    exact Module.finrank_eq_card_basis (Polynomial.degreeLT.basis K d.natDegree) |>.trans (by simp)
  have hrank_null := LinearMap.finrank_range_add_finrank_ker S
  have hdom_dim : Module.finrank K (Polynomial.degreeLT K m × Polynomial.degreeLT K n) = m + n := by
    rw [Module.finrank_prod,
      (Module.finrank_eq_card_basis (Polynomial.degreeLT.basis K m)).trans (Fintype.card_fin m),
      (Module.finrank_eq_card_basis (Polynomial.degreeLT.basis K n)).trans (Fintype.card_fin n)]
  change Module.finrank K (LinearMap.ker S) = (EuclideanDomain.gcd f g).natDegree at hker_dim
  omega

end OMA.MO53609.AlgSylvester



open Filter Polynomial
open scoped BigOperators Topology

namespace OMA.MO53609.Delin

/-! ### Part 4: Delineability, Cylindrical Algebraic Decomposition, and Curve Extraction -/

/-- Check sign invariance of a polynomial on a set. -/
def ConstSignOn {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  (∀ x ∈ S, MvPolynomial.eval x P = 0) ∨
  (∀ x ∈ S, 0 < MvPolynomial.eval x P) ∨
  (∀ x ∈ S, MvPolynomial.eval x P < 0)

lemma constSignOn_of_ne_zero_of_isConnected {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    {S : Set (Fin n → ℝ)} (hconn : IsConnected S)
    (hne : ∀ x ∈ S, MvPolynomial.eval x P ≠ 0) :
    ConstSignOn P S := by
  have hcont : Continuous (fun x : Fin n → ℝ => MvPolynomial.eval x P) :=
    MvPolynomial.continuous_eval P
  have hpc : IsPreconnected ((fun x : Fin n → ℝ => MvPolynomial.eval x P) '' S) :=
    hconn.isPreconnected.image _ hcont.continuousOn
  by_cases hpos : ∃ x ∈ S, 0 < MvPolynomial.eval x P
  · refine Or.inr (Or.inl fun y hy => ?_)
    by_contra! hle
    have hlt : MvPolynomial.eval y P < 0 := lt_of_le_of_ne hle (hne y hy)
    obtain ⟨x, hx, hxp⟩ := hpos
    have h0 : (0 : ℝ) ∈ (fun z => MvPolynomial.eval z P) '' S :=
      hpc.Icc_subset ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ ⟨hlt.le, hxp.le⟩
    obtain ⟨z, hz, hz0⟩ := h0
    exact hne z hz hz0
  · refine Or.inr (Or.inr fun y hy => ?_)
    push Not at hpos
    exact lt_of_le_of_ne (hpos y hy) (hne y hy)

/-- Equivalence `Fin (n + 1) ≃ Fin (n + 1)` sending `Fin.last n ↦ 0` and `i.castSucc ↦ i.succ`. -/
def lastToZero (n : ℕ) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun := Fin.lastCases 0 Fin.succ
  invFun := Fin.cases (Fin.last n) Fin.castSucc
  left_inv i := by cases i using Fin.lastCases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

/-- View `MvPolynomial (Fin (n + 1)) ℝ` as a univariate polynomial in the LAST coordinate `x_n`
with coefficients in `MvPolynomial (Fin n) ℝ`. -/
noncomputable def splitLast (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (Fin n) ℝ) :=
  (MvPolynomial.renameEquiv ℝ (lastToZero n)).trans (MvPolynomial.finSuccEquiv ℝ n)

lemma eval_splitLast {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℝ) (x : Fin n → ℝ) (y : ℝ) :
    ((splitLast n P).map (MvPolynomial.eval x)).eval y =
      MvPolynomial.eval (Fin.snoc x y) P := by
  simp only [splitLast, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply]
  rw [← MvPolynomial.eval_eq_eval_mv_eval']
  simp only [MvPolynomial.eval_rename]
  congr 2
  funext i
  cases i using Fin.lastCases <;> simp [lastToZero]

/-- Specialization of `P ∈ ℝ[x_0, ..., x_{n-1}][y]` at `x : Fin n → ℝ`. -/
noncomputable def specPoly {n : ℕ} (P : Polynomial (MvPolynomial (Fin n) ℝ)) (x : Fin n → ℝ) :
    Polynomial ℝ :=
  P.map (MvPolynomial.eval x)

/-- Complex specialization of `P ∈ ℝ[x_0, ..., x_{n-1}][y]` at `x : Fin n → ℝ`. -/
noncomputable def specPolyC {n : ℕ} (P : Polynomial (MvPolynomial (Fin n) ℝ)) (x : Fin n → ℝ) :
    Polynomial ℂ :=
  (specPoly P x).map (algebraMap ℝ ℂ)

lemma eval_specPolyC_ofReal {n : ℕ} (P : Polynomial (MvPolynomial (Fin n) ℝ))
    (x : Fin n → ℝ) (y : ℝ) :
    (specPolyC P x).eval (y : ℂ) = Complex.ofReal ((specPoly P x).eval y) := by
  change ((specPoly P x).map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ y) =
    algebraMap ℝ ℂ ((specPoly P x).eval y)
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

lemma iterate_deriv_specPoly {n : ℕ} (P : Polynomial (MvPolynomial (Fin n) ℝ))
    (x : Fin n → ℝ) (k : ℕ) :
    Polynomial.derivative^[k] (specPoly P x) = specPoly (Polynomial.derivative^[k] P) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [specPoly, Polynomial.derivative_map]

lemma iterate_deriv_specPolyC {n : ℕ} (P : Polynomial (MvPolynomial (Fin n) ℝ))
    (x : Fin n → ℝ) (k : ℕ) :
    Polynomial.derivative^[k] (specPolyC P x) = specPolyC (Polynomial.derivative^[k] P) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [specPolyC, specPoly, Polynomial.derivative_map]

/-- A complex polynomial's Cauchy root bound: every root has norm `≤ 1 + ∑ |c_i / c_d|`. -/
lemma norm_root_le_cauchy {p : Polynomial ℂ} {d : ℕ} (hd : p.natDegree = d)
    (hlc : p.coeff d ≠ 0) {z : ℂ} (hz : p.eval z = 0) :
    ‖z‖ ≤ 1 + ∑ i ∈ Finset.range d, ‖p.coeff i‖ / ‖p.coeff d‖ := by
  by_cases hz1 : ‖z‖ ≤ 1
  · have : 0 ≤ ∑ i ∈ Finset.range d, ‖p.coeff i‖ / ‖p.coeff d‖ :=
      Finset.sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith
  · push Not at hz1
    have hz_pos : 0 < ‖z‖ := by linarith
    have hsum : p.coeff d * z ^ d = -(∑ i ∈ Finset.range d, p.coeff i * z ^ i) := by
      rw [Polynomial.eval_eq_sum_range, hd, Finset.sum_range_succ] at hz
      linear_combination hz
    have hnorm := congr_arg norm hsum
    rw [norm_mul, norm_pow, norm_neg] at hnorm
    have hbd : ‖p.coeff d‖ * ‖z‖ ^ d ≤ (∑ i ∈ Finset.range d, ‖p.coeff i‖) * ‖z‖ ^ (d - 1) := by
      calc ‖p.coeff d‖ * ‖z‖ ^ d
          = ‖∑ i ∈ Finset.range d, p.coeff i * z ^ i‖ := hnorm
        _ ≤ ∑ i ∈ Finset.range d, ‖p.coeff i * z ^ i‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range d, ‖p.coeff i‖ * ‖z‖ ^ i := by simp [norm_pow]
        _ ≤ ∑ i ∈ Finset.range d, ‖p.coeff i‖ * ‖z‖ ^ (d - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hid : i ≤ d - 1 := by have := Finset.mem_range.mp hi; omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1.le hid) (norm_nonneg _)
        _ = (∑ i ∈ Finset.range d, ‖p.coeff i‖) * ‖z‖ ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0
      simp at hnorm
      exact hlc hnorm
    have hpow : ‖z‖ ^ d = ‖z‖ * ‖z‖ ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ']
    rw [hpow, ← mul_assoc] at hbd
    have hcancel := le_of_mul_le_mul_right hbd (pow_pos hz_pos (d - 1))
    have hlc_pos : 0 < ‖p.coeff d‖ := norm_pos_iff.mpr hlc
    have hdiv : ‖z‖ ≤ ∑ i ∈ Finset.range d, ‖p.coeff i‖ / ‖p.coeff d‖ := by
      rw [← Finset.sum_div, le_div_iff₀ hlc_pos, mul_comm]
      exact hcancel
    linarith

/-- `(X - C r) ^ m ∣ f ↔ ∀ j < m, f^{(j)}(r) = 0` over a characteristic-0 field. -/
lemma pow_X_sub_C_dvd_iff_deriv {K : Type*} [Field K] [CharZero K]
    (f : Polynomial K) (r : K) (m : ℕ) :
    (Polynomial.X - Polynomial.C r) ^ m ∣ f ↔
      ∀ j < m, (Polynomial.derivative^[j] f).eval r = 0 := by
  have hcomp : f = (f.taylor r).comp (Polynomial.X - Polynomial.C r) := by
    rw [Polynomial.taylor_apply, Polynomial.comp_assoc]
    simp
  have hdvd_taylor : (Polynomial.X - Polynomial.C r) ^ m ∣ f ↔ Polynomial.X ^ m ∣ f.taylor r := by
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q.taylor r, ?_⟩
      have h := congr_arg (Polynomial.taylor r) hq
      rw [Polynomial.taylor_mul, Polynomial.taylor_pow] at h
      have hX : Polynomial.taylor r (Polynomial.X - Polynomial.C r) = Polynomial.X := by
        rw [Polynomial.taylor_apply, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
        ring
      rwa [hX] at h
    · rintro ⟨q, hq⟩
      refine ⟨q.comp (Polynomial.X - Polynomial.C r), ?_⟩
      rw [hcomp, hq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  rw [hdvd_taylor, Polynomial.X_pow_dvd_iff]
  have hcoeff (j : ℕ) : (f.taylor r).coeff j = 0 ↔ (Polynomial.derivative^[j] f).eval r = 0 := by
    rw [Polynomial.taylor_coeff]
    have hsm : (j.factorial : K) • Polynomial.hasseDeriv j f = Polynomial.derivative^[j] f := by
      have hnat : j.factorial • Polynomial.hasseDeriv j f = Polynomial.derivative^[j] f :=
        congr_fun (Polynomial.factorial_smul_hasseDeriv (R := K) j) f
      simpa [← Nat.cast_smul_eq_nsmul K] using hnat
    have hfac : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hev : (Polynomial.derivative^[j] f).eval r = (j.factorial : K) * (Polynomial.hasseDeriv j f).eval r := by
      rw [← hsm, Polynomial.eval_smul, smul_eq_mul]
    rw [hev]
    exact ⟨fun hz => by simp [hz], fun hz => (mul_eq_zero.mp hz).resolve_left hfac⟩
  constructor
  · intro h j hj; exact (hcoeff j).mp (h j hj)
  · intro h j hj; exact (hcoeff j).mpr (h j hj)

/-- Multiplicity characterization via iterated derivatives over a characteristic-0 field. -/
lemma rootMultiplicity_eq_iff_deriv {K : Type*} [Field K] [CharZero K]
    {f : Polynomial K} (hf : f ≠ 0) {r : K} {k : ℕ} :
    f.rootMultiplicity r = k ↔
      (∀ j < k, (Polynomial.derivative^[j] f).eval r = 0) ∧
      (Polynomial.derivative^[k] f).eval r ≠ 0 := by
  have hle (m : ℕ) : m ≤ f.rootMultiplicity r ↔
      ∀ j < m, (Polynomial.derivative^[j] f).eval r = 0 := by
    rw [Polynomial.le_rootMultiplicity_iff hf, pow_X_sub_C_dvd_iff_deriv]
  constructor
  · intro heq
    refine ⟨(hle k).mp heq.symm.le, fun hz => ?_⟩
    have h1 : k + 1 ≤ f.rootMultiplicity r := (hle (k + 1)).mpr fun j hj => by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact (hle k).mp heq.symm.le j hlt
      · exact hz
    omega
  · rintro ⟨hzero, hnz⟩
    have h1 : k ≤ f.rootMultiplicity r := (hle k).mpr hzero
    have h2 : ¬(k + 1 ≤ f.rootMultiplicity r) :=
      fun h => hnz ((hle (k + 1)).mp h k (Nat.lt_succ_self k))
    omega

lemma multiset_sum_count_toFinset {α : Type*} [DecidableEq α] (m : Multiset α) :
    ∑ x ∈ m.toFinset, m.count x = m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    by_cases ha : a ∈ m
    · rw [Multiset.toFinset_cons, Finset.insert_eq_of_mem (Multiset.mem_toFinset.mpr ha),
        Multiset.card_cons, ← ih]
      rw [← Finset.add_sum_erase (s := m.toFinset) (f := fun x => (a ::ₘ m).count x)
          (Multiset.mem_toFinset.mpr ha),
        ← Finset.add_sum_erase (s := m.toFinset) (f := fun x => m.count x)
          (Multiset.mem_toFinset.mpr ha)]
      simp only [Multiset.count_cons_self]
      have heq : ∑ x ∈ m.toFinset.erase a, (a ::ₘ m).count x =
          ∑ x ∈ m.toFinset.erase a, m.count x :=
        Finset.sum_congr rfl fun x hx => Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx) _
      rw [heq]; omega
    · rw [Multiset.toFinset_cons, Finset.sum_insert (by simpa using ha),
        Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha, Multiset.card_cons, ← ih]
      have heq : ∑ x ∈ m.toFinset, (a ::ₘ m).count x = ∑ x ∈ m.toFinset, m.count x :=
        Finset.sum_congr rfl fun x hx =>
          Multiset.count_cons_of_ne (fun h => ha (by rw [← h]; exact Multiset.mem_toFinset.mp hx)) _
      rw [heq]; omega

/-- Exact number of distinct complex roots of `f` (nonzero) equals `natDegree f - natDegree (gcd f f')`. -/
lemma card_distinct_roots_add_gcd_deriv {f : Polynomial ℂ} (hf : f ≠ 0) :
    f.roots.toFinset.card + (EuclideanDomain.gcd f f.derivative).natDegree = f.natDegree := by
  have hsplit : f.Splits := IsAlgClosed.splits f
  have hsum : ∑ r ∈ f.roots.toFinset, f.rootMultiplicity r = f.natDegree := by
    have hcard : f.roots.card = f.natDegree := Polynomial.splits_iff_card_roots.mp hsplit
    rw [← hcard, Finset.sum_congr rfl (fun r _ => (Polynomial.count_roots f).symm)]
    exact multiset_sum_count_toFinset f.roots
  have hgcd_sum : ∑ r ∈ f.roots.toFinset, (f.rootMultiplicity r - 1) =
      (EuclideanDomain.gcd f f.derivative).natDegree := by
    by_cases hdeg0 : f.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      have hne0 : f.coeff 0 ≠ 0 := by
        intro hz; apply hf; rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hz, map_zero]
      simp [Polynomial.roots_C, Polynomial.derivative_C, EuclideanDomain.gcd_zero_right]
    · have hf'_ne : f.derivative ≠ 0 := by
        intro h0
        exact hdeg0 ((Polynomial.derivative_eq_zero).mp h0)
      let g := EuclideanDomain.gcd f f.derivative
      have hg_ne : g ≠ 0 := fun h0 => hf (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left f _))
      have hcard_g : g.roots.card = g.natDegree :=
        Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits g)
      have hsub : g.roots.toFinset ⊆ f.roots.toFinset := by
        intro r hr
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne] at hr
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
        obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left f f.derivative
        change f.eval r = 0
        rw [hq, Polynomial.eval_mul, hr.eq_zero, zero_mul]
      have hmult (r : ℂ) (hr : r ∈ f.roots.toFinset) :
          g.rootMultiplicity r = f.rootMultiplicity r - 1 := by
        have hrf : f.IsRoot r := (Polynomial.mem_roots hf).mp (Multiset.mem_toFinset.mp hr)
        have hmf_pos : 1 ≤ f.rootMultiplicity r := (Polynomial.rootMultiplicity_pos hf).mpr hrf
        have hderiv_mult : f.derivative.rootMultiplicity r = f.rootMultiplicity r - 1 := by
          have hch := (rootMultiplicity_eq_iff_deriv hf (r := r) (k := f.rootMultiplicity r)).mp rfl
          refine (rootMultiplicity_eq_iff_deriv hf'_ne (r := r) (k := f.rootMultiplicity r - 1)).mpr ?_
          constructor
          · intro j hj
            rw [← Function.iterate_succ_apply]
            exact hch.1 (j + 1) (by omega)
          · rw [← Function.iterate_succ_apply]
            have hadd : (f.rootMultiplicity r - 1).succ = f.rootMultiplicity r := by omega
            rw [hadd]
            exact hch.2
        have hle_g : g.rootMultiplicity r =
            min (f.rootMultiplicity r) (f.derivative.rootMultiplicity r) := by
          apply le_antisymm
          · exact le_min
              (Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hf (EuclideanDomain.gcd_dvd_left f _) r)
              (Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hf'_ne (EuclideanDomain.gcd_dvd_right f _) r)
          · refine (Polynomial.le_rootMultiplicity_iff hg_ne).mpr ?_
            exact EuclideanDomain.dvd_gcd
              ((Polynomial.le_rootMultiplicity_iff hf).mp (min_le_left _ _))
              ((Polynomial.le_rootMultiplicity_iff hf'_ne).mp (min_le_right _ _))
        omega
      rw [← hcard_g]
      calc ∑ r ∈ f.roots.toFinset, (f.rootMultiplicity r - 1)
          = ∑ r ∈ f.roots.toFinset, g.rootMultiplicity r :=
            Finset.sum_congr rfl fun r hr => (hmult r hr).symm
        _ = ∑ r ∈ f.roots.toFinset, g.roots.count r :=
            Finset.sum_congr rfl fun r _ => (Polynomial.count_roots g).symm
        _ = ∑ r ∈ g.roots.toFinset, g.roots.count r := by
            symm
            exact Finset.sum_subset hsub (fun r _ hnr => by
              simp only [Multiset.mem_toFinset] at hnr
              exact Multiset.count_eq_zero.mpr hnr)
        _ = g.roots.card := multiset_sum_count_toFinset g.roots
  have hdiff : ∑ r ∈ f.roots.toFinset, 1 +
      ∑ r ∈ f.roots.toFinset, (f.rootMultiplicity r - 1) =
      ∑ r ∈ f.roots.toFinset, f.rootMultiplicity r := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrf : f.IsRoot r := (Polynomial.mem_roots hf).mp (Multiset.mem_toFinset.mp hr)
    have hpos : 1 ≤ f.rootMultiplicity r := (Polynomial.rootMultiplicity_pos hf).mpr hrf
    omega
  rw [Finset.sum_const, smul_eq_mul, mul_one, hgcd_sum, hsum] at hdiff
  exact hdiff

end OMA.MO53609.Delin


/-! ### Part 5: Minors, Smooth Root Delineability, CAD Induction, and Curve Extraction -/

section CADBuild

open Filter Polynomial
open scoped BigOperators Topology

open OMA.MO53609.CAD OMA.MO53609.AlgSylvester OMA.MO53609.AlgSylvester.Germ OMA.MO53609.Delin

/-! #### 5.1 Matrix minors and rank invariance -/

/-- All `k × k` minors (`k ≤ min r c`) of a polynomial matrix. -/
noncomputable def matrixMinors {n r c : ℕ}
    (M : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) ℝ)) :
    Finset (MvPolynomial (Fin n) ℝ) :=
  (Finset.univ : Finset (Fin (min r c + 1))).biUnion fun k =>
    ((Finset.univ : Finset (Fin k.val → Fin r)) ×ˢ (Finset.univ : Finset (Fin k.val → Fin c))).image
      fun p => (M.submatrix p.1 p.2).det

lemma le_rank_iff_exists_det_ne_zero {K : Type*} [Field K] {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) K) (k : ℕ) :
    k ≤ A.rank ↔ ∃ (row : Fin k → Fin r) (col : Fin k → Fin c),
      (A.submatrix row col).det ≠ 0 := by
  classical
  constructor
  · intro hk
    -- Pick `k` linearly independent columns of `A`, then `k` linearly independent rows of that submatrix.
    have hdim_col : k ≤ Module.finrank K (Submodule.span K (Set.range fun j : Fin c => fun i : Fin r => A i j)) := by
      have : A.rank = Module.finrank K (Submodule.span K (Set.range fun j : Fin c => fun i : Fin r => A i j)) := by
        rw [Matrix.rank, Matrix.range_mulVecLin]
        rfl
      omega
    obtain ⟨sCol, hsCol_sub, hsCol_span, hsCol_li⟩ :=
      exists_linearIndependent K (Set.range fun j : Fin c => fun i : Fin r => A i j)
    have hsCol_fin : sCol.Finite := Set.Finite.subset (Set.finite_range _) hsCol_sub
    let : Fintype sCol := hsCol_fin.fintype
    have hsCol_card : k ≤ sCol.toFinset.card := by
      have hfin : Module.finrank K (Submodule.span K sCol) = sCol.toFinset.card := by
        have h1 := finrank_span_eq_card hsCol_li
        rw [Subtype.range_coe] at h1
        rw [Set.toFinset_card]
        exact h1
      rw [hsCol_span] at hfin
      omega
    have hcol_choice : ∀ v ∈ sCol, ∃ j : Fin c, (fun i => A i j) = v := fun v hv => hsCol_sub hv
    obtain ⟨tCol, htCol_sub, htCol_card⟩ := Finset.exists_subset_card_eq hsCol_card
    let eCol := tCol.equivFinOfCardEq htCol_card
    let col : Fin k → Fin c := fun j => Classical.choose (hcol_choice (eCol.symm j).1 (Set.mem_toFinset.mp (htCol_sub (eCol.symm j).2)))
    have hcol_eq (j : Fin k) : (fun i => A i (col j)) = (eCol.symm j).1 :=
      Classical.choose_spec (hcol_choice (eCol.symm j).1 (Set.mem_toFinset.mp (htCol_sub (eCol.symm j).2)))
    let B : Matrix (Fin r) (Fin k) K := A.submatrix id col
    have hB_li : LinearIndependent K (fun j : Fin k => fun i : Fin r => B i j) := by
      let idxFn : Fin k → sCol := fun j => ⟨(eCol.symm j).1, Set.mem_toFinset.mp (htCol_sub (eCol.symm j).2)⟩
      have hidx_inj : Function.Injective idxFn := fun a b hab => by
        have hv : (eCol.symm a).1 = (eCol.symm b).1 := @congr_arg sCol _ _ _ Subtype.val hab
        exact eCol.symm.injective (Subtype.ext hv)
      have h1 := hsCol_li.comp idxFn hidx_inj
      have hfun : (fun j : Fin k => fun i : Fin r => B i j) = (Subtype.val ∘ idxFn) :=
        funext fun j => hcol_eq j
      rwa [hfun]
    have hB_rank : B.rank = k := by
      rw [Matrix.rank, Matrix.range_mulVecLin]
      have h1 := finrank_span_eq_card hB_li
      have hcol_eq' : B.col = fun j : Fin k => fun i : Fin r => B i j := rfl
      rw [hcol_eq']
      simpa using h1
    -- Now apply the same argument to Bᵀ to pick `k` linearly independent rows!
    let Bt : Matrix (Fin k) (Fin r) K := B.transpose
    have hBt_rank : Bt.rank = k := by simpa [Bt] using (Matrix.rank_transpose B).trans hB_rank
    have hBt_span : Module.finrank K (Submodule.span K (Set.range fun i : Fin r => fun j : Fin k => Bt j i)) = k := by
      have : Bt.rank = Module.finrank K (Submodule.span K (Set.range fun i : Fin r => fun j : Fin k => Bt j i)) := by
        rw [Matrix.rank, Matrix.range_mulVecLin]; rfl
      omega
    obtain ⟨sRow, hsRow_sub, hsRow_span, hsRow_li⟩ :=
      exists_linearIndependent K (Set.range fun i : Fin r => fun j : Fin k => Bt j i)
    have hsRow_fin : sRow.Finite := Set.Finite.subset (Set.finite_range _) hsRow_sub
    let : Fintype sRow := hsRow_fin.fintype
    have hsRow_card : k ≤ sRow.toFinset.card := by
      have hfin : Module.finrank K (Submodule.span K sRow) = sRow.toFinset.card := by
        have h1 := finrank_span_eq_card hsRow_li
        rw [Subtype.range_coe] at h1
        rw [Set.toFinset_card]
        exact h1
      rw [hsRow_span] at hfin; omega
    obtain ⟨tRow, htRow_sub, htRow_card⟩ := Finset.exists_subset_card_eq hsRow_card
    let eRow := tRow.equivFinOfCardEq htRow_card
    let row : Fin k → Fin r := fun i => Classical.choose (hsRow_sub (Set.mem_toFinset.mp (htRow_sub (eRow.symm i).2)))
    have hrow_eq (i : Fin k) : (fun j => Bt j (row i)) = (eRow.symm i).1 :=
      Classical.choose_spec (hsRow_sub (Set.mem_toFinset.mp (htRow_sub (eRow.symm i).2)))
    let C : Matrix (Fin k) (Fin k) K := A.submatrix row col
    let Ct : Matrix (Fin k) (Fin k) K := C.transpose
    have hCt_li : LinearIndependent K (fun i : Fin k => fun j : Fin k => Ct j i) := by
      let idxFn : Fin k → sRow := fun i => ⟨(eRow.symm i).1, Set.mem_toFinset.mp (htRow_sub (eRow.symm i).2)⟩
      have hidx_inj : Function.Injective idxFn := fun a b hab => by
        have hv : (eRow.symm a).1 = (eRow.symm b).1 := @congr_arg sRow _ _ _ Subtype.val hab
        exact eRow.symm.injective (Subtype.ext hv)
      have h1 := hsRow_li.comp idxFn hidx_inj
      have hfun : (fun i : Fin k => fun j : Fin k => Ct j i) = (Subtype.val ∘ idxFn) :=
        funext fun i => hrow_eq i
      rwa [hfun]
    refine ⟨row, col, ?_⟩
    have hCt_inj : Function.Injective Ct.mulVecLin := by
      intro x y hxy
      have h0 : Ct.mulVecLin (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hlin : ∑ i : Fin k, (x i - y i) • (fun j : Fin k => Ct j i) = 0 := by
        ext j
        have := congr_fun h0 j
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using this
      have hzero := Fintype.linearIndependent_iff.mp hCt_li (fun i => x i - y i) hlin
      ext i; exact sub_eq_zero.mp (hzero i)
    intro hdet0
    have hdt : Ct.det = 0 := by simpa [Ct] using (Matrix.det_transpose C).trans hdet0
    have hker := Matrix.exists_mulVec_eq_zero_iff.mpr hdt
    obtain ⟨v, hv_ne, hv0⟩ := hker
    exact hv_ne (hCt_inj (by rw [Matrix.mulVecLin_apply, hv0, map_zero]))
  · rintro ⟨row, col, hdet⟩
    have hC_rank : (A.submatrix row col).rank = k := by
      have h1 : (A.submatrix row col).rank = Fintype.card (Fin k) :=
        Matrix.rank_of_det_ne_zero hdet
      simpa using h1
    have hle : (A.submatrix row col).eRank ≤ A.eRank := Matrix.eRank_submatrix_le A row col
    have h1 : (A.submatrix row col).rank ≤ A.rank := by
      have hc : (A.submatrix row col).eRank.toNat = (A.submatrix row col).rank := by
        rw [Matrix.eRank_toNat_eq_finrank, ← Matrix.range_mulVecLin]; rfl
      have ha : A.eRank.toNat = A.rank := by
        rw [Matrix.eRank_toNat_eq_finrank, ← Matrix.range_mulVecLin]; rfl
      rw [← hc, ← ha]
      exact ENat.toNat_le_toNat hle (ne_top_of_le_ne_top (by simp) (Matrix.eRank_le_card_width A))
    omega

lemma rank_eq_of_constSignOn_minors {n r c : ℕ}
    (M : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) ℝ))
    {S : Set (Fin n → ℝ)}
    (hcs : ∀ P ∈ matrixMinors M, ConstSignOn P S)
    {x y : Fin n → ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    (M.map (MvPolynomial.eval x)).rank = (M.map (MvPolynomial.eval y)).rank := by
  have hle_iff (k : ℕ) (hk : k ≤ min r c) :
      k ≤ (M.map (MvPolynomial.eval x)).rank ↔ k ≤ (M.map (MvPolynomial.eval y)).rank := by
    rw [le_rank_iff_exists_det_ne_zero, le_rank_iff_exists_det_ne_zero]
    have hdet_eval (row : Fin k → Fin r) (col : Fin k → Fin c) (z : Fin n → ℝ) :
        ((M.map (MvPolynomial.eval z)).submatrix row col).det =
          MvPolynomial.eval z ((M.submatrix row col).det) := by
      have : (M.map (MvPolynomial.eval z)).submatrix row col =
          (MvPolynomial.eval z).mapMatrix (M.submatrix row col) := by ext i j; rfl
      rw [this, ← RingHom.map_det]
    constructor
    · rintro ⟨row, col, hne⟩
      refine ⟨row, col, ?_⟩
      have hmem : (M.submatrix row col).det ∈ matrixMinors M := by
        simp only [matrixMinors, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_product]
        exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, (row, col), rfl⟩
      rw [hdet_eval] at hne ⊢
      rcases hcs _ hmem with h0 | hpos | hneg
      · exact (hne (h0 x hx)).elim
      · exact (hpos y hy).ne'
      · exact (hneg y hy).ne
    · rintro ⟨row, col, hne⟩
      refine ⟨row, col, ?_⟩
      have hmem : (M.submatrix row col).det ∈ matrixMinors M := by
        simp only [matrixMinors, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_product]
        exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, (row, col), rfl⟩
      rw [hdet_eval] at hne ⊢
      rcases hcs _ hmem with h0 | hpos | hneg
      · exact (hne (h0 y hy)).elim
      · exact (hpos x hx).ne'
      · exact (hneg x hx).ne
  have hrx : (M.map (MvPolynomial.eval x)).rank ≤ min r c :=
    le_min (by simpa using Matrix.rank_le_height _) (by simpa using Matrix.rank_le_width _)
  have hry : (M.map (MvPolynomial.eval y)).rank ≤ min r c :=
    le_min (by simpa using Matrix.rank_le_height _) (by simpa using Matrix.rank_le_width _)
  apply le_antisymm
  · exact (hle_iff _ hrx).mp le_rfl
  · exact (hle_iff _ hry).mpr le_rfl

/-- Degree-`d` truncation of a polynomial `P ∈ ℝ[x_0, ..., x_{n-1}][y]`. -/
noncomputable def truncPoly {n : ℕ} (P : Polynomial (MvPolynomial (Fin n) ℝ)) (d : ℕ) :
    Polynomial (MvPolynomial (Fin n) ℝ) :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (P.coeff i)

lemma specPoly_truncPoly {n : ℕ} (P : Polynomial (MvPolynomial (Fin n) ℝ))
    (x : Fin n → ℝ) (d : ℕ) (hd : (specPoly P x).natDegree ≤ d) :
    specPoly (truncPoly P d) x = specPoly P x := by
  ext i
  simp only [specPoly, truncPoly, Polynomial.coeff_map, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  by_cases hi : i < d + 1
  · simp [hi]
  · simp only [if_neg hi, map_zero]
    symm
    have h0 := Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt hd (Nat.lt_of_not_ge fun h => hi (Nat.lt_succ_of_le h)))
    simpa [specPoly, Polynomial.coeff_map] using h0

lemma sylvester_specPoly_eq_map {n : ℕ} (P Q : Polynomial (MvPolynomial (Fin n) ℝ))
    (d₁ d₂ : ℕ) (x : Fin n → ℝ)
    (h1 : (specPoly P x).natDegree ≤ d₁) (h2 : (specPoly Q x).natDegree ≤ d₂) :
    Polynomial.sylvester (specPoly P x) (specPoly Q x) d₁ d₂ =
      (Polynomial.sylvester (truncPoly P d₁) (truncPoly Q d₂) d₁ d₂).map (MvPolynomial.eval x) := by
  rw [← specPoly_truncPoly P x d₁ h1, ← specPoly_truncPoly Q x d₂ h2]
  ext i j
  simp only [Polynomial.sylvester, Matrix.map_apply, Matrix.of_apply, specPoly, Polynomial.coeff_map]
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j <;> simp <;> split_ifs <;> simp

lemma sylvester_specPolyC_rank_eq {n : ℕ} (P Q : Polynomial (MvPolynomial (Fin n) ℝ))
    (d₁ d₂ : ℕ) (x : Fin n → ℝ) :
    (Polynomial.sylvester (specPolyC P x) (specPolyC Q x) d₁ d₂).rank =
      (Polynomial.sylvester (specPoly P x) (specPoly Q x) d₁ d₂).rank := by
  have hmap : Polynomial.sylvester (specPolyC P x) (specPolyC Q x) d₁ d₂ =
      (Polynomial.sylvester (specPoly P x) (specPoly Q x) d₁ d₂).map (algebraMap ℝ ℂ) := by
    ext i j
    simp only [Polynomial.sylvester, specPolyC, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j <;> simp <;> split_ifs <;> simp
  have hle_iff (k : ℕ) :
      k ≤ (Polynomial.sylvester (specPolyC P x) (specPolyC Q x) d₁ d₂).rank ↔
        k ≤ (Polynomial.sylvester (specPoly P x) (specPoly Q x) d₁ d₂).rank := by
    rw [le_rank_iff_exists_det_ne_zero, le_rank_iff_exists_det_ne_zero, hmap]
    constructor
    · rintro ⟨row, col, hne⟩
      refine ⟨row, col, fun hz => hne ?_⟩
      have : (((Polynomial.sylvester (specPoly P x) (specPoly Q x) d₁ d₂).map
          (algebraMap ℝ ℂ)).submatrix row col) =
        (algebraMap ℝ ℂ).mapMatrix ((Polynomial.sylvester (specPoly P x) (specPoly Q x) d₁ d₂).submatrix row col) := by ext i j; rfl
      rw [this, ← RingHom.map_det, hz, map_zero]
    · rintro ⟨row, col, hne⟩
      refine ⟨row, col, ?_⟩
      have : (((Polynomial.sylvester (specPoly P x) (specPoly Q x) d₁ d₂).map
          (algebraMap ℝ ℂ)).submatrix row col) =
        (algebraMap ℝ ℂ).mapMatrix ((Polynomial.sylvester (specPoly P x) (specPoly Q x) d₁ d₂).submatrix row col) := by ext i j; rfl
      rw [this, ← RingHom.map_det]
      exact (algebraMap ℝ ℂ).injective.ne hne
  apply le_antisymm
  · exact (hle_iff _).mp le_rfl
  · exact (hle_iff _).mpr le_rfl

/-- Constant degree and constant `gcd` degree of complex specializations on a set `S`. -/
lemma gcd_deg_const_of_constSignOn_minors {n : ℕ}
    (P Q : Polynomial (MvPolynomial (Fin n) ℝ)) (d₁ d₂ : ℕ)
    {S : Set (Fin n → ℝ)}
    (hd₁ : ∀ x ∈ S, (specPoly P x).natDegree = d₁)
    (hd₂ : ∀ x ∈ S, (specPoly Q x).natDegree = d₂)
    (hne₁ : ∀ x ∈ S, specPoly P x ≠ 0)
    (hne₂ : ∀ x ∈ S, specPoly Q x ≠ 0)
    (hcs : ∀ M ∈ matrixMinors (Polynomial.sylvester (truncPoly P d₁) (truncPoly Q d₂) d₁ d₂),
      ConstSignOn M S)
    {x y : Fin n → ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    (EuclideanDomain.gcd (specPolyC P x) (specPolyC Q x)).natDegree =
      (EuclideanDomain.gcd (specPolyC P y) (specPolyC Q y)).natDegree := by
  have hinj : Function.Injective (algebraMap ℝ ℂ) := RingHom.injective _
  have hx1_d : (specPolyC P x).natDegree = d₁ :=
    (Polynomial.natDegree_map_eq_of_injective hinj _).trans (hd₁ x hx)
  have hx2_d : (specPolyC Q x).natDegree = d₂ :=
    (Polynomial.natDegree_map_eq_of_injective hinj _).trans (hd₂ x hx)
  have hy1_d : (specPolyC P y).natDegree = d₁ :=
    (Polynomial.natDegree_map_eq_of_injective hinj _).trans (hd₁ y hy)
  have hy2_d : (specPolyC Q y).natDegree = d₂ :=
    (Polynomial.natDegree_map_eq_of_injective hinj _).trans (hd₂ y hy)
  have hx1_ne : specPolyC P x ≠ 0 := by
    intro h0; exact hne₁ x hx (Polynomial.map_injective _ hinj (h0.trans (Polynomial.map_zero _).symm))
  have hx2_ne : specPolyC Q x ≠ 0 := by
    intro h0; exact hne₂ x hx (Polynomial.map_injective _ hinj (h0.trans (Polynomial.map_zero _).symm))
  have hy1_ne : specPolyC P y ≠ 0 := by
    intro h0; exact hne₁ y hy (Polynomial.map_injective _ hinj (h0.trans (Polynomial.map_zero _).symm))
  have hy2_ne : specPolyC Q y ≠ 0 := by
    intro h0; exact hne₂ y hy (Polynomial.map_injective _ hinj (h0.trans (Polynomial.map_zero _).symm))
  have hrx := sylvester_rank_add_gcd_deg (specPolyC P x) (specPolyC Q x) d₁ d₂ hx1_d hx2_d hx1_ne hx2_ne
  have hry := sylvester_rank_add_gcd_deg (specPolyC P y) (specPolyC Q y) d₁ d₂ hy1_d hy2_d hy1_ne hy2_ne
  rw [sylvester_specPolyC_rank_eq, sylvester_specPoly_eq_map P Q d₁ d₂ x (hd₁ x hx).le (hd₂ x hx).le] at hrx
  rw [sylvester_specPolyC_rank_eq, sylvester_specPoly_eq_map P Q d₁ d₂ y (hd₁ y hy).le (hd₂ y hy).le] at hry
  have hreq := rank_eq_of_constSignOn_minors _ hcs hx hy
  omega

/-! #### 5.2 Smooth Implicit Function Theorem for a single parameter + real variable -/

/-- Local `C¹` implicit function `ξ` solving `F (x, ξ x) = 0` near `(x₀, y₀)` when `∂_y F (x₀, y₀) ≠ 0`. -/
lemma exists_contDiff_implicit_real {dim : ℕ}
    {F : (Fin dim → ℝ) × ℝ → ℝ} {x₀ : Fin dim → ℝ} {y₀ : ℝ}
    (hF_cd : ContDiffAt ℝ 1 F (x₀, y₀))
    (hF_zero : F (x₀, y₀) = 0)
    (hFy_ne : fderiv ℝ F (x₀, y₀) (0, 1) ≠ 0) :
    ∃ (ε₁ ε₂ : ℝ) (ξ : (Fin dim → ℝ) → ℝ),
      0 < ε₁ ∧ 0 < ε₂ ∧
      ContDiffOn ℝ 1 ξ (Metric.ball x₀ ε₁) ∧
      ξ x₀ = y₀ ∧
      (∀ x ∈ Metric.ball x₀ ε₁, ξ x ∈ Metric.ball y₀ ε₂ ∧ F (x, ξ x) = 0) ∧
      (∀ x ∈ Metric.ball x₀ ε₁, ∀ y ∈ Metric.ball y₀ ε₂, F (x, y) = 0 → y = ξ x) := by
  let G : (Fin dim → ℝ) × ℝ → (Fin dim → ℝ) × ℝ := fun p => (p.1, F p)
  have hG_cd : ContDiffAt ℝ 1 G (x₀, y₀) := contDiffAt_fst.prodMk hF_cd
  have hF_fd : HasFDerivAt F (fderiv ℝ F (x₀, y₀)) (x₀, y₀) :=
    (hF_cd.differentiableAt (by norm_num)).hasFDerivAt
  let dF := fderiv ℝ F (x₀, y₀)
  let c : ℝ := dF (0, 1)
  have hc_ne : c ≠ 0 := hFy_ne
  let dG : (Fin dim → ℝ) × ℝ →L[ℝ] (Fin dim → ℝ) × ℝ :=
    (ContinuousLinearMap.fst ℝ (Fin dim → ℝ) ℝ).prod dF
  have hG_fd : HasFDerivAt G dG (x₀, y₀) := (hasFDerivAt_fst).prodMk hF_fd
  -- Build explicit inverse of dG: (u, v) ↦ (u, c⁻¹ * (v - dF (u, 0))).
  let dF_left : (Fin dim → ℝ) × ℝ →L[ℝ] ℝ :=
    dF.comp ((ContinuousLinearMap.inl ℝ (Fin dim → ℝ) ℝ).comp (ContinuousLinearMap.fst ℝ (Fin dim → ℝ) ℝ))
  let dGinv : (Fin dim → ℝ) × ℝ →L[ℝ] (Fin dim → ℝ) × ℝ :=
    (ContinuousLinearMap.fst ℝ (Fin dim → ℝ) ℝ).prod
      (c⁻¹ • (ContinuousLinearMap.snd ℝ (Fin dim → ℝ) ℝ - dF_left))
  have hdecomp (u : Fin dim → ℝ) (t : ℝ) : dF (u, t) = dF (u, 0) + t * c := by
    have : (u, t) = (u, 0) + t • ((0 : Fin dim → ℝ), (1 : ℝ)) := by ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  let eG : ((Fin dim → ℝ) × ℝ) ≃L[ℝ] ((Fin dim → ℝ) × ℝ) :=
    ContinuousLinearEquiv.equivOfInverse dG dGinv
      (fun p => by
        apply Prod.ext
        · rfl
        · change c⁻¹ * (dF p - dF (p.1, 0)) = p.2
          rw [show p = (p.1, p.2) from rfl, hdecomp p.1 p.2]
          rw [add_sub_cancel_left, mul_comm p.2 c, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul])
      (fun p => by
        apply Prod.ext
        · rfl
        · change dF (p.1, c⁻¹ * (p.2 - dF (p.1, 0))) = p.2
          rw [hdecomp p.1 _, mul_comm _ c, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul, add_sub_cancel])
  have hG_fd' : HasFDerivAt G (eG : ((Fin dim → ℝ) × ℝ) →L[ℝ] ((Fin dim → ℝ) × ℝ)) (x₀, y₀) :=
    hG_fd
  let φ := hG_cd.toOpenPartialHomeomorph G hG_fd' (by norm_num)
  have hsrc : (x₀, y₀) ∈ φ.source := hG_cd.mem_toOpenPartialHomeomorph_source hG_fd' (by norm_num)
  have htgt : (x₀, (0 : ℝ)) ∈ φ.target := by
    have := hG_cd.image_mem_toOpenPartialHomeomorph_target hG_fd' (by norm_num)
    simpa [G, hF_zero] using this
  have hinv_cd : ContDiffAt ℝ 1 φ.symm (x₀, 0) := by
    have := hG_cd.to_localInverse hG_fd' (by norm_num)
    have heq_f : hG_cd.localInverse hG_fd' (by norm_num) = φ.symm := rfl
    rw [heq_f] at this
    simpa [G, hF_zero] using this
  let ξ : (Fin dim → ℝ) → ℝ := fun x => (φ.symm (x, 0)).2
  have hξ_cd : ContDiffAt ℝ 1 ξ x₀ :=
    contDiffAt_snd.comp x₀ (hinv_cd.comp x₀ (contDiffAt_id.prodMk contDiffAt_const))
  have hsymm_0 : φ.symm (x₀, 0) = (x₀, y₀) := by
    have h1 : φ (x₀, y₀) = (x₀, 0) := by
      change G (x₀, y₀) = (x₀, 0); simp [G, hF_zero]
    rw [← h1, φ.left_inv hsrc]
  have hξ_0 : ξ x₀ = y₀ := congr_arg Prod.snd hsymm_0
  obtain ⟨δ₂, hδ₂_pos, hball_src⟩ := Metric.isOpen_iff.mp φ.open_source (x₀, y₀) hsrc
  obtain ⟨δ₁, hδ₁_pos, hball_tgt⟩ := Metric.isOpen_iff.mp φ.open_target (x₀, 0) htgt
  -- Shrink δ₁ so `ξ` is C¹ on `ball x₀ δ₁` and `(x, ξ x) ∈ ball (x₀, y₀) δ₂`.
  have hev_cd : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 1 ξ x :=
    (hξ_cd.eventually (by norm_num))
  have hev_src : ∀ᶠ x in 𝓝 x₀, (x, 0) ∈ φ.target ∧ φ.symm (x, 0) ∈ Metric.ball (x₀, y₀) δ₂ := by
    have hcont_at : ContinuousAt (fun x : Fin dim → ℝ => φ.symm (x, 0)) x₀ :=
      ContinuousAt.comp (g := φ.symm) (f := fun x : Fin dim → ℝ => (x, (0 : ℝ)))
        hinv_cd.continuousAt (continuous_id.prodMk continuous_const).continuousAt
    have hball_nhds : Metric.ball (x₀, y₀) δ₂ ∈ 𝓝 (φ.symm (x₀, 0)) := by
      rw [hsymm_0]; exact Metric.ball_mem_nhds (x₀, y₀) hδ₂_pos
    filter_upwards [Metric.ball_mem_nhds x₀ hδ₁_pos, hcont_at.eventually hball_nhds] with x hx1 hx2
    refine ⟨hball_tgt ?_, hx2⟩
    simpa [Metric.mem_ball, Prod.dist_eq] using hx1
  obtain ⟨ε₁, hε₁_pos, hε₁_spec⟩ := Metric.eventually_nhds_iff.mp (hev_cd.and hev_src)
  let ε₁' := min ε₁ δ₂
  refine ⟨ε₁', δ₂, ξ, lt_min hε₁_pos hδ₂_pos, hδ₂_pos, ?_, hξ_0, ?_, ?_⟩
  · intro x hx
    exact (hε₁_spec (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _))).1.contDiffWithinAt
  · intro x hx
    have hx' := hε₁_spec (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _))
    have hright : φ (φ.symm (x, 0)) = (x, 0) := φ.right_inv hx'.2.1
    have hG_eq : G (φ.symm (x, 0)) = (x, 0) := hright
    have hfst : (φ.symm (x, 0)).1 = x := congr_arg Prod.fst hG_eq
    have hsnd : F (φ.symm (x, 0)) = 0 := congr_arg Prod.snd hG_eq
    refine ⟨?_, ?_⟩
    · have hbd := Metric.mem_ball.mp hx'.2.2
      rw [Prod.dist_eq] at hbd
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (le_max_right _ _) hbd)
    · rwa [show (x, ξ x) = φ.symm (x, 0) from Prod.ext hfst.symm rfl]
  · intro x hx y hy hFy
    have hx' := hε₁_spec (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _))
    have hxy_src : (x, y) ∈ φ.source := by
      refine hball_src (Metric.mem_ball.mpr ?_)
      rw [Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _)) (Metric.mem_ball.mp hy)
    have hGxy : φ (x, y) = (x, 0) := Prod.ext rfl hFy
    have := φ.left_inv hxy_src
    rw [hGxy] at this
    exact (congr_arg Prod.snd this).symm

/-! #### 5.3 Delineability of a single polynomial and a finite family -/

lemma eval_specPoly_contDiffOn {n dim : ℕ}
    (P : Polynomial (MvPolynomial (Fin n) ℝ))
    {dom : Set (Fin dim → ℝ)} {param : (Fin dim → ℝ) → Fin n → ℝ}
    (hparam : ContDiffOn ℝ 1 param dom) :
    ContDiffOn ℝ 1 (fun p : (Fin dim → ℝ) × ℝ => (specPoly P (param p.1)).eval p.2)
      (dom ×ˢ Set.univ) := by
  have heq : (fun p : (Fin dim → ℝ) × ℝ => (specPoly P (param p.1)).eval p.2) =
      (fun p => ∑ i ∈ P.support, MvPolynomial.eval (param p.1) (P.coeff i) * p.2 ^ i) := by
    ext p
    rw [specPoly, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    symm
    refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))) fun i _ hi => ?_
    simp [Polynomial.notMem_support_iff.mp hi]
  rw [heq]
  refine ContDiffOn.sum fun i _ => ?_
  have hmv : ContDiff ℝ 1 (fun x : Fin n → ℝ => MvPolynomial.eval x (P.coeff i)) := by
    induction P.coeff i using MvPolynomial.induction_on with
    | C c => simp; exact contDiff_const
    | add a b ha hb => simp; exact ha.add hb
    | mul_X a j ha => simp; exact ha.mul (contDiff_apply ℝ ℝ j)
  exact (hmv.comp_contDiffOn (hparam.comp contDiffOn_fst (fun p hp => hp.1))).mul
    (contDiffOn_snd.pow i)

set_option maxHeartbeats 800000 in
/-- Local chart for single-polynomial delineability around a point `x₀ ∈ dom`. -/
private lemma exists_real_roots_smooth_local {n dim : ℕ}
    (P : Polynomial (MvPolynomial (Fin n) ℝ)) (d : ℕ)
    {dom : Set (Fin dim → ℝ)} (hopen : IsOpen dom)
    {param : (Fin dim → ℝ) → Fin n → ℝ} (hparam : ContDiffOn ℝ 1 param dom)
    (hdeg : ∀ x ∈ dom, (specPoly P (param x)).natDegree = d)
    (hlc : ∀ x ∈ dom, (specPoly P (param x)).coeff d ≠ 0)
    (hgd : ∀ x ∈ dom, ∀ y ∈ dom,
      (EuclideanDomain.gcd (specPolyC P (param x)) (specPolyC P (param x)).derivative).natDegree =
        (EuclideanDomain.gcd (specPolyC P (param y)) (specPolyC P (param y)).derivative).natDegree)
    (x₀ : Fin dim → ℝ) (hx₀ : x₀ ∈ dom) :
    let r₀ := ((specPoly P (param x₀)).roots.toFinset).card
    ∃ (U : Set (Fin dim → ℝ)) (ξ : Fin r₀ → (Fin dim → ℝ) → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ dom ∧
      (∀ j, ContDiffOn ℝ 1 (ξ j) U) ∧
      (∀ x ∈ U, StrictMono fun j => ξ j x) ∧
      (∀ x ∈ U, ∀ y : ℝ, (specPoly P (param x)).eval y = 0 ↔ ∃ j, y = ξ j x) := by
  classical
  have hreal_inj : Function.Injective (algebraMap ℝ ℂ) := RingHom.injective _
  have hspec_ne (x : Fin dim → ℝ) (hx : x ∈ dom) : specPoly P (param x) ≠ 0 := by
    intro h0; exact hlc x hx (by simp [h0])
  have hspecC_ne (x : Fin dim → ℝ) (hx : x ∈ dom) : specPolyC P (param x) ≠ 0 := by
    intro h0; exact hspec_ne x hx (Polynomial.map_injective _ hreal_inj (h0.trans (Polynomial.map_zero _).symm))
  have hspecC_deg (x : Fin dim → ℝ) (hx : x ∈ dom) : (specPolyC P (param x)).natDegree = d :=
    (Polynomial.natDegree_map_eq_of_injective hreal_inj _).trans (hdeg x hx)
  · intro r₀
    let p₀ := specPolyC P (param x₀)
    let Z : Finset ℂ := p₀.roots.toFinset
    have hp₀_ne : p₀ ≠ 0 := hspecC_ne x₀ hx₀
    have hp₀_deg : p₀.natDegree = d := hspecC_deg x₀ hx₀
    have hZ_card_const (x : Fin dim → ℝ) (hx : x ∈ dom) :
        (specPolyC P (param x)).roots.toFinset.card = Z.card := by
      have h1 := card_distinct_roots_add_gcd_deriv (hspecC_ne x hx)
      have h2 := card_distinct_roots_add_gcd_deriv hp₀_ne
      rw [hspecC_deg x hx] at h1
      rw [hp₀_deg] at h2
      have h3 := hgd x hx x₀ hx₀
      have hZ_eq : Z.card = p₀.roots.toFinset.card := rfl
      change p₀.roots.toFinset.card + (EuclideanDomain.gcd (specPolyC P (param x₀)) (specPolyC P (param x₀)).derivative).natDegree = d at h2
      omega
    -- Separate all distinct complex roots of `p₀` and separate non-real roots from `ℝ`.
    let mult (z : ℂ) : ℕ := p₀.rootMultiplicity z
    have hsep_ex : ∃ ε : ℝ, 0 < ε ∧
        (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → 2 * ε ≤ dist z₁ z₂) ∧
        (∀ z ∈ Z, z.im ≠ 0 → ε ≤ |z.im|) := by
      let dPairs : Finset ℝ :=
        (Z.offDiag).image (fun p => dist p.1 p.2 / 2) ∪
          (Z.filter (fun z => z.im ≠ 0)).image (fun z => |z.im|)
      by_cases hne : dPairs.Nonempty
      · refine ⟨dPairs.min' hne, ?_, ?_, ?_⟩
        · have hm := Finset.min'_mem dPairs hne
          rcases Finset.mem_union.mp hm with h1 | h2
          · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp h1
            rw [← hpe]
            exact half_pos (dist_pos.mpr (Finset.mem_offDiag.mp hp).2.2)
          · obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp h2
            rw [← hze]
            exact abs_pos.mpr (Finset.mem_filter.mp hz).2
        · intro z₁ hz₁ z₂ hz₂ hne'
          have hmem : dist z₁ z₂ / 2 ∈ dPairs :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(z₁, z₂),
              Finset.mem_offDiag.mpr ⟨hz₁, hz₂, hne'⟩, rfl⟩)
          have hle := Finset.min'_le dPairs _ hmem
          linarith
        · intro z hz him
          have hmem : |z.im| ∈ dPairs :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,
              Finset.mem_filter.mpr ⟨hz, him⟩, rfl⟩)
          exact Finset.min'_le dPairs _ hmem
      · refine ⟨1, one_pos, ?_, ?_⟩
        · intro z₁ hz₁ z₂ hz₂ hne'
          exact (hne ⟨dist z₁ z₂ / 2, Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨(z₁, z₂), Finset.mem_offDiag.mpr ⟨hz₁, hz₂, hne'⟩, rfl⟩)⟩).elim
        · intro z hz him
          exact (hne ⟨|z.im|, Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨z, Finset.mem_filter.mpr ⟨hz, him⟩, rfl⟩)⟩).elim
    obtain ⟨ε, hε_pos, hsep, him_sep⟩ := hsep_ex
    -- Helper: for any `δ ∈ (0, ε]`, near `x₀`, every `B(z, δ)` contains a root of `specPolyC P (param x)`.
    have hball_root (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ ε) :
        ∃ U : Set (Fin dim → ℝ), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ dom ∧
          ∀ x ∈ U, ∀ z ∈ Z, ∃ w ∈ Metric.ball z δ, (specPolyC P (param x)).eval w = 0 := by
      have hex_U (z : ℂ) (hz : z ∈ Z) :
          ∃ U : Set (Fin dim → ℝ), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ dom ∧
            ∀ x ∈ U, ∃ w ∈ Metric.ball z δ, (specPolyC P (param x)).eval w = 0 := by
        have hz_root : p₀.eval z = 0 := (Polynomial.mem_roots hp₀_ne).mp (Multiset.mem_toFinset.mp hz)
        have hsph : ∀ w, dist w z = δ → p₀.eval w ≠ 0 := by
          intro w hw hwr
          have hwZ : w ∈ Z := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp₀_ne).mpr hwr)
          have hne_wz : w ≠ z := by intro heq; rw [heq, dist_self] at hw; linarith
          have := hsep w hwZ z hz hne_wz
          linarith
        obtain ⟨η, hη_pos, hclose⟩ := exists_root_in_ball_of_close hδ_pos hz_root hsph
        have hcont_c (i : ℕ) : ContinuousAt (fun x => (specPolyC P (param x)).coeff i) x₀ := by
          have hcR : ContinuousAt (fun x => MvPolynomial.eval (param x) (P.coeff i)) x₀ :=
            (MvPolynomial.continuous_eval (P.coeff i)).continuousAt.comp
              (hparam.continuousOn.continuousAt (hopen.mem_nhds hx₀))
          have hC : ContinuousAt (fun x => Complex.ofReal (MvPolynomial.eval (param x) (P.coeff i))) x₀ :=
            Complex.continuous_ofReal.continuousAt.comp hcR
          simpa [specPolyC, specPoly, Polynomial.coeff_map] using hC
        let R_ball : ℝ := max 1 (‖z‖ + δ)
        have hsum_tend : ∀ᶠ x in 𝓝 x₀,
            ∑ i ∈ Finset.range (d + 1), ‖(specPolyC P (param x)).coeff i - p₀.coeff i‖ * R_ball ^ i < η := by
          have hcont_sum : ContinuousAt
              (fun x => ∑ i ∈ Finset.range (d + 1), ‖(specPolyC P (param x)).coeff i - p₀.coeff i‖ * R_ball ^ i) x₀ :=
            tendsto_finsetSum _ fun i _ =>
              (((hcont_c i).sub continuousAt_const).norm).mul continuousAt_const
          have h0 : ∑ i ∈ Finset.range (d + 1), ‖(specPolyC P (param x₀)).coeff i - p₀.coeff i‖ * R_ball ^ i = 0 := by
            simp [p₀]
          have hmem : Set.Iio η ∈ 𝓝 (∑ i ∈ Finset.range (d + 1), ‖(specPolyC P (param x₀)).coeff i - p₀.coeff i‖ * R_ball ^ i) := by
            rw [h0]; exact Iio_mem_nhds hη_pos
          exact hcont_sum.eventually hmem
        have hmem_nhds : ∀ᶠ x in 𝓝 x₀, x ∈ dom ∧
            ∑ i ∈ Finset.range (d + 1), ‖(specPolyC P (param x)).coeff i - p₀.coeff i‖ * R_ball ^ i < η :=
          Filter.Eventually.and (hopen.mem_nhds hx₀) hsum_tend
        obtain ⟨U, hU_sub, hU_open, hx₀_U⟩ := mem_nhds_iff.mp hmem_nhds
        refine ⟨U, hU_open, hx₀_U, fun x hx => (hU_sub hx).1, fun x hx => ?_⟩
        refine hclose (specPolyC P (param x)) fun w hw => ?_
        have hwnorm : ‖w‖ ≤ R_ball := by
          calc ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
            _ ≤ δ + ‖z‖ := by gcongr; simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw
            _ ≤ R_ball := by rw [add_comm]; exact le_max_right _ _
        have hdiff : (specPolyC P (param x)).eval w - p₀.eval w =
            ∑ i ∈ Finset.range (d + 1), ((specPolyC P (param x)).coeff i - p₀.coeff i) * w ^ i := by
          rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
            hspecC_deg x (hU_sub hx).1, hp₀_deg, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        calc ‖(specPolyC P (param x)).eval w - p₀.eval w‖
            ≤ ∑ i ∈ Finset.range (d + 1), ‖((specPolyC P (param x)).coeff i - p₀.coeff i) * w ^ i‖ := by
              rw [hdiff]; exact norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range (d + 1), ‖(specPolyC P (param x)).coeff i - p₀.coeff i‖ * R_ball ^ i := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [norm_mul, norm_pow]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwnorm i) (norm_nonneg _)
          _ < η := (hU_sub hx).2
      by_cases hZne : Z.Nonempty
      · choose U_z hUz_open hUz_x₀ _ hUz_root using fun z : Z => hex_U z.1 z.2
        refine ⟨dom ∩ ⋂ z : Z, U_z z, hopen.inter (isOpen_iInter_of_finite hUz_open),
          ⟨hx₀, Set.mem_iInter.mpr hUz_x₀⟩, Set.inter_subset_left,
          fun x hx z hz => hUz_root ⟨z, hz⟩ x (Set.mem_iInter.mp hx.2 ⟨z, hz⟩)⟩
      · refine ⟨dom, hopen, hx₀, le_rfl, fun _ _ z hz => (hZne ⟨z, hz⟩).elim⟩
    -- Obtain `U₀` for `δ = ε`, giving unique root `w_z(x) ∈ B(z, ε)` for each `z ∈ Z`.
    obtain ⟨U₀, hU₀_open, hx₀_U₀, hU₀_sub, hU₀_root⟩ := hball_root ε hε_pos le_rfl
    have huniq_ball (x : Fin dim → ℝ) (hx : x ∈ U₀) :
        (∀ z ∈ Z, ∃! w, w ∈ Metric.ball z ε ∧ (specPolyC P (param x)).eval w = 0) ∧
        (∀ w : ℂ, (specPolyC P (param x)).eval w = 0 → ∃ z ∈ Z, w ∈ Metric.ball z ε) := by
      let W : Finset ℂ := (specPolyC P (param x)).roots.toFinset
      have hdisj : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → Disjoint (Metric.ball z₁ ε) (Metric.ball z₂ ε) := by
        intro z₁ hz₁ z₂ hz₂ hne'
        refine Set.disjoint_left.mpr fun w hw1 hw2 => ?_
        have h1 := Metric.mem_ball.mp hw1
        have h2 := Metric.mem_ball.mp hw2
        have h3 := dist_triangle z₁ w z₂
        rw [dist_comm z₁ w] at h3
        have := hsep z₁ hz₁ z₂ hz₂ hne'
        linarith
      have hcard_ge (z : ℂ) (hz : z ∈ Z) : 1 ≤ (W.filter (· ∈ Metric.ball z ε)).card := by
        obtain ⟨w, hwB, hwr⟩ := hU₀_root x hx z hz
        exact Finset.one_le_card.mpr ⟨w, Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hspecC_ne x (hU₀_sub hx))).mpr hwr), hwB⟩⟩
      have hpw_disj : Set.PairwiseDisjoint (Z : Set ℂ) (fun z => W.filter (· ∈ Metric.ball z ε)) := by
        intro z₁ hz₁ z₂ hz₂ hne'
        refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
        exact Set.disjoint_left.mp (hdisj z₁ hz₁ z₂ hz₂ hne')
          (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2
      have hsub_W : Z.biUnion (fun z => W.filter (· ∈ Metric.ball z ε)) ⊆ W := by
        intro w hw
        obtain ⟨z, _, hwz⟩ := Finset.mem_biUnion.mp hw
        exact (Finset.mem_filter.mp hwz).1
      have hsum_le : ∑ z ∈ Z, (W.filter (· ∈ Metric.ball z ε)).card ≤ W.card := by
        rw [← Finset.card_biUnion hpw_disj]
        exact Finset.card_le_card hsub_W
      have hW_card : W.card = Z.card := hZ_card_const x (hU₀_sub hx)
      have hcard_eq (z : ℂ) (hz : z ∈ Z) : (W.filter (· ∈ Metric.ball z ε)).card = 1 := by
        by_contra hne1
        have hge2 : 2 ≤ (W.filter (· ∈ Metric.ball z ε)).card := by have := hcard_ge z hz; omega
        have hrest : ∑ z' ∈ Z.erase z, 1 ≤ ∑ z' ∈ Z.erase z, (W.filter (· ∈ Metric.ball z' ε)).card :=
          Finset.sum_le_sum fun z' hz' => hcard_ge z' (Finset.mem_of_mem_erase hz')
        have hsplit := Finset.add_sum_erase Z (fun z' => (W.filter (· ∈ Metric.ball z' ε)).card) hz
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hz] at hrest
        have hZpos : 1 ≤ Z.card := Finset.one_le_card.mpr ⟨z, hz⟩
        omega
      have hbi_eq : Z.biUnion (fun z => W.filter (· ∈ Metric.ball z ε)) = W := by
        apply Finset.eq_of_subset_of_card_le hsub_W
        rw [Finset.card_biUnion hpw_disj, Finset.sum_congr rfl (fun z hz => hcard_eq z hz),
          Finset.sum_const, smul_eq_mul, mul_one, hW_card]
      constructor
      · intro z hz
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (hcard_eq z hz)
        have hwm : w ∈ W.filter (· ∈ Metric.ball z ε) := by rw [hw_eq]; exact Finset.mem_singleton_self w
        refine ⟨w, ⟨(Finset.mem_filter.mp hwm).2,
          (Polynomial.mem_roots (hspecC_ne x (hU₀_sub hx))).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hwm).1)⟩, ?_⟩
        intro w' ⟨hw'B, hw'r⟩
        have hw'm : w' ∈ W.filter (· ∈ Metric.ball z ε) := Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hspecC_ne x (hU₀_sub hx))).mpr hw'r), hw'B⟩
        rw [hw_eq] at hw'm; exact Finset.mem_singleton.mp hw'm
      · intro w hwr
        have hwW : w ∈ W := Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots (hspecC_ne x (hU₀_sub hx))).mpr hwr)
        rw [← hbi_eq] at hwW
        obtain ⟨z, hz, hwz⟩ := Finset.mem_biUnion.mp hwW
        exact ⟨z, hz, (Finset.mem_filter.mp hwz).2⟩
    -- Shrink `U₀` to `U₁` where the `mult z`-th derivative does NOT vanish inside a smaller ball `B(z, δ₀)`!
    have hmult_nbhd (z : ℂ) (hz : z ∈ Z) :
        ∃ (δ : ℝ) (U : Set (Fin dim → ℝ)), 0 < δ ∧ δ ≤ ε ∧ IsOpen U ∧ x₀ ∈ U ∧ U ⊆ U₀ ∧
          ∀ x ∈ U, ∀ w ∈ Metric.ball z δ,
            (Polynomial.derivative^[mult z] (specPolyC P (param x))).eval w ≠ 0 := by
      let k := mult z
      have hnz : (Polynomial.derivative^[k] p₀).eval z ≠ 0 :=
        ((rootMultiplicity_eq_iff_deriv hp₀_ne (r := z) (k := k)).mp rfl).2
      have hcont_d : ContinuousAt
          (fun p : (Fin dim → ℝ) × ℂ => (Polynomial.derivative^[k] (specPolyC P (param p.1))).eval p.2)
          (x₀, z) := by
        have heq : (fun p : (Fin dim → ℝ) × ℂ => (Polynomial.derivative^[k] (specPolyC P (param p.1))).eval p.2) =
            (fun p => ∑ i ∈ Finset.range ((Polynomial.derivative^[k] P).natDegree + 1),
              Complex.ofReal (MvPolynomial.eval (param p.1) ((Polynomial.derivative^[k] P).coeff i)) * p.2 ^ i) := by
          ext p
          rw [iterate_deriv_specPolyC, specPolyC, specPoly, Polynomial.eval_map,
            Polynomial.eval₂_eq_sum_range]
          have hle : ((Polynomial.derivative^[k] P).map (MvPolynomial.eval (param p.1))).natDegree ≤
              (Polynomial.derivative^[k] P).natDegree := Polynomial.natDegree_map_le
          have hcg : ∑ i ∈ Finset.range (((Polynomial.derivative^[k] P).map (MvPolynomial.eval (param p.1))).natDegree + 1),
              (algebraMap ℝ ℂ) (((Polynomial.derivative^[k] P).map (MvPolynomial.eval (param p.1))).coeff i) * p.2 ^ i =
            ∑ i ∈ Finset.range (((Polynomial.derivative^[k] P).map (MvPolynomial.eval (param p.1))).natDegree + 1),
              Complex.ofReal (MvPolynomial.eval (param p.1) ((Polynomial.derivative^[k] P).coeff i)) * p.2 ^ i :=
            Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_map]; rfl
          rw [hcg]
          refine Finset.sum_subset (f := fun i =>
              Complex.ofReal (MvPolynomial.eval (param p.1) ((Polynomial.derivative^[k] P).coeff i)) * p.2 ^ i)
            (Finset.range_mono (Nat.succ_le_succ hle)) fun i _ hi => ?_
          have hlt : ((Polynomial.derivative^[k] P).map (MvPolynomial.eval (param p.1))).natDegree < i := by
            simp only [Finset.mem_range] at hi; omega
          have hc0 : ((Polynomial.derivative^[k] P).map (MvPolynomial.eval (param p.1))).coeff i = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt hlt
          rw [Polynomial.coeff_map] at hc0
          rw [hc0, Complex.ofReal_zero, zero_mul]
        rw [heq]
        refine tendsto_finsetSum _ fun i _ => ?_
        have hc : ContinuousAt (fun x : Fin dim → ℝ =>
            MvPolynomial.eval (param x) ((Polynomial.derivative^[k] P).coeff i)) x₀ :=
          (MvPolynomial.continuous_eval _).continuousAt.comp
            (hparam.continuousOn.continuousAt (hopen.mem_nhds hx₀))
        have hCc : ContinuousAt (fun p : (Fin dim → ℝ) × ℂ =>
            Complex.ofReal (MvPolynomial.eval (param p.1) ((Polynomial.derivative^[k] P).coeff i))) (x₀, z) :=
          ContinuousAt.comp (g := Complex.ofReal) Complex.continuous_ofReal.continuousAt
            (ContinuousAt.comp (g := fun x : Fin dim → ℝ => MvPolynomial.eval (param x) ((Polynomial.derivative^[k] P).coeff i))
              (f := Prod.fst) hc continuousAt_fst)
        exact hCc.mul (continuousAt_snd.pow i)
      have hev : ∀ᶠ p : (Fin dim → ℝ) × ℂ in 𝓝 (x₀, z),
          p.1 ∈ U₀ ∧ (Polynomial.derivative^[k] (specPolyC P (param p.1))).eval p.2 ≠ 0 := by
        have h1 : ∀ᶠ p : (Fin dim → ℝ) × ℂ in 𝓝 (x₀, z), p.1 ∈ U₀ :=
          continuousAt_fst.eventually (hU₀_open.mem_nhds hx₀_U₀)
        have h2 : ∀ᶠ p : (Fin dim → ℝ) × ℂ in 𝓝 (x₀, z),
            (Polynomial.derivative^[k] (specPolyC P (param p.1))).eval p.2 ≠ 0 :=
          hcont_d.eventually (isOpen_ne.mem_nhds hnz)
        exact h1.and h2
      obtain ⟨r, hr_pos, hr_spec⟩ := Metric.eventually_nhds_iff.mp hev
      let δ := min r ε
      refine ⟨δ, Metric.ball x₀ δ ∩ U₀, lt_min hr_pos hε_pos, min_le_right _ _,
        Metric.isOpen_ball.inter hU₀_open, ⟨Metric.mem_ball_self (lt_min hr_pos hε_pos), hx₀_U₀⟩,
        Set.inter_subset_right, fun x hx w hw => ?_⟩
      have hd : dist (x, w) (x₀, z) < r := by
        rw [Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hx.1) (min_le_left _ _))
          (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _))
      exact (hr_spec hd).2
    choose δ_z U_z hδz_pos hδz_le hUz_open hUz_x₀ hUz_sub hUz_nz using fun z : Z => hmult_nbhd z.1 z.2
    -- Shrink further so every `B(z, δ_z)` contains a root!
    have hU_all : ∃ U₁ : Set (Fin dim → ℝ), IsOpen U₁ ∧ x₀ ∈ U₁ ∧ U₁ ⊆ U₀ ∧
        ∀ x ∈ U₁, ∀ z ∈ Z, ∃ w ∈ Metric.ball z ε,
          (specPolyC P (param x)).eval w = 0 ∧
          (specPolyC P (param x)).rootMultiplicity w = mult z := by
      by_cases hZne : Z.Nonempty
      · let δ₀ : ℝ := (Z.attach.image fun z => δ_z z).min' (Finset.image_nonempty.mpr (by
          obtain ⟨z, hz⟩ := hZne; exact ⟨⟨z, hz⟩, Finset.mem_attach _ _⟩))
        have hδ₀_pos : 0 < δ₀ := by
          have hm : δ₀ ∈ Z.attach.image (fun z => δ_z z) := Finset.min'_mem _ _
          obtain ⟨z, _, hze⟩ := Finset.mem_image.mp hm
          rw [← hze]; exact hδz_pos z
        have hδ₀_le (z : Z) : δ₀ ≤ δ_z z :=
          Finset.min'_le _ _ (Finset.mem_image.mpr ⟨z, Finset.mem_attach _ _, rfl⟩)
        obtain ⟨U_r, hUr_open, hUr_x₀, _, hUr_root⟩ :=
          hball_root δ₀ hδ₀_pos (by
            obtain ⟨z, hz⟩ := hZne
            exact (hδ₀_le ⟨z, hz⟩).trans (hδz_le ⟨z, hz⟩))
        let U₁ := U_r ∩ ⋂ z : Z, U_z z
        refine ⟨U₁, hUr_open.inter (isOpen_iInter_of_finite hUz_open),
          ⟨hUr_x₀, Set.mem_iInter.mpr hUz_x₀⟩,
          fun x hx => by
            obtain ⟨z, hz⟩ := hZne
            exact hUz_sub ⟨z, hz⟩ (Set.mem_iInter.mp hx.2 ⟨z, hz⟩),
          fun x hx => ?_⟩
        have hxU₀ : x ∈ U₀ := by
          obtain ⟨z, hz⟩ := hZne
          exact hUz_sub ⟨z, hz⟩ (Set.mem_iInter.mp hx.2 ⟨z, hz⟩)
        have hle_m (z : Z) : ∃ w ∈ Metric.ball z.1 δ₀,
            (specPolyC P (param x)).eval w = 0 ∧
            (specPolyC P (param x)).rootMultiplicity w ≤ mult z.1 := by
          obtain ⟨w, hwδ, hwr⟩ := hUr_root x hx.1 z.1 z.2
          have hnz := hUz_nz z x (Set.mem_iInter.mp hx.2 z) w
            (Metric.ball_subset_ball (hδ₀_le z) hwδ)
          refine ⟨w, hwδ, hwr, ?_⟩
          by_contra! hgt
          have hch := ((rootMultiplicity_eq_iff_deriv (hspecC_ne x (hU₀_sub hxU₀))
            (r := w) (k := (specPolyC P (param x)).rootMultiplicity w)).mp rfl).1
          exact hnz (hch (mult z.1) hgt)
        choose w_z hw_mem hw_root hw_le using hle_m
        have hsum_mult : ∑ z : Z, (specPolyC P (param x)).rootMultiplicity (w_z z) = d := by
          let W := (specPolyC P (param x)).roots.toFinset
          have hinj : Function.Injective w_z := by
            intro z₁ z₂ heq
            by_contra hne
            have h1 : dist (w_z z₁) z₁.1 < δ₀ := Metric.mem_ball.mp (hw_mem z₁)
            have h2 : dist (w_z z₂) z₂.1 < δ₀ := Metric.mem_ball.mp (hw_mem z₂)
            have h3 := dist_triangle z₁.1 (w_z z₁) z₂.1
            rw [dist_comm z₁.1 (w_z z₁), heq] at h3
            have h4 := hsep z₁.1 z₁.2 z₂.1 z₂.2 (fun h => hne (Subtype.ext h))
            have h5 : δ₀ ≤ ε := (hδ₀_le z₁).trans (hδz_le z₁)
            have h2' : dist (w_z z₂) z₂.1 < δ₀ := h2
            rw [heq] at h1
            linarith
          have himg_eq : Finset.univ.image w_z = W := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro w hw
              obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hw
              exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hspecC_ne x (hU₀_sub hxU₀))).mpr (hw_root z))
            · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe,
                hZ_card_const x (hU₀_sub hxU₀)]
          calc ∑ z : Z, (specPolyC P (param x)).rootMultiplicity (w_z z)
              = ∑ w ∈ Finset.univ.image w_z, (specPolyC P (param x)).rootMultiplicity w := by
                rw [Finset.sum_image (fun a _ b _ h => hinj h)]
            _ = ∑ w ∈ W, (specPolyC P (param x)).roots.count w := by
                rw [himg_eq]
                exact Finset.sum_congr rfl fun w _ => (Polynomial.count_roots _).symm
            _ = (specPolyC P (param x)).roots.card := multiset_sum_count_toFinset _
            _ = d := (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)).trans
                (hspecC_deg x (hU₀_sub hxU₀))
        have hsum_k : ∑ z : Z, mult z.1 = d := by
          calc ∑ z : Z, mult z.1
              = ∑ z ∈ Z, p₀.roots.count z := by
                rw [Finset.sum_coe_sort]
                exact Finset.sum_congr rfl fun z _ => (Polynomial.count_roots p₀).symm
            _ = p₀.roots.card := multiset_sum_count_toFinset _
            _ = d := (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)).trans hp₀_deg
        have heq_m (z : Z) : (specPolyC P (param x)).rootMultiplicity (w_z z) = mult z.1 := by
          by_contra hne
          have hlt : (specPolyC P (param x)).rootMultiplicity (w_z z) < mult z.1 :=
            lt_of_le_of_ne (hw_le z) hne
          have hsum_lt := Finset.sum_lt_sum (fun z' _ => hw_le z') ⟨z, Finset.mem_univ z, hlt⟩
          omega
        intro z hz
        exact ⟨w_z ⟨z, hz⟩,
          Metric.ball_subset_ball ((hδ₀_le ⟨z, hz⟩).trans (hδz_le ⟨z, hz⟩)) (hw_mem ⟨z, hz⟩),
          hw_root ⟨z, hz⟩, heq_m ⟨z, hz⟩⟩
      · refine ⟨U₀, hU₀_open, hx₀_U₀, le_rfl, fun _ _ z hz => (hZne ⟨z, hz⟩).elim⟩
    obtain ⟨U₁, hU₁_open, hx₀_U₁, hU₁_sub, hU₁_mult⟩ := hU_all
    -- Build the sorted real roots of `specPoly P (param x₀)` and apply `exists_contDiff_implicit_real` to each!
    let R₀ : Finset ℝ := (specPoly P (param x₀)).roots.toFinset
    have hR₀_card : R₀.card = r₀ := rfl
    let eR₀ : Fin r₀ ≃o R₀ := R₀.orderIsoOfFin hR₀_card
    have heR₀_memZ (j : Fin r₀) : ((eR₀ j).1 : ℂ) ∈ Z := by
      have hr := (Polynomial.mem_roots (hspec_ne x₀ hx₀)).mp (Multiset.mem_toFinset.mp (eR₀ j).2)
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp₀_ne).mpr ?_)
      change (specPolyC P (param x₀)).eval ((eR₀ j).1 : ℂ) = 0
      rw [eval_specPolyC_ofReal, hr.eq_zero, Complex.ofReal_zero]
    have hZ_real (z : ℂ) (hz : z ∈ Z) (him : z.im = 0) : z.re ∈ R₀ := by
      have hzeq : z = (z.re : ℂ) := Complex.ext rfl him
      have hr := (Polynomial.mem_roots hp₀_ne).mp (Multiset.mem_toFinset.mp hz)
      change p₀.eval z = 0 at hr
      rw [hzeq, eval_specPolyC_ofReal] at hr
      exact Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (hspec_ne x₀ hx₀)).mpr (Complex.ofReal_eq_zero.mp hr))
    have hchart (j : Fin r₀) :
        ∃ (V : Set (Fin dim → ℝ)) (ξ : (Fin dim → ℝ) → ℝ),
          IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U₁ ∧
          ContDiffOn ℝ 1 ξ V ∧
          ξ x₀ = (eR₀ j).1 ∧
          (∀ x ∈ V, |ξ x - (eR₀ j).1| < ε ∧ (specPoly P (param x)).eval (ξ x) = 0) := by
      let y₀ : ℝ := (eR₀ j).1
      let z₀ : ℂ := (y₀ : ℂ)
      have hz₀ : z₀ ∈ Z := heR₀_memZ j
      let k := mult z₀
      have hk_pos : 1 ≤ k := (Polynomial.rootMultiplicity_pos hp₀_ne).mpr
        ((Polynomial.mem_roots hp₀_ne).mp (Multiset.mem_toFinset.mp hz₀))
      let Qk := Polynomial.derivative^[k - 1] P
      let F : (Fin dim → ℝ) × ℝ → ℝ := fun p => (specPoly Qk (param p.1)).eval p.2
      have hF_cd : ContDiffAt ℝ 1 F (x₀, y₀) :=
        (eval_specPoly_contDiffOn Qk hparam).contDiffAt
          ((hopen.prod isOpen_univ).mem_nhds ⟨hx₀, Set.mem_univ _⟩)
      have hF_zero : F (x₀, y₀) = 0 := by
        have hch := ((rootMultiplicity_eq_iff_deriv hp₀_ne (r := z₀) (k := k)).mp rfl).1
        have h1 := hch (k - 1) (by omega)
        rw [iterate_deriv_specPolyC, eval_specPolyC_ofReal, Complex.ofReal_eq_zero] at h1
        exact h1
      have hFy_ne : fderiv ℝ F (x₀, y₀) (0, 1) ≠ 0 := by
        have hhd : HasDerivAt (fun y : ℝ => F (x₀, y))
            ((Polynomial.derivative (specPoly Qk (param x₀))).eval y₀) y₀ :=
          (specPoly Qk (param x₀)).hasDerivAt y₀
        have hcomp : HasDerivAt (fun y : ℝ => F (x₀, y)) (fderiv ℝ F (x₀, y₀) (0, 1)) y₀ := by
          have hpair : HasDerivAt (fun y : ℝ => (x₀, y)) ((0 : Fin dim → ℝ), (1 : ℝ)) y₀ :=
            (hasDerivAt_const y₀ x₀).prodMk (hasDerivAt_id y₀)
          exact (hF_cd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt y₀ hpair
        rw [hcomp.unique hhd]
        have hiter : Polynomial.derivative (specPoly Qk (param x₀)) =
            specPoly (Polynomial.derivative^[k] P) (param x₀) := by
          have h1 : specPoly Qk (param x₀) = Polynomial.derivative^[k - 1] (specPoly P (param x₀)) :=
            (iterate_deriv_specPoly P (param x₀) (k - 1)).symm
          rw [h1, ← Function.iterate_succ_apply' Polynomial.derivative (k - 1),
            show (k - 1).succ = k by omega, iterate_deriv_specPoly]
        rw [hiter]
        have hnz := ((rootMultiplicity_eq_iff_deriv hp₀_ne (r := z₀) (k := k)).mp rfl).2
        rw [iterate_deriv_specPolyC, eval_specPolyC_ofReal] at hnz
        intro hz; exact hnz (by simp [hz])
      obtain ⟨ε₁, ε₂, ξ, hε₁, hε₂, hξ_cd, hξ_0, hξ_sol, hξ_uniq⟩ :=
        exists_contDiff_implicit_real hF_cd hF_zero hFy_ne
      -- Shrink ball around `x₀` inside `U₁` so the unique root `w ∈ B(z₀, min ε ε₂)` is real and solves `F = 0`!
      let δ := min ε ε₂
      obtain ⟨Ur, hUr_open, hUr_x₀, _, hUr_root⟩ :=
        hball_root δ (lt_min hε_pos hε₂) (min_le_left _ _)
      let V := Metric.ball x₀ ε₁ ∩ U₁ ∩ Ur
      refine ⟨V, ξ, (Metric.isOpen_ball.inter hU₁_open).inter hUr_open,
        ⟨⟨Metric.mem_ball_self hε₁, hx₀_U₁⟩, hUr_x₀⟩,
        fun x hx => hx.1.2,
        hξ_cd.mono (fun x hx => hx.1.1),
        hξ_0, fun x hx => ?_⟩
      obtain ⟨w, hwδ, hwr, hwm⟩ : ∃ w ∈ Metric.ball z₀ δ,
          (specPolyC P (param x)).eval w = 0 ∧
          (specPolyC P (param x)).rootMultiplicity w = k := by
        obtain ⟨w, hwδ, hwr⟩ := hUr_root x hx.2 z₀ hz₀
        obtain ⟨w', hw'ε, hw'r, hw'm⟩ := hU₁_mult x hx.1.2 z₀ hz₀
        have hu := (huniq_ball x (hU₁_sub hx.1.2)).1 z₀ hz₀
        have hweq : w = w' := hu.unique ⟨Metric.ball_subset_ball (min_le_left _ _) hwδ, hwr⟩ ⟨hw'ε, hw'r⟩
        exact ⟨w, hwδ, hwr, hweq ▸ hw'm⟩
      -- `w` is real because `conj w` is also a root in `B(z₀, ε)`.
      have hw_real : w = (w.re : ℂ) := by
        have hconj_r : (specPolyC P (param x)).eval (starRingEnd ℂ w) = 0 := by
          have hconj_eval : (specPolyC P (param x)).eval (starRingEnd ℂ w) =
              starRingEnd ℂ ((specPolyC P (param x)).eval w) := by
            rw [specPolyC, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
              Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum]
            refine Finset.sum_congr rfl fun i _ => by simp
          rw [hconj_eval, hwr, map_zero]
        have hconj_in : starRingEnd ℂ w ∈ Metric.ball z₀ ε := by
          have hdist : dist (starRingEnd ℂ w) z₀ = dist w z₀ := by
            have hzconj : starRingEnd ℂ z₀ = z₀ := Complex.conj_ofReal y₀
            calc dist (starRingEnd ℂ w) z₀
                = dist (starRingEnd ℂ w) (starRingEnd ℂ z₀) := by rw [hzconj]
              _ = dist w z₀ := by rw [dist_eq_norm, dist_eq_norm, ← map_sub, Complex.norm_conj]
          rw [Metric.mem_ball, hdist]
          exact lt_of_lt_of_le (Metric.mem_ball.mp hwδ) (min_le_left _ _)
        have hweq := ((huniq_ball x (hU₁_sub hx.1.2)).1 z₀ hz₀).unique
          ⟨hconj_in, hconj_r⟩ ⟨Metric.ball_subset_ball (min_le_left _ _) hwδ, hwr⟩
        exact (Complex.conj_eq_iff_re.mp hweq).symm
      -- `w.re` solves `F (x, w.re) = 0` and lies in `ball y₀ ε₂`, so `w.re = ξ x`!
      have hre_dist : dist w.re y₀ < δ := by
        have h1 : dist w z₀ < δ := Metric.mem_ball.mp hwδ
        rw [hw_real] at h1
        change dist (Complex.ofReal w.re) (Complex.ofReal y₀) < δ at h1
        rwa [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq] at h1
      have hF_wre : F (x, w.re) = 0 := by
        have hch := ((rootMultiplicity_eq_iff_deriv (hspecC_ne x (hU₀_sub (hU₁_sub hx.1.2)))
          (r := w) (k := k)).mp hwm).1
        have h1 := hch (k - 1) (by omega)
        rw [hw_real, iterate_deriv_specPolyC, eval_specPolyC_ofReal, Complex.ofReal_eq_zero] at h1
        exact h1
      have hξ_eq : w.re = ξ x := hξ_uniq x hx.1.1 w.re
        (Metric.mem_ball.mpr (lt_of_lt_of_le hre_dist (min_le_right _ _))) hF_wre
      refine ⟨?_, ?_⟩
      · rw [← hξ_eq, ← Real.dist_eq]; exact lt_of_lt_of_le hre_dist (min_le_left _ _)
      · rw [← hξ_eq]
        rw [hw_real, eval_specPolyC_ofReal, Complex.ofReal_eq_zero] at hwr
        exact hwr
    choose V_j ξ_j hVj_open hVj_x₀ hVj_sub hξj_cd hξj_0 hξj_sol using hchart
    let U := U₁ ∩ ⋂ j : Fin r₀, V_j j
    refine ⟨U, ξ_j, hU₁_open.inter (isOpen_iInter_of_finite hVj_open),
      ⟨hx₀_U₁, Set.mem_iInter.mpr hVj_x₀⟩,
      fun x hx => hU₀_sub (hU₁_sub hx.1),
      fun j => (hξj_cd j).mono (fun x hx => Set.mem_iInter.mp hx.2 j),
      ?_, ?_⟩
    · intro x hx j₁ j₂ hj
      have h1 := (hξj_sol j₁ x (Set.mem_iInter.mp hx.2 j₁)).1
      have h2 := (hξj_sol j₂ x (Set.mem_iInter.mp hx.2 j₂)).1
      have hlt : (eR₀ j₁).1 < (eR₀ j₂).1 := eR₀.strictMono hj
      have hsep12 : 2 * ε ≤ (eR₀ j₂).1 - (eR₀ j₁).1 := by
        have h := hsep _ (heR₀_memZ j₁) _ (heR₀_memZ j₂) (fun heq => by
          have := Complex.ofReal_injective heq; linarith)
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (by linarith)] at h
        linarith
      linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1]
    · intro x hx y
      constructor
      · intro hy
        have hyC : (specPolyC P (param x)).eval (y : ℂ) = 0 := by
          rw [eval_specPolyC_ofReal, hy, Complex.ofReal_zero]
        obtain ⟨z, hz, hzB⟩ := (huniq_ball x (hU₁_sub hx.1)).2 (y : ℂ) hyC
        have hz_im : z.im = 0 := by
          by_contra him
          have h1 := Metric.mem_ball.mp hzB
          have h2 : |z.im| ≤ dist (y : ℂ) z := by
            rw [Complex.dist_eq]
            calc |z.im| = |((y : ℂ) - z).im| := by simp
              _ ≤ ‖(y : ℂ) - z‖ := Complex.abs_im_le_norm _
          linarith [him_sep z hz him]
        have hre_mem : z.re ∈ R₀ := hZ_real z hz hz_im
        let j : Fin r₀ := eR₀.symm ⟨z.re, hre_mem⟩
        have hzj : z = ((eR₀ j).1 : ℂ) := by
          apply Complex.ext
          · simp [j]
          · simpa using hz_im
        refine ⟨j, ?_⟩
        have hξ_in : (ξ_j j x : ℂ) ∈ Metric.ball z ε := by
          rw [hzj, Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs]
          exact (hξj_sol j x (Set.mem_iInter.mp hx.2 j)).1
        have hξ_r : (specPolyC P (param x)).eval (ξ_j j x : ℂ) = 0 := by
          rw [eval_specPolyC_ofReal, (hξj_sol j x (Set.mem_iInter.mp hx.2 j)).2, Complex.ofReal_zero]
        have heq := ((huniq_ball x (hU₁_sub hx.1)).1 z hz).unique
          ⟨hzB, hyC⟩ ⟨hξ_in, hξ_r⟩
        exact Complex.ofReal_injective heq
      · rintro ⟨j, rfl⟩
        exact (hξj_sol j x (Set.mem_iInter.mp hx.2 j)).2

private lemma fin_strictMono_eq_of_image_eq : ∀ {m : ℕ} (a b : Fin m → ℝ),
    StrictMono a → StrictMono b →
    Finset.univ.image a = Finset.univ.image b → ∀ i, a i = b i
  | 0, _, _, _, _, _, i => Fin.elim0 i
  | _ + 1, a, b, ha, hb, himg, i => by
    induction i using Fin.inductionOn with
    | zero =>
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
      exact le_antisymm (hq ▸ ha.monotone (Nat.zero_le _)) (hp ▸ hb.monotone (Nat.zero_le _))
    | succ k ih =>
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_image.mpr ⟨k.succ, Finset.mem_univ _, rfl⟩)
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_image.mpr ⟨k.succ, Finset.mem_univ _, rfl⟩)
      have h1 : k.castSucc < p := hb.lt_iff_lt.mp (by rw [← ih, hp]; exact ha Fin.castSucc_lt_succ)
      have h2 : k.castSucc < q := ha.lt_iff_lt.mp (by rw [ih, hq]; exact hb Fin.castSucc_lt_succ)
      exact le_antisymm (by rw [← hq]; exact ha.monotone (Nat.succ_le_of_lt h2))
        (by rw [← hp]; exact hb.monotone (Nat.succ_le_of_lt h1))

private lemma exists_real_roots_smooth_card_const {n dim : ℕ}
    (P : Polynomial (MvPolynomial (Fin n) ℝ)) (d : ℕ)
    {dom : Set (Fin dim → ℝ)} (hopen : IsOpen dom) (hconn : IsConnected dom)
    {param : (Fin dim → ℝ) → Fin n → ℝ} (hparam : ContDiffOn ℝ 1 param dom)
    (hdeg : ∀ x ∈ dom, (specPoly P (param x)).natDegree = d)
    (hlc : ∀ x ∈ dom, (specPoly P (param x)).coeff d ≠ 0)
    (hgd : ∀ x ∈ dom, ∀ y ∈ dom,
      (EuclideanDomain.gcd (specPolyC P (param x)) (specPolyC P (param x)).derivative).natDegree =
        (EuclideanDomain.gcd (specPolyC P (param y)) (specPolyC P (param y)).derivative).natDegree)
    {x₁ x₂ : Fin dim → ℝ} (hx₁ : x₁ ∈ dom) (hx₂ : x₂ ∈ dom) :
    (specPoly P (param x₁)).roots.toFinset.card = (specPoly P (param x₂)).roots.toFinset.card := by
  classical
  have hspec_ne (x : Fin dim → ℝ) (hx : x ∈ dom) : specPoly P (param x) ≠ 0 := by
    intro h0; exact hlc x hx (by simp [h0])
  let r₁ := (specPoly P (param x₁)).roots.toFinset.card
  let A : Set (Fin dim → ℝ) := {x ∈ dom | (specPoly P (param x)).roots.toFinset.card = r₁}
  let B : Set (Fin dim → ℝ) := {x ∈ dom | (specPoly P (param x)).roots.toFinset.card ≠ r₁}
  have hcard_eq_on {U : Set (Fin dim → ℝ)} {k : ℕ} {ξ : Fin k → (Fin dim → ℝ) → ℝ}
      (hU_sub : U ⊆ dom) (hsm : ∀ x ∈ U, StrictMono fun j => ξ j x)
      (hiff : ∀ x ∈ U, ∀ y : ℝ, (specPoly P (param x)).eval y = 0 ↔ ∃ j, y = ξ j x)
      {x : Fin dim → ℝ} (hx : x ∈ U) :
      (specPoly P (param x)).roots.toFinset.card = k := by
    have heq : (specPoly P (param x)).roots.toFinset = Finset.univ.image (fun j => ξ j x) := by
      ext y
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots (hspec_ne x (hU_sub hx)),
        Finset.mem_image, Finset.mem_univ, true_and]
      exact (hiff x hx y).trans (exists_congr fun j => eq_comm)
    rw [heq, Finset.card_image_of_injective _ (hsm x hx).injective, Finset.card_univ, Fintype.card_fin]
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨U, ξ, hUo, hxU, hUs, _, hsm, hiff⟩ :=
      exists_real_roots_smooth_local P d hopen hparam hdeg hlc hgd x hx.1
    obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp hUo x hxU
    exact ⟨ε, hε, fun y hy => ⟨hUs (hB hy),
      (hcard_eq_on hUs hsm hiff (hB hy)).trans hx.2⟩⟩
  have hB_open : IsOpen B := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨U, ξ, hUo, hxU, hUs, _, hsm, hiff⟩ :=
      exists_real_roots_smooth_local P d hopen hparam hdeg hlc hgd x hx.1
    obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp hUo x hxU
    exact ⟨ε, hε, fun y hy => ⟨hUs (hB hy), by
      rw [hcard_eq_on hUs hsm hiff (hB hy)]
      exact hx.2⟩⟩
  by_contra hne
  have hcov : dom ⊆ A ∪ B := fun x hx => by
    by_cases h : (specPoly P (param x)).roots.toFinset.card = r₁
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  obtain ⟨z, _, hzA, hzB⟩ := hconn.isPreconnected A B hA_open hB_open hcov
    ⟨x₁, hx₁, hx₁, rfl⟩ ⟨x₂, hx₂, hx₂, Ne.symm hne⟩
  exact hzB.2 hzA.2

private lemma exists_real_roots_smooth_agree {n dim r : ℕ}
    (P : Polynomial (MvPolynomial (Fin n) ℝ))
    {param : (Fin dim → ℝ) → Fin n → ℝ}
    {y : Fin dim → ℝ} (hspec_ne : specPoly P (param y) ≠ 0)
    {k : ℕ} (hk : k = r)
    (hcard_y : (specPoly P (param y)).roots.toFinset.card = r)
    (η : Fin k → ℝ) (hη_sm : StrictMono η)
    (hη_iff : ∀ t : ℝ, (specPoly P (param y)).eval t = 0 ↔ ∃ i, t = η i)
    (j : Fin r) :
    ((specPoly P (param y)).roots.toFinset.orderIsoOfFin hcard_y j).1 = η (j.cast hk.symm) := by
  classical
  let S := (specPoly P (param y)).roots.toFinset
  let a : Fin r → ℝ := fun i => η (i.cast hk.symm)
  let b : Fin r → ℝ := fun i => (S.orderIsoOfFin hcard_y i).1
  have ha : StrictMono a := fun p q hpq => hη_sm hpq
  have hb : StrictMono b := fun p q hpq => (S.orderIsoOfFin hcard_y).strictMono hpq
  have hmem_S (t : ℝ) : t ∈ S ↔ ∃ i : Fin r, a i = t := by
    simp only [S, Multiset.mem_toFinset, Polynomial.mem_roots hspec_ne]
    constructor
    · intro ht
      obtain ⟨i, rfl⟩ := (hη_iff t).mp ht
      exact ⟨i.cast hk, by simp only [a, Fin.cast_cast, Fin.cast_eq_self]⟩
    · rintro ⟨i, rfl⟩
      exact (hη_iff (a i)).mpr ⟨i.cast hk.symm, rfl⟩
  have himg : Finset.univ.image a = Finset.univ.image b := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h
      have hm : t ∈ S := (hmem_S t).mpr h
      exact ⟨(S.orderIsoOfFin hcard_y).symm ⟨t, hm⟩,
        congr_arg Subtype.val ((S.orderIsoOfFin hcard_y).apply_symm_apply ⟨t, hm⟩)⟩
    · rintro ⟨i, rfl⟩
      exact (hmem_S _).mp (S.orderIsoOfFin hcard_y i).2
  exact (fin_strictMono_eq_of_image_eq a b ha hb himg j).symm

/-- Single-polynomial delineability on an open connected parameter domain `dom`. -/
lemma exists_real_roots_smooth {n dim : ℕ}
    (P : Polynomial (MvPolynomial (Fin n) ℝ)) (d : ℕ)
    {dom : Set (Fin dim → ℝ)} (hopen : IsOpen dom) (hconn : IsConnected dom)
    {param : (Fin dim → ℝ) → Fin n → ℝ} (hparam : ContDiffOn ℝ 1 param dom)
    (hdeg : ∀ x ∈ dom, (specPoly P (param x)).natDegree = d)
    (hlc : ∀ x ∈ dom, (specPoly P (param x)).coeff d ≠ 0)
    (hgd : ∀ x ∈ dom, ∀ y ∈ dom,
      (EuclideanDomain.gcd (specPolyC P (param x)) (specPolyC P (param x)).derivative).natDegree =
        (EuclideanDomain.gcd (specPolyC P (param y)) (specPolyC P (param y)).derivative).natDegree) :
    ∃ (r : ℕ) (ξ : Fin r → (Fin dim → ℝ) → ℝ),
      (∀ j, ContDiffOn ℝ 1 (ξ j) dom) ∧
      (∀ x ∈ dom, StrictMono fun j => ξ j x) ∧
      (∀ x ∈ dom, ∀ y : ℝ, (specPoly P (param x)).eval y = 0 ↔ ∃ j, y = ξ j x) := by
  classical
  have hspec_ne (x : Fin dim → ℝ) (hx : x ∈ dom) : specPoly P (param x) ≠ 0 := by
    intro h0; exact hlc x hx (by simp [h0])
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  let r : ℕ := (specPoly P (param x₀)).roots.toFinset.card
  have hcard_lc (x : Fin dim → ℝ) (hx : x ∈ dom) :
      (specPoly P (param x)).roots.toFinset.card = r :=
    exists_real_roots_smooth_card_const P d hopen hconn hparam hdeg hlc hgd hx hx₀
  let ξ (j : Fin r) (x : Fin dim → ℝ) : ℝ :=
    if hx : x ∈ dom then
      (((specPoly P (param x)).roots.toFinset.orderIsoOfFin (hcard_lc x hx)) j).1
    else 0
  refine ⟨r, ξ, ?_, ?_, ?_⟩
  · intro j x hx
    obtain ⟨U, η, hUo, hxU, hUs, hη_cd, hη_sm, hη_iff⟩ :=
      exists_real_roots_smooth_local P d hopen hparam hdeg hlc hgd x hx
    have hcard_x : (specPoly P (param x)).roots.toFinset.card = r := hcard_lc x hx
    have heq_on : ∀ y ∈ U, ξ j y = η (j.cast hcard_x.symm) y := by
      intro y hy
      have hy_dom : y ∈ dom := hUs hy
      simp only [ξ, dif_pos hy_dom]
      exact exists_real_roots_smooth_agree P (hspec_ne y hy_dom) hcard_x (hcard_lc y hy_dom)
        (fun i => η i y) (hη_sm y hy) (hη_iff y hy) j
    exact (((hη_cd (j.cast hcard_x.symm)).contDiffAt (hUo.mem_nhds hxU)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hUo.mem_nhds hxU) heq_on)).contDiffWithinAt
  · intro x hx a b hab
    simp only [ξ, dif_pos hx]
    exact ((specPoly P (param x)).roots.toFinset.orderIsoOfFin (hcard_lc x hx)).strictMono hab
  · intro x hx y
    simp only [ξ, dif_pos hx]
    let e := (specPoly P (param x)).roots.toFinset.orderIsoOfFin (hcard_lc x hx)
    constructor
    · intro hy
      have hm : y ∈ (specPoly P (param x)).roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hspec_ne x hx)).mpr hy)
      exact ⟨e.symm ⟨y, hm⟩, by simp [e]⟩
    · rintro ⟨j, rfl⟩
      exact (Polynomial.mem_roots (hspec_ne x hx)).mp (Multiset.mem_toFinset.mp (e j).2)

end CADBuild

/-! #### 5.4 Projection operator and common delineation of a finite family -/

section CommonDelin

open Filter Polynomial
open scoped BigOperators Topology
open OMA.MO53609.CAD OMA.MO53609.AlgSylvester OMA.MO53609.AlgSylvester.Germ OMA.MO53609.Delin

/-- All coefficients plus all Sylvester minors of `(truncPoly Q d, (truncPoly Q d)')` for
every product `Q = ∏ P ∈ S, splitLast n P` (`S ⊆ Ps`). -/
noncomputable def proj {n : ℕ} (Ps : Finset (MvPolynomial (Fin (n + 1)) ℝ)) :
    Finset (MvPolynomial (Fin n) ℝ) :=
  let coeffs : Finset (MvPolynomial (Fin n) ℝ) :=
    Ps.biUnion fun P =>
      let Q := splitLast n P
      (Finset.range (Q.natDegree + 1)).image Q.coeff
  let minors : Finset (MvPolynomial (Fin n) ℝ) :=
    Ps.powerset.biUnion fun S =>
      let Q := ∏ P ∈ S, splitLast n P
      (Finset.range (Q.natDegree + 1)).biUnion fun d =>
        if _hd : 1 ≤ d then
          matrixMinors (Polynomial.sylvester (truncPoly Q d) (Polynomial.derivative (truncPoly Q d)) d (d - 1))
        else ∅
  coeffs ∪ minors

lemma mem_proj_coeff {n : ℕ} {Ps : Finset (MvPolynomial (Fin (n + 1)) ℝ)}
    {P : MvPolynomial (Fin (n + 1)) ℝ} (hP : P ∈ Ps) (i : ℕ) :
    (splitLast n P).coeff i ∈ proj Ps ∨ (splitLast n P).coeff i = 0 := by
  by_cases hi : i ≤ (splitLast n P).natDegree
  · left
    refine Finset.mem_union_left _ ?_
    refine Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩⟩
  · right
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi)

lemma mem_proj_minors {n : ℕ} {Ps : Finset (MvPolynomial (Fin (n + 1)) ℝ)}
    {S : Finset (MvPolynomial (Fin (n + 1)) ℝ)} (hS : S ⊆ Ps)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ (∏ P ∈ S, splitLast n P).natDegree)
    {M : MvPolynomial (Fin n) ℝ}
    (hM : M ∈ matrixMinors (Polynomial.sylvester
      (truncPoly (∏ P ∈ S, splitLast n P) d)
      (Polynomial.derivative (truncPoly (∏ P ∈ S, splitLast n P) d)) d (d - 1))) :
    M ∈ proj Ps := by
  refine Finset.mem_union_right _ ?_
  refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powerset.mpr hS, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr (by omega), ?_⟩
  rw [dif_pos hd1]
  exact hM

/-- On a set where all `proj Ps` have constant sign, each `splitLast n P` is either identically 0
or has constant degree `d_P` and nonzero `d_P`-th coefficient. -/
lemma specPoly_const_deg_of_proj {n : ℕ} {Ps : Finset (MvPolynomial (Fin (n + 1)) ℝ)}
    {S : Set (Fin n → ℝ)} (hcs : ∀ q ∈ proj Ps, ConstSignOn q S)
    {P : MvPolynomial (Fin (n + 1)) ℝ} (hP : P ∈ Ps) :
    (∀ x ∈ S, specPoly (splitLast n P) x = 0) ∨
    ∃ d : ℕ, d ≤ (splitLast n P).natDegree ∧
      (∀ x ∈ S, (specPoly (splitLast n P) x).natDegree = d) ∧
      (∀ x ∈ S, (specPoly (splitLast n P) x).coeff d ≠ 0) := by
  classical
  let Q := splitLast n P
  let nz : Finset ℕ := (Finset.range (Q.natDegree + 1)).filter fun i =>
    ¬(∀ x ∈ S, MvPolynomial.eval x (Q.coeff i) = 0)
  by_cases hne : nz.Nonempty
  · right
    let d := nz.max' hne
    have hd_mem : d ∈ nz := Finset.max'_mem nz hne
    have hd_le : d ≤ Q.natDegree := by
      have := (Finset.mem_range.mp (Finset.mem_filter.mp hd_mem).1); omega
    have hd_nz : ∀ x ∈ S, MvPolynomial.eval x (Q.coeff d) ≠ 0 := by
      rcases mem_proj_coeff hP d with hm | hz
      · rcases hcs _ hm with h0 | hpos | hneg
        · exact ((Finset.mem_filter.mp hd_mem).2 h0).elim
        · intro x hx; exact (hpos x hx).ne'
        · intro x hx; exact (hneg x hx).ne
      · exfalso; exact (Finset.mem_filter.mp hd_mem).2 (fun x _ => by rw [hz, map_zero])
    have hgt_zero (i : ℕ) (hi : d < i) (x : Fin n → ℝ) (hx : x ∈ S) :
        MvPolynomial.eval x (Q.coeff i) = 0 := by
      by_cases hle : i ≤ Q.natDegree
      · by_contra hni
        have him : i ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          fun hall => hni (hall x hx)⟩
        exact (Finset.le_max' nz i him).not_gt hi
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hle), map_zero]
    refine ⟨d, hd_le, fun x hx => ?_, fun x hx => by simpa [specPoly, Polynomial.coeff_map] using hd_nz x hx⟩
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      simpa [specPoly, Polynomial.coeff_map] using hgt_zero i hi x hx
    · exact Polynomial.le_natDegree_of_ne_zero (by simpa [specPoly, Polynomial.coeff_map] using hd_nz x hx)
  · left
    intro x hx
    ext i
    simp only [specPoly, Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hi : i ≤ Q.natDegree
    · by_contra hni
      exact hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun hall => hni (hall x hx)⟩⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi), map_zero]

/-- A real polynomial root of a factor `Q` inside a product `P_all` persists locally on the
smooth root branches `ξ` of `P_all`. -/
lemma root_of_factor_clopen {n dim : ℕ}
    (Q P_all : Polynomial (MvPolynomial (Fin n) ℝ)) (dQ dAll : ℕ)
    {dom : Set (Fin dim → ℝ)} (hopen : IsOpen dom) (hconn : IsConnected dom)
    {param : (Fin dim → ℝ) → Fin n → ℝ} (hparam : ContDiffOn ℝ 1 param dom)
    (hdQ : ∀ x ∈ dom, (specPoly Q (param x)).natDegree = dQ)
    (_hlcQ : ∀ x ∈ dom, (specPoly Q (param x)).coeff dQ ≠ 0)
    (hdAll : ∀ x ∈ dom, (specPoly P_all (param x)).natDegree = dAll)
    (hlcAll : ∀ x ∈ dom, (specPoly P_all (param x)).coeff dAll ≠ 0)
    (hdvd : ∀ x ∈ dom, specPoly Q (param x) ∣ specPoly P_all (param x))
    (hgd : ∀ x ∈ dom, ∀ y ∈ dom,
      (EuclideanDomain.gcd (specPolyC P_all (param x)) (specPolyC P_all (param x)).derivative).natDegree =
        (EuclideanDomain.gcd (specPolyC P_all (param y)) (specPolyC P_all (param y)).derivative).natDegree)
    {ξ : (Fin dim → ℝ) → ℝ} (hξ_cont : ContinuousOn ξ dom)
    (hξ_root : ∀ x ∈ dom, (specPoly P_all (param x)).eval (ξ x) = 0) :
    (∀ x ∈ dom, (specPoly Q (param x)).eval (ξ x) = 0) ∨
    (∀ x ∈ dom, (specPoly Q (param x)).eval (ξ x) ≠ 0) := by
  classical
  have hinj : Function.Injective (algebraMap ℝ ℂ) := RingHom.injective _
  let A : Set (Fin dim → ℝ) := {x ∈ dom | (specPoly Q (param x)).eval (ξ x) = 0}
  let B : Set (Fin dim → ℝ) := {x ∈ dom | (specPoly Q (param x)).eval (ξ x) ≠ 0}
  have hcont_f : ContinuousOn (fun x => (specPoly Q (param x)).eval (ξ x)) dom := by
    have heq : (fun x => (specPoly Q (param x)).eval (ξ x)) =
        (fun x => ∑ i ∈ Q.support, MvPolynomial.eval (param x) (Q.coeff i) * (ξ x) ^ i) := by
      ext x; rw [specPoly, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      symm
      refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))) fun i _ hi => ?_
      simp [Polynomial.notMem_support_iff.mp hi]
    rw [heq]
    exact continuousOn_finsetSum _ fun i _ =>
      ((MvPolynomial.continuous_eval (Q.coeff i)).comp_continuousOn hparam.continuousOn).mul (hξ_cont.pow i)
  have hB_open : IsOpen B := by
    rw [Metric.isOpen_iff]
    intro x hx
    have hc := (hcont_f.continuousAt (hopen.mem_nhds hx.1)).eventually (isOpen_ne.mem_nhds hx.2)
    obtain ⟨ε, hε, hsp⟩ := Metric.eventually_nhds_iff.mp (Filter.Eventually.and (hopen.mem_nhds hx.1) hc)
    exact ⟨ε, hε, fun y hy => hsp hy⟩
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro x₀ hx₀
    let p₀ := specPolyC P_all (param x₀)
    let Z := p₀.roots.toFinset
    have hp₀_ne : p₀ ≠ 0 := fun h0 => hlcAll x₀ hx₀.1 (by
      have := Polynomial.map_injective _ hinj (h0.trans (Polynomial.map_zero _).symm); simp [this])
    have hp₀_deg : p₀.natDegree = dAll :=
      (Polynomial.natDegree_map_eq_of_injective hinj _).trans (hdAll x₀ hx₀.1)
    let y₀ : ℂ := (ξ x₀ : ℂ)
    have hy₀_root : p₀.eval y₀ = 0 := by
      change (specPolyC P_all (param x₀)).eval (ξ x₀ : ℂ) = 0
      rw [eval_specPolyC_ofReal, hξ_root x₀ hx₀.1, Complex.ofReal_zero]
    have hy₀Z : y₀ ∈ Z := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp₀_ne).mpr hy₀_root)
    have hsep_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → 2 * ε ≤ dist z₁ z₂ := by
      let dP := Z.offDiag.image fun p => dist p.1 p.2 / 2
      by_cases hne : dP.Nonempty
      · refine ⟨dP.min' hne, ?_, fun z₁ hz₁ z₂ hz₂ hne' => ?_⟩
        · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp (Finset.min'_mem dP hne)
          rw [← hpe]; exact half_pos (dist_pos.mpr (Finset.mem_offDiag.mp hp).2.2)
        · have := Finset.min'_le dP _ (Finset.mem_image.mpr ⟨(z₁, z₂), Finset.mem_offDiag.mpr ⟨hz₁, hz₂, hne'⟩, rfl⟩)
          linarith
      · refine ⟨1, one_pos, fun z₁ hz₁ z₂ hz₂ hne' =>
          (hne ⟨dist z₁ z₂ / 2, Finset.mem_image.mpr ⟨(z₁, z₂), Finset.mem_offDiag.mpr ⟨hz₁, hz₂, hne'⟩, rfl⟩⟩).elim⟩
    obtain ⟨ε, hε_pos, hsep⟩ := hsep_ex
    -- Near `x₀`, every `B(z, ε)` has a root of `P_all`, hence EXACTLY ONE root of `P_all`!
    have hball_ex (F : Polynomial (MvPolynomial (Fin n) ℝ)) (dF : ℕ)
        (hdF : ∀ x ∈ dom, (specPoly F (param x)).natDegree = dF)
        (z : ℂ) (hz_r : (specPolyC F (param x₀)).eval z = 0)
        (hsph : ∀ w, dist w z = ε → (specPolyC F (param x₀)).eval w ≠ 0) :
        ∀ᶠ x in 𝓝 x₀, ∃ w ∈ Metric.ball z ε, (specPolyC F (param x)).eval w = 0 := by
      obtain ⟨η, hη, hcl⟩ := exists_root_in_ball_of_close hε_pos hz_r hsph
      let R_b := max 1 (‖z‖ + ε)
      have hcont_c (i : ℕ) : ContinuousAt (fun x => (specPolyC F (param x)).coeff i) x₀ := by
        have hcR : ContinuousAt (fun x => MvPolynomial.eval (param x) (F.coeff i)) x₀ :=
          (MvPolynomial.continuous_eval _).continuousAt.comp (hparam.continuousOn.continuousAt (hopen.mem_nhds hx₀.1))
        have hC : ContinuousAt (fun x => Complex.ofReal (MvPolynomial.eval (param x) (F.coeff i))) x₀ :=
          Complex.continuous_ofReal.continuousAt.comp hcR
        simpa [specPolyC, specPoly, Polynomial.coeff_map] using hC
      have hsum : ∀ᶠ x in 𝓝 x₀,
          ∑ i ∈ Finset.range (dF + 1), ‖(specPolyC F (param x)).coeff i - (specPolyC F (param x₀)).coeff i‖ * R_b ^ i < η := by
        have hcs : ContinuousAt
            (fun x => ∑ i ∈ Finset.range (dF + 1), ‖(specPolyC F (param x)).coeff i - (specPolyC F (param x₀)).coeff i‖ * R_b ^ i) x₀ :=
          tendsto_finsetSum _ fun i _ => (((hcont_c i).sub continuousAt_const).norm).mul continuousAt_const
        have h0 : ∑ i ∈ Finset.range (dF + 1), ‖(specPolyC F (param x₀)).coeff i - (specPolyC F (param x₀)).coeff i‖ * R_b ^ i = 0 := by simp
        have hmem : Set.Iio η ∈ 𝓝 (∑ i ∈ Finset.range (dF + 1), ‖(specPolyC F (param x₀)).coeff i - (specPolyC F (param x₀)).coeff i‖ * R_b ^ i) := by
          rw [h0]; exact Iio_mem_nhds hη
        exact hcs.eventually hmem
      filter_upwards [hopen.mem_nhds hx₀.1, hsum] with x hx hlt
      refine hcl (specPolyC F (param x)) fun w hw => ?_
      have hwn : ‖w‖ ≤ R_b := by
        calc ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
          _ ≤ ε + ‖z‖ := by gcongr; simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw
          _ ≤ R_b := by rw [add_comm]; exact le_max_right _ _
      have hdeg_eq (x' : Fin dim → ℝ) (hx' : x' ∈ dom) : (specPolyC F (param x')).natDegree = dF := by
        change ((specPoly F (param x')).map (algebraMap ℝ ℂ)).natDegree = dF
        exact (Polynomial.natDegree_map_eq_of_injective hinj _).trans (hdF x' hx')
      have hdiff : (specPolyC F (param x)).eval w - (specPolyC F (param x₀)).eval w =
          ∑ i ∈ Finset.range (dF + 1), ((specPolyC F (param x)).coeff i - (specPolyC F (param x₀)).coeff i) * w ^ i := by
        rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
          hdeg_eq x hx, hdeg_eq x₀ hx₀.1, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      calc ‖(specPolyC F (param x)).eval w - (specPolyC F (param x₀)).eval w‖
          ≤ ∑ i ∈ Finset.range (dF + 1), ‖((specPolyC F (param x)).coeff i - (specPolyC F (param x₀)).coeff i) * w ^ i‖ := by
            rw [hdiff]; exact norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (dF + 1), ‖(specPolyC F (param x)).coeff i - (specPolyC F (param x₀)).coeff i‖ * R_b ^ i := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwn i) (norm_nonneg _)
        _ < η := hlt
    have hP_all_ev : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ Z, ∃ w ∈ Metric.ball z ε, (specPolyC P_all (param x)).eval w = 0 := by
      have h1 : ∀ z ∈ Z, ∀ᶠ x in 𝓝 x₀, ∃ w ∈ Metric.ball z ε, (specPolyC P_all (param x)).eval w = 0 := fun z hz =>
        hball_ex P_all dAll hdAll z ((Polynomial.mem_roots hp₀_ne).mp (Multiset.mem_toFinset.mp hz))
          (fun w hw hwr => by
            have hwZ : w ∈ Z := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp₀_ne).mpr hwr)
            have hne' : w ≠ z := by intro heq; rw [heq, dist_self] at hw; linarith
            linarith [hsep w hwZ z hz hne'])
      exact (eventually_all_finset Z).mpr h1
    have hQ_ev : ∀ᶠ x in 𝓝 x₀, ∃ w ∈ Metric.ball y₀ ε, (specPolyC Q (param x)).eval w = 0 :=
      hball_ex Q dQ hdQ y₀ (by
        rw [eval_specPolyC_ofReal, hx₀.2, Complex.ofReal_zero])
        (fun w hw hwr => by
          obtain ⟨q, hq⟩ := hdvd x₀ hx₀.1
          have hPwr : p₀.eval w = 0 := by
            have hqC : specPolyC P_all (param x₀) = specPolyC Q (param x₀) * q.map (algebraMap ℝ ℂ) := by
              simpa [specPolyC, Polynomial.map_mul] using congr_arg (Polynomial.map (algebraMap ℝ ℂ)) hq
            change (specPolyC P_all (param x₀)).eval w = 0
            rw [hqC, Polynomial.eval_mul, hwr, zero_mul]
          have hwZ : w ∈ Z := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp₀_ne).mpr hPwr)
          have hne' : w ≠ y₀ := by intro heq; rw [heq, dist_self] at hw; linarith
          linarith [hsep w hwZ y₀ hy₀Z hne'])
    have hξ_ev : ∀ᶠ x in 𝓝 x₀, (ξ x : ℂ) ∈ Metric.ball y₀ ε := by
      have hc := (Complex.continuous_ofReal.continuousAt.comp (hξ_cont.continuousAt (hopen.mem_nhds hx₀.1)))
      exact hc.eventually (Metric.ball_mem_nhds y₀ hε_pos)
    obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.eventually_nhds_iff.mp
      (Filter.Eventually.and (hopen.mem_nhds hx₀.1) (hP_all_ev.and (hQ_ev.and hξ_ev)))
    refine ⟨δ, hδ_pos, fun x hx => ?_⟩
    obtain ⟨hx_dom, hPall_x, ⟨wQ, hwQ_B, hwQ_r⟩, hξ_B⟩ := hδ_spec hx
    refine ⟨hx_dom, ?_⟩
    -- Uniqueness: `wQ` and `ξ x` are both roots of `specPolyC P_all (param x)` in `B(y₀, ε)`!
    let W := (specPolyC P_all (param x)).roots.toFinset
    have hW_ne : specPolyC P_all (param x) ≠ 0 := fun h0 => hlcAll x hx_dom (by
      have := Polynomial.map_injective _ hinj (h0.trans (Polynomial.map_zero _).symm); simp [this])
    have hW_card : W.card = Z.card := by
      have h1 := card_distinct_roots_add_gcd_deriv hW_ne
      have h2 := card_distinct_roots_add_gcd_deriv hp₀_ne
      have hdx : (specPolyC P_all (param x)).natDegree = dAll :=
        (Polynomial.natDegree_map_eq_of_injective hinj _).trans (hdAll x hx_dom)
      rw [hdx] at h1
      rw [hp₀_deg] at h2
      have h3 := hgd x hx_dom x₀ hx₀.1
      change p₀.roots.toFinset.card +
        (EuclideanDomain.gcd (specPolyC P_all (param x₀)) (specPolyC P_all (param x₀)).derivative).natDegree = dAll at h2
      change (specPolyC P_all (param x)).roots.toFinset.card = p₀.roots.toFinset.card
      omega
    have hpw_disj : Set.PairwiseDisjoint (Z : Set ℂ) (fun z => W.filter (· ∈ Metric.ball z ε)) := by
      intro z₁ hz₁ z₂ hz₂ hne'
      refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
      have h1 := Metric.mem_ball.mp (Finset.mem_filter.mp hw1).2
      have h2 := Metric.mem_ball.mp (Finset.mem_filter.mp hw2).2
      have h3 := dist_triangle z₁ w z₂
      rw [dist_comm z₁ w] at h3
      linarith [hsep z₁ hz₁ z₂ hz₂ hne']
    have hcard_ge (z : ℂ) (hz : z ∈ Z) : 1 ≤ (W.filter (· ∈ Metric.ball z ε)).card := by
      obtain ⟨w, hwB, hwr⟩ := hPall_x z hz
      exact Finset.one_le_card.mpr ⟨w, Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hW_ne).mpr hwr), hwB⟩⟩
    have hsum_le : ∑ z ∈ Z, (W.filter (· ∈ Metric.ball z ε)).card ≤ W.card := by
      rw [← Finset.card_biUnion hpw_disj]
      exact Finset.card_le_card fun w hw => by
        obtain ⟨_, _, hwz⟩ := Finset.mem_biUnion.mp hw; exact (Finset.mem_filter.mp hwz).1
    have hcard_y₀ : (W.filter (· ∈ Metric.ball y₀ ε)).card = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ (W.filter (· ∈ Metric.ball y₀ ε)).card := by have := hcard_ge y₀ hy₀Z; omega
      have hrest : ∑ z' ∈ Z.erase y₀, 1 ≤ ∑ z' ∈ Z.erase y₀, (W.filter (· ∈ Metric.ball z' ε)).card :=
        Finset.sum_le_sum fun z' hz' => hcard_ge z' (Finset.mem_of_mem_erase hz')
      have hsplit := Finset.add_sum_erase Z (fun z' => (W.filter (· ∈ Metric.ball z' ε)).card) hy₀Z
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hy₀Z] at hrest
      have hZpos : 1 ≤ Z.card := Finset.one_le_card.mpr ⟨y₀, hy₀Z⟩
      omega
    have hwQ_P : (specPolyC P_all (param x)).eval wQ = 0 := by
      obtain ⟨q, hq⟩ := hdvd x hx_dom
      have hqC : specPolyC P_all (param x) = specPolyC Q (param x) * q.map (algebraMap ℝ ℂ) := by
        simpa [specPolyC, Polynomial.map_mul] using congr_arg (Polynomial.map (algebraMap ℝ ℂ)) hq
      rw [hqC, Polynomial.eval_mul, hwQ_r, zero_mul]
    have hξ_P : (specPolyC P_all (param x)).eval (ξ x : ℂ) = 0 := by
      rw [eval_specPolyC_ofReal, hξ_root x hx_dom, Complex.ofReal_zero]
    have hm1 : wQ ∈ W.filter (· ∈ Metric.ball y₀ ε) := Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hW_ne).mpr hwQ_P), hwQ_B⟩
    have hm2 : (ξ x : ℂ) ∈ W.filter (· ∈ Metric.ball y₀ ε) := Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hW_ne).mpr hξ_P), hξ_B⟩
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard_y₀
    rw [hu_eq] at hm1 hm2
    have heq : (ξ x : ℂ) = wQ := (Finset.mem_singleton.mp hm2).trans (Finset.mem_singleton.mp hm1).symm
    have hzeroC : (specPolyC Q (param x)).eval (ξ x : ℂ) = 0 := by rwa [heq]
    rw [eval_specPolyC_ofReal] at hzeroC
    exact Complex.ofReal_eq_zero.mp hzeroC
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨x₁, hx₁, h1⟩, ⟨x₂, hx₂, h2⟩⟩ := hnot
  have hcov : dom ⊆ A ∪ B := fun x hx => by
    by_cases h : (specPoly Q (param x)).eval (ξ x) = 0
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  obtain ⟨z, _, hzA, hzB⟩ := hconn.isPreconnected A B hA_open hB_open hcov
    ⟨x₂, hx₂, hx₂, h2⟩ ⟨x₁, hx₁, hx₁, h1⟩
  exact hzB.2 hzA.2

/-- Common smooth delineation of a finite polynomial family `Ps` over a connected open cell
where all `proj Ps` have constant sign. -/
lemma exists_common_delineation {n dim : ℕ}
    (Ps : Finset (MvPolynomial (Fin (n + 1)) ℝ))
    {dom : Set (Fin dim → ℝ)} (hopen : IsOpen dom) (hconn : IsConnected dom)
    {param : (Fin dim → ℝ) → Fin n → ℝ} (hparam : ContDiffOn ℝ 1 param dom)
    (hcs : ∀ q ∈ proj Ps, ConstSignOn q (param '' dom)) :
    ∃ (r : ℕ) (ξ : Fin r → (Fin dim → ℝ) → ℝ)
      (P_of : Fin r → MvPolynomial (Fin (n + 1)) ℝ) (d_of : Fin r → ℕ),
      (∀ j, ContDiffOn ℝ 1 (ξ j) dom) ∧
      (∀ x ∈ dom, StrictMono fun j => ξ j x) ∧
      (∀ j, P_of j ∈ Ps) ∧
      (∀ j x, x ∈ dom → (specPoly (splitLast n (P_of j)) (param x)).eval (ξ j x) = 0) ∧
      (∀ j x, x ∈ dom → (specPoly (splitLast n (P_of j)) (param x)).natDegree = d_of j) ∧
      (∀ j x, x ∈ dom → (specPoly (splitLast n (P_of j)) (param x)).coeff (d_of j) ≠ 0) ∧
      (∀ P ∈ Ps, ∀ j, ConstSignOn P {p | ∃ x ∈ dom, p = Fin.snoc (param x) (ξ j x)}) ∧
      (∀ P ∈ Ps, ∀ x ∈ dom, ∀ y : ℝ, (∀ j, y ≠ ξ j x) →
        MvPolynomial.eval (Fin.snoc (param x) y) P = 0 →
        ∀ x' ∈ dom, ∀ y' : ℝ, MvPolynomial.eval (Fin.snoc (param x') y') P = 0) := by
  classical
  -- Split `Ps` into polynomials vanishing identically on `param '' dom` and non-vanishing ones.
  let Ps_nz : Finset (MvPolynomial (Fin (n + 1)) ℝ) := Ps.filter fun P =>
    ¬(∀ x ∈ param '' dom, specPoly (splitLast n P) x = 0)
  have hdeg_nz (P : MvPolynomial (Fin (n + 1)) ℝ) (hP : P ∈ Ps_nz) :
      ∃ d : ℕ, d ≤ (splitLast n P).natDegree ∧
        (∀ x ∈ dom, (specPoly (splitLast n P) (param x)).natDegree = d) ∧
        (∀ x ∈ dom, (specPoly (splitLast n P) (param x)).coeff d ≠ 0) := by
    have hPm := (Finset.mem_filter.mp hP).1
    have hnot := (Finset.mem_filter.mp hP).2
    rcases specPoly_const_deg_of_proj hcs hPm with h0 | ⟨d, hdl, hdeq, hlc⟩
    · exact (hnot h0).elim
    · exact ⟨d, hdl, fun x hx => hdeq (param x) ⟨x, hx, rfl⟩,
        fun x hx => hlc (param x) ⟨x, hx, rfl⟩⟩
  choose dP hdP_le hdP_eq hdP_lc using fun P : Ps_nz => hdeg_nz P.1 P.2
  let P_all : Polynomial (MvPolynomial (Fin n) ℝ) := ∏ P ∈ Ps_nz, splitLast n P
  let dAll : ℕ := ∑ P : Ps_nz, dP P
  have hspec_all (x : Fin dim → ℝ) :
      specPoly P_all (param x) = ∏ P ∈ Ps_nz, specPoly (splitLast n P) (param x) := by
    simp [P_all, specPoly, Polynomial.map_prod]
  have hP_all_ne (x : Fin dim → ℝ) (hx : x ∈ dom) : specPoly P_all (param x) ≠ 0 := by
    rw [hspec_all]
    exact Finset.prod_ne_zero_iff.mpr fun P hP h0 => hdP_lc ⟨P, hP⟩ x hx (by simp [h0])
  have hP_all_deg (x : Fin dim → ℝ) (hx : x ∈ dom) : (specPoly P_all (param x)).natDegree = dAll := by
    rw [hspec_all, Polynomial.natDegree_prod _ _ (fun P hP h0 => hdP_lc ⟨P, hP⟩ x hx (by simp [h0]))]
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun P _ => hdP_eq P x hx
  have hP_all_lc (x : Fin dim → ℝ) (hx : x ∈ dom) : (specPoly P_all (param x)).coeff dAll ≠ 0 := by
    rw [← hP_all_deg x hx]
    exact Polynomial.leadingCoeff_ne_zero.mpr (hP_all_ne x hx)
  have hdAll_le : dAll ≤ P_all.natDegree := by
    obtain ⟨x₀, hx₀⟩ := hconn.nonempty
    rw [← hP_all_deg x₀ hx₀]
    exact Polynomial.natDegree_map_le
  -- Constant `deg(gcd(P_all, P_all'))` via `proj Ps` minors!
  have hgd_all (x : Fin dim → ℝ) (hx : x ∈ dom) (y : Fin dim → ℝ) (hy : y ∈ dom) :
      (EuclideanDomain.gcd (specPolyC P_all (param x)) (specPolyC P_all (param x)).derivative).natDegree =
        (EuclideanDomain.gcd (specPolyC P_all (param y)) (specPolyC P_all (param y)).derivative).natDegree := by
    by_cases hd0 : dAll = 0
    · have hinj : Function.Injective (algebraMap ℝ ℂ) := RingHom.injective _
      have hdx : (specPolyC P_all (param x)).natDegree = 0 :=
        (Polynomial.natDegree_map_eq_of_injective hinj _).trans ((hP_all_deg x hx).trans hd0)
      have hdy : (specPolyC P_all (param y)).natDegree = 0 :=
        (Polynomial.natDegree_map_eq_of_injective hinj _).trans ((hP_all_deg y hy).trans hd0)
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdx, Polynomial.eq_C_of_natDegree_eq_zero hdy]
      simp [Polynomial.derivative_C, EuclideanDomain.gcd_zero_right]
    · have hd1 : 1 ≤ dAll := Nat.pos_of_ne_zero hd0
      let Q_der := Polynomial.derivative (truncPoly P_all dAll)
      have hspec_der (z : Fin dim → ℝ) (hz : z ∈ dom) :
          specPoly Q_der (param z) = (specPoly P_all (param z)).derivative := by
        have htr : (truncPoly P_all dAll).map (MvPolynomial.eval (param z)) = specPoly P_all (param z) :=
          specPoly_truncPoly P_all (param z) dAll (hP_all_deg z hz).le
        rw [← htr]
        exact (Polynomial.derivative_map (p := truncPoly P_all dAll) (f := MvPolynomial.eval (param z))).symm
      have hder_deg (z : Fin dim → ℝ) (hz : z ∈ dom) :
          (specPoly Q_der (param z)).natDegree = dAll - 1 := by
        rw [hspec_der z hz]
        have hlc_z := hP_all_lc z hz
        have hdeg_z := hP_all_deg z hz
        apply le_antisymm
        · exact (Polynomial.natDegree_derivative_le _).trans (by omega)
        · refine Polynomial.le_natDegree_of_ne_zero ?_
          rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hd1]
          have hd_ne : ((dAll : ℝ) ≠ 0) := Nat.cast_ne_zero.mpr hd0
          have hc_eq : ((dAll - 1 : ℕ) : ℝ) + 1 = (dAll : ℝ) := by exact_mod_cast Nat.sub_add_cancel hd1
          rw [hc_eq]
          exact mul_ne_zero hlc_z hd_ne
      have hder_ne (z : Fin dim → ℝ) (hz : z ∈ dom) : specPoly Q_der (param z) ≠ 0 := by
        intro h0
        rw [hspec_der z hz] at h0
        have := (Polynomial.derivative_eq_zero).mp h0
        rw [hP_all_deg z hz] at this
        omega
      have hres_eq := gcd_deg_const_of_constSignOn_minors P_all Q_der dAll (dAll - 1)
        (S := param '' dom)
        (by rintro _ ⟨z, hz, rfl⟩; exact hP_all_deg z hz)
        (by rintro _ ⟨z, hz, rfl⟩; exact hder_deg z hz)
        (by rintro _ ⟨z, hz, rfl⟩; exact hP_all_ne z hz)
        (by rintro _ ⟨z, hz, rfl⟩; exact hder_ne z hz)
        (fun M hM => hcs M (mem_proj_minors (Finset.filter_subset _ _) hd1 hdAll_le (by
          have hQd : Q_der.natDegree ≤ dAll - 1 :=
            (Polynomial.natDegree_derivative_le _).trans (by
              have ht : (truncPoly P_all dAll).natDegree ≤ dAll :=
                Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
                  simp [truncPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
                    show ¬i < dAll + 1 by omega]
              omega)
          have htq : truncPoly Q_der (dAll - 1) = Q_der := by
            ext i; simp only [truncPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
              Finset.sum_ite_eq', Finset.mem_range]
            by_cases hi : i < dAll - 1 + 1
            · simp [hi]
            · simp only [if_neg hi]; symm
              have h0 := Polynomial.coeff_eq_zero_of_natDegree_lt
                (lt_of_le_of_lt hQd (Nat.lt_of_not_ge fun h => hi (Nat.lt_succ_of_le h)))
              simp [h0]
          rw [htq] at hM
          exact hM)))
        ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      have hderC (z : Fin dim → ℝ) (hz : z ∈ dom) :
          specPolyC Q_der (param z) = (specPolyC P_all (param z)).derivative := by
        rw [specPolyC, hspec_der z hz, specPolyC, Polynomial.derivative_map]
      have hre := hres_eq
      rw [hderC x hx, hderC y hy] at hre
      exact hre
  -- Apply `exists_real_roots_smooth` to `P_all`!
  obtain ⟨r, ξ, hξ_cd, hξ_sm, hξ_iff⟩ :=
    exists_real_roots_smooth P_all dAll hopen hconn hparam hP_all_deg hP_all_lc hgd_all
  -- For each `j`, pick a factor `P_of j ∈ Ps_nz` that vanishes at `ξ j x₀`.
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have hfac_zero (j : Fin r) : ∃ P : Ps_nz, ∀ x ∈ dom, (specPoly (splitLast n P.1) (param x)).eval (ξ j x) = 0 := by
    have h0 : (specPoly P_all (param x₀)).eval (ξ j x₀) = 0 := (hξ_iff x₀ hx₀ (ξ j x₀)).mpr ⟨j, rfl⟩
    rw [hspec_all, Polynomial.eval_prod] at h0
    obtain ⟨P, hP, hPz⟩ := Finset.prod_eq_zero_iff.mp h0
    have hdiv : ∀ x ∈ dom, specPoly (splitLast n P) (param x) ∣ specPoly P_all (param x) := fun x _ => by
      rw [hspec_all]; exact Finset.dvd_prod_of_mem _ hP
    have hcl := root_of_factor_clopen (splitLast n P) P_all (dP ⟨P, hP⟩) dAll
      hopen hconn hparam (hdP_eq ⟨P, hP⟩) (hdP_lc ⟨P, hP⟩) hP_all_deg hP_all_lc hdiv hgd_all
      (fun x hx => (hξ_cd j x hx).continuousWithinAt)
      (fun x hx => (hξ_iff x hx (ξ j x)).mpr ⟨j, rfl⟩)
    exact ⟨⟨P, hP⟩, hcl.resolve_right (fun hne => hne x₀ hx₀ hPz)⟩
  choose P_of_sub hP_of_zero using hfac_zero
  refine ⟨r, ξ, fun j => (P_of_sub j).1, fun j => dP (P_of_sub j),
    hξ_cd, hξ_sm, fun j => (Finset.mem_filter.mp (P_of_sub j).2).1,
    hP_of_zero, fun j x hx => hdP_eq (P_of_sub j) x hx, fun j x hx => hdP_lc (P_of_sub j) x hx,
    ?_, ?_⟩
  · -- `ConstSignOn` on every graph `{y = ξ j x}`.
    intro P hP j
    by_cases hPm : P ∈ Ps_nz
    · have hdiv : ∀ x ∈ dom, specPoly (splitLast n P) (param x) ∣ specPoly P_all (param x) := fun x _ => by
        rw [hspec_all]; exact Finset.dvd_prod_of_mem _ hPm
      rcases root_of_factor_clopen (splitLast n P) P_all (dP ⟨P, hPm⟩) dAll
        hopen hconn hparam (hdP_eq ⟨P, hPm⟩) (hdP_lc ⟨P, hPm⟩) hP_all_deg hP_all_lc hdiv hgd_all
        (fun x hx => (hξ_cd j x hx).continuousWithinAt)
        (fun x hx => (hξ_iff x hx (ξ j x)).mpr ⟨j, rfl⟩) with hall0 | hallne
      · left; rintro _ ⟨x, hx, rfl⟩; rw [← eval_splitLast]; exact hall0 x hx
      · have hS_conn : IsConnected {p | ∃ x ∈ dom, p = Fin.snoc (α := fun _ => ℝ) (param x) (ξ j x)} := by
          have heq : {p | ∃ x ∈ dom, p = Fin.snoc (α := fun _ => ℝ) (param x) (ξ j x)} =
              (fun x => Fin.snoc (α := fun _ => ℝ) (param x) (ξ j x)) '' dom := by ext p; simp [eq_comm]
          rw [heq]
          refine hconn.image _ (continuousOn_pi.mpr fun i => ?_)
          cases i using Fin.lastCases with
          | last =>
            exact (hξ_cd j).continuousOn.congr fun x _ => Fin.snoc_last (α := fun _ => ℝ) (ξ j x) (param x)
          | cast k =>
            exact ((continuous_apply k).comp_continuousOn hparam.continuousOn).congr fun x _ =>
              Fin.snoc_castSucc (α := fun _ => ℝ) (ξ j x) (param x) k
        refine constSignOn_of_ne_zero_of_isConnected P hS_conn ?_
        rintro _ ⟨x, hx, rfl⟩; rw [← eval_splitLast]; exact hallne x hx
    · left; rintro _ ⟨x, hx, rfl⟩
      have hz : ∀ y ∈ param '' dom, specPoly (splitLast n P) y = 0 := by
        simpa [Ps_nz, hP] using hPm
      rw [← eval_splitLast, show (splitLast n P).map (MvPolynomial.eval (param x)) = 0 from
        hz (param x) ⟨x, hx, rfl⟩, Polynomial.eval_zero]
  · -- If `P ∈ Ps` vanishes at a point avoiding all `ξ j`, then `P ∉ Ps_nz`, so `P` vanishes identically!
    intro P hP x hx y hy_ne hev x' hx' y'
    have hnot_nz : P ∉ Ps_nz := by
      intro hPm
      rw [← eval_splitLast] at hev
      have h0 : (specPoly P_all (param x)).eval y = 0 := by
        rw [hspec_all, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hPm hev
      obtain ⟨j, hj⟩ := (hξ_iff x hx y).mp h0
      exact hy_ne j hj
    have hz : ∀ z ∈ param '' dom, specPoly (splitLast n P) z = 0 := by
      simpa [Ps_nz, hP] using hnot_nz
    rw [← eval_splitLast, show (splitLast n P).map (MvPolynomial.eval (param x')) = 0 from
      hz (param x') ⟨x', hx', rfl⟩, Polynomial.eval_zero]

/-! #### 5.5 Algebraic CAD Cells and Inductive Construction -/

/-- A smooth connected cell in `ℝ^n` equipped with algebraic ray lifting when coordinate `0`
is unbounded above. -/
structure AlgCell (n : ℕ) where
  dim : ℕ
  dom : Set (Fin dim → ℝ)
  dom_open : IsOpen dom
  dom_conn : IsConnected dom
  param : (Fin dim → ℝ) → Fin n → ℝ
  param_cd : ContDiffOn ℝ 1 param dom
  ray_lift : ∀ (hn : 0 < n), (∀ M : ℝ, ∃ x ∈ dom, M < param x ⟨0, hn⟩) →
    ∃ (R : ℝ) (η : ℝ → (Fin dim → ℝ)),
      1 ≤ R ∧ (∀ u > R, η u ∈ dom) ∧
      DifferentiableOn ℝ η (Set.Ioi R) ∧
      (∀ u > R, param (η u) ⟨0, hn⟩ = u) ∧
      (∀ i : Fin n, IsAlgFn R (fun u => param (η u) i))

def AlgCell.carrier {n : ℕ} (C : AlgCell n) : Set (Fin n → ℝ) := C.param '' C.dom

/-- Construct a finite CAD of `ℝ^n` adapted to any finite set `Ps` of polynomials (`1 ≤ n`). -/
theorem cad_exists : ∀ (n : ℕ) (_hn : 1 ≤ n) (Ps : Finset (MvPolynomial (Fin n) ℝ)),
    ∃ cells : List (AlgCell n),
      (∀ x : Fin n → ℝ, ∃ C ∈ cells, x ∈ C.carrier) ∧
      (∀ C ∈ cells, ∀ P ∈ Ps, ConstSignOn P C.carrier) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    intro Ps
    cases m with
    | zero =>
      -- Base case: `n = 1`.
      classical
      let toPoly (P : MvPolynomial (Fin 1) ℝ) : Polynomial ℝ :=
        MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X) P
      have heval_toPoly (P : MvPolynomial (Fin 1) ℝ) (x : ℝ) :
          (toPoly P).eval x = MvPolynomial.eval (fun _ : Fin 1 => x) P := by
        induction P using MvPolynomial.induction_on with
        | C c => simp [toPoly]
        | add a b ha hb => simp only [toPoly, map_add, Polynomial.eval_add]; rw [ha, hb]
        | mul_X a _ ha => simp only [toPoly, map_mul, Polynomial.eval_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_X, MvPolynomial.eval_X]; rw [ha]
      let P_prod : Polynomial ℝ := ∏ P ∈ Ps.filter (fun P => toPoly P ≠ 0), toPoly P
      have hP_prod_ne : P_prod ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun P hP => (Finset.mem_filter.mp hP).2
      let roots : Finset ℝ := P_prod.roots.toFinset
      let k := roots.card
      let eR : Fin k ≃o roots := roots.orderIsoOfFin rfl
      have hsign_avoid {S : Set ℝ} (hconn : IsConnected S)
          (havoid : ∀ x ∈ S, x ∉ roots) (P : MvPolynomial (Fin 1) ℝ) (hP : P ∈ Ps) :
          ConstSignOn P {p : Fin 1 → ℝ | p 0 ∈ S} := by
        by_cases hz : toPoly P = 0
        · left; intro p _; rw [show p = fun _ => p 0 from funext fun i => by fin_cases i; rfl,
            ← heval_toPoly, hz, Polynomial.eval_zero]
        · have hS_conn : IsConnected {p : Fin 1 → ℝ | p 0 ∈ S} := by
            have : {p : Fin 1 → ℝ | p 0 ∈ S} = (fun x : ℝ => fun _ : Fin 1 => x) '' S := by
              ext p; constructor
              · intro hp; exact ⟨p 0, hp, funext fun i => by fin_cases i; rfl⟩
              · rintro ⟨x, hx, rfl⟩; exact hx
            rw [this]
            exact hconn.image _ (continuous_pi fun _ => continuous_id).continuousOn
          refine constSignOn_of_ne_zero_of_isConnected P hS_conn fun p hp hev => ?_
          rw [show p = fun _ => p 0 from funext fun i => by fin_cases i; rfl, ← heval_toPoly] at hev
          have hmem : p 0 ∈ roots := Multiset.mem_toFinset.mpr
            ((Polynomial.mem_roots hP_prod_ne).mpr (by
              change P_prod.eval (p 0) = 0
              rw [Polynomial.eval_prod]
              exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hP, hz⟩) hev))
          exact havoid (p 0) hp hmem
      -- Helper to build a point cell `{r}` (`dim = 0`, bounded so `ray_lift` vacuous).
      let mkPt (r : ℝ) : AlgCell 1 :=
        { dim := 0
          dom := Set.univ
          dom_open := isOpen_univ
          dom_conn := isConnected_univ
          param := fun _ _ => r
          param_cd := contDiffOn_const
          ray_lift := fun _ hunb => by
            obtain ⟨_, _, hgt⟩ := hunb r
            exact (lt_irrefl r hgt).elim }
      -- Helper to build a bounded open interval cell `(a, b)` (`dim = 1`, bounded).
      let mkIoo (a b : ℝ) (hab : a < b) : AlgCell 1 :=
        { dim := 1
          dom := {x | a < x 0 ∧ x 0 < b}
          dom_open := (isOpen_lt continuous_const (continuous_apply 0)).inter
            (isOpen_lt (continuous_apply 0) continuous_const)
          dom_conn := by
            have heq : {x : Fin 1 → ℝ | a < x 0 ∧ x 0 < b} = (fun t : ℝ => fun _ : Fin 1 => t) '' Set.Ioo a b := by
              ext x; constructor
              · intro hx; exact ⟨x 0, hx, funext fun i => by fin_cases i; rfl⟩
              · rintro ⟨t, ht, rfl⟩; exact ht
            rw [heq]
            exact (isConnected_Ioo hab).image _ (continuous_pi fun _ => continuous_id).continuousOn
          param := id
          param_cd := contDiffOn_id
          ray_lift := fun _ hunb => by
            obtain ⟨x, hx, hgt⟩ := hunb b
            exact (lt_asymm hx.2 hgt).elim }
      -- Helper to build `(-∞, b)` (`dim = 1`, bounded above).
      let mkIio (b : ℝ) : AlgCell 1 :=
        { dim := 1
          dom := {x | x 0 < b}
          dom_open := isOpen_lt (continuous_apply 0) continuous_const
          dom_conn := by
            have heq : {x : Fin 1 → ℝ | x 0 < b} = (fun t : ℝ => fun _ : Fin 1 => t) '' Set.Iio b := by
              ext x; constructor
              · intro hx; exact ⟨x 0, hx, funext fun i => by fin_cases i; rfl⟩
              · rintro ⟨t, ht, rfl⟩; exact ht
            rw [heq]
            exact isConnected_Iio.image _ (continuous_pi fun _ => continuous_id).continuousOn
          param := id
          param_cd := contDiffOn_id
          ray_lift := fun _ hunb => by
            obtain ⟨x, hx, hgt⟩ := hunb b
            exact (lt_asymm hx hgt).elim }
      -- Helper to build `(a, +∞)` (`dim = 1`, WITH `ray_lift`!).
      let mkIoi (a : ℝ) : AlgCell 1 :=
        { dim := 1
          dom := {x | a < x 0}
          dom_open := isOpen_lt continuous_const (continuous_apply 0)
          dom_conn := by
            have heq : {x : Fin 1 → ℝ | a < x 0} = (fun t : ℝ => fun _ : Fin 1 => t) '' Set.Ioi a := by
              ext x; constructor
              · intro hx; exact ⟨x 0, hx, funext fun i => by fin_cases i; rfl⟩
              · rintro ⟨t, ht, rfl⟩; exact ht
            rw [heq]
            exact isConnected_Ioi.image _ (continuous_pi fun _ => continuous_id).continuousOn
          param := id
          param_cd := contDiffOn_id
          ray_lift := fun _ _ =>
            ⟨max 1 a, fun u _ => u, le_max_left _ _,
              fun u hu => lt_of_le_of_lt (le_max_right _ _) hu,
              (differentiable_pi.mpr fun _ => differentiable_id).differentiableOn,
              fun _ _ => rfl,
              fun _ => isAlgFn_id.mono (by positivity)⟩ }
      by_cases hk0 : k = 0
      · -- No real roots at all: single cell `univ`!
        let C : AlgCell 1 :=
          { dim := 1
            dom := Set.univ
            dom_open := isOpen_univ
            dom_conn := isConnected_univ
            param := id
            param_cd := contDiffOn_id
            ray_lift := fun _ _ =>
              ⟨1, fun u _ => u, le_rfl, fun _ _ => Set.mem_univ _,
                (differentiable_pi.mpr fun _ => differentiable_id).differentiableOn,
                fun _ _ => rfl,
                fun _ => isAlgFn_id.mono (by norm_num)⟩ }
        refine ⟨[C], fun x => ⟨C, List.mem_singleton_self _, x, Set.mem_univ _, rfl⟩, ?_⟩
        intro C' hC' P hP
        rw [List.mem_singleton.mp hC']
        have hcar : C.carrier = {p : Fin 1 → ℝ | p 0 ∈ Set.univ} := by ext p; simp [C, AlgCell.carrier]
        rw [hcar]
        refine hsign_avoid isConnected_univ (fun x _ hx => ?_) P hP
        have : roots.Nonempty := ⟨x, hx⟩
        have : 0 < k := Finset.card_pos.mpr this
        omega
      · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        let ptCells := List.ofFn fun j : Fin k => mkPt (eR j).1
        let bandCells := List.ofFn fun j : Fin (k - 1) =>
          mkIoo (eR ⟨j.val, by omega⟩).1 (eR ⟨j.val + 1, by omega⟩).1
            (eR.strictMono (by exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
        let leftCell := mkIio (eR ⟨0, hk_pos⟩).1
        let rightCell := mkIoi (eR ⟨k - 1, by omega⟩).1
        let cells := leftCell :: rightCell :: (ptCells ++ bandCells)
        refine ⟨cells, ?_, ?_⟩
        · intro x
          by_cases hm : x 0 ∈ roots
          · let j := eR.symm ⟨x 0, hm⟩
            refine ⟨mkPt (eR j).1, ?_, Fin.elim0, Set.mem_univ _, funext fun i => by fin_cases i; simp [mkPt, j]⟩
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
          · by_cases hlt0 : x 0 < (eR ⟨0, hk_pos⟩).1
            · exact ⟨leftCell, List.mem_cons_self, x, hlt0, rfl⟩
            · by_cases hgt : (eR ⟨k - 1, by omega⟩).1 < x 0
              · exact ⟨rightCell, List.mem_cons_of_mem _ List.mem_cons_self, x, hgt, rfl⟩
              · -- `x 0` lies strictly between two consecutive roots!
                push Not at hlt0 hgt
                let S := Finset.univ.filter fun j : Fin k => (eR j).1 < x 0
                have hSne : S.Nonempty := ⟨⟨0, hk_pos⟩, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, lt_of_le_of_ne hlt0 fun heq => hm (heq ▸ (eR ⟨0, hk_pos⟩).2)⟩⟩
                let j := S.max' hSne
                have hj_lt : (eR j).1 < x 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
                have hj_lt_last : j.val < k - 1 := by
                  by_contra hge
                  have hjeq : j = ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩ :=
                    Fin.ext (by change j.val = k - 1; omega)
                  rw [hjeq] at hj_lt; linarith
                have hsucc_gt : x 0 < (eR ⟨j.val + 1, by omega⟩).1 := by
                  by_contra! hle
                  have hlt' : (eR ⟨j.val + 1, by omega⟩).1 < x 0 :=
                    lt_of_le_of_ne hle fun heq => hm (heq ▸ (eR ⟨j.val + 1, by omega⟩).2)
                  have hmem' : (⟨j.val + 1, by omega⟩ : Fin k) ∈ S :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩
                  have := Finset.le_max' S _ hmem'
                  have : j.val + 1 ≤ j.val := this
                  omega
                refine ⟨mkIoo (eR ⟨j.val, by omega⟩).1 (eR ⟨j.val + 1, by omega⟩).1
                  (eR.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))), ?_,
                  x, ⟨hj_lt, hsucc_gt⟩, rfl⟩
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_append_right _ (List.mem_ofFn.mpr ⟨⟨j.val, hj_lt_last⟩, rfl⟩)))
        · intro C hC P hP
          rcases List.mem_cons.mp hC with rfl | hC
          · have hcar : leftCell.carrier = {p : Fin 1 → ℝ | p 0 ∈ Set.Iio (eR ⟨0, hk_pos⟩).1} := by
              ext p
              exact ⟨fun ⟨x, hx, heq⟩ => heq ▸ hx, fun hp => ⟨p, hp, rfl⟩⟩
            rw [hcar]
            refine hsign_avoid isConnected_Iio (fun x hx hm => ?_) P hP
            have hle : (eR ⟨0, hk_pos⟩).1 ≤ x := by
              have h := eR.monotone (show (⟨0, hk_pos⟩ : Fin k) ≤ eR.symm ⟨x, hm⟩ from Nat.zero_le _)
              change (eR ⟨0, hk_pos⟩).1 ≤ (eR (eR.symm ⟨x, hm⟩)).1 at h
              rw [OrderIso.apply_symm_apply] at h; exact h
            exact not_lt_of_ge hle hx
          · rcases List.mem_cons.mp hC with rfl | hC
            · have hcar : rightCell.carrier = {p : Fin 1 → ℝ | p 0 ∈ Set.Ioi (eR ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩).1} := by
                ext p
                exact ⟨fun ⟨x, hx, heq⟩ => heq ▸ hx, fun hp => ⟨p, hp, rfl⟩⟩
              rw [hcar]
              refine hsign_avoid isConnected_Ioi (fun x hx hm => ?_) P hP
              have hle : x ≤ (eR ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩).1 := by
                have h := eR.monotone (show eR.symm ⟨x, hm⟩ ≤ ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩ from Nat.le_pred_of_lt (eR.symm ⟨x, hm⟩).2)
                change (eR (eR.symm ⟨x, hm⟩)).1 ≤ (eR ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩).1 at h
                rw [OrderIso.apply_symm_apply] at h; exact h
              exact not_lt_of_ge hle hx
            · rcases List.mem_append.mp hC with hpt | hbd
              · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hpt
                have hcar : (mkPt (eR j).1).carrier = {fun _ => (eR j).1} := by
                  ext p; simp only [mkPt, AlgCell.carrier, Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff]
                  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨Fin.elim0, h.symm⟩⟩
                rw [hcar]
                rcases lt_trichotomy (MvPolynomial.eval (fun _ => (eR j).1) P) 0 with hlt | heq | hgt
                · exact Or.inr (Or.inr fun p hp => by rwa [Set.mem_singleton_iff.mp hp])
                · exact Or.inl fun p hp => by rwa [Set.mem_singleton_iff.mp hp]
                · exact Or.inr (Or.inl fun p hp => by rwa [Set.mem_singleton_iff.mp hp])
              · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hbd
                have hcar_ioo (a b : ℝ) (hab : a < b) :
                    (mkIoo a b hab).carrier = {p : Fin 1 → ℝ | p 0 ∈ Set.Ioo a b} := by
                  ext p
                  exact ⟨fun ⟨x, hx, heq⟩ => heq ▸ hx, fun hp => ⟨p, hp, rfl⟩⟩
                rw [hcar_ioo _ _ (eR.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))]
                refine hsign_avoid (isConnected_Ioo (eR.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))))
                  (fun x hx hm => ?_) P hP
                have h1 : (⟨j.val, by omega⟩ : Fin k) < eR.symm ⟨x, hm⟩ :=
                  eR.lt_iff_lt.mp (by
                    rw [OrderIso.apply_symm_apply]
                    exact Subtype.mk_lt_mk.mpr hx.1)
                have h2 : eR.symm ⟨x, hm⟩ < ⟨j.val + 1, by omega⟩ :=
                  eR.lt_iff_lt.mp (by
                    rw [OrderIso.apply_symm_apply]
                    exact Subtype.mk_lt_mk.mpr hx.2)
                have h1' : j.val < (eR.symm ⟨x, hm⟩).val := h1
                have h2' : (eR.symm ⟨x, hm⟩).val < j.val + 1 := h2
                omega
    | succ m' =>
      -- Inductive step: `n = m' + 2 = (m' + 1) + 1`.
      let d := m' + 1
      obtain ⟨baseCells, hcov, hcs⟩ := ih (Nat.succ_pos m') (proj Ps)
      have hlift (B : AlgCell d) (hB : B ∈ baseCells) :
          ∃ liftCells : List (AlgCell (d + 1)),
            (∀ x : Fin d → ℝ, x ∈ B.carrier → ∀ y : ℝ, ∃ C ∈ liftCells, Fin.snoc x y ∈ C.carrier) ∧
            (∀ C ∈ liftCells, ∀ P ∈ Ps, ConstSignOn P C.carrier) := by
        obtain ⟨r, ξ, P_of, d_of, hξ_cd, hξ_sm, _, hξ_zero, hξ_deg, hξ_lc, hcs_graph, hzero_avoid⟩ :=
          exists_common_delineation Ps B.dom_open B.dom_conn B.param_cd (hcs B hB)
        -- Helper: graph cell over `B` for `ξ j`.
        let mkGraph (j : Fin r) : AlgCell (d + 1) :=
          { dim := B.dim
            dom := B.dom
            dom_open := B.dom_open
            dom_conn := B.dom_conn
            param := fun x => Fin.snoc (B.param x) (ξ j x)
            param_cd := contDiffOn_pi.mpr fun i => by
              cases i using Fin.lastCases with
              | last => simpa using hξ_cd j
              | cast l =>
                have hfl : (fun x : Fin B.dim → ℝ => Fin.snoc (α := fun _ => ℝ) (B.param x) (ξ j x) l.castSucc) =
                    (fun x => B.param x l) := funext fun x => Fin.snoc_castSucc (α := fun _ => ℝ) (ξ j x) (B.param x) l
                rw [hfl]
                exact (contDiff_apply ℝ ℝ l).comp_contDiffOn B.param_cd
            ray_lift := fun _ hunb => by
              obtain ⟨R, η, hR1, hη_mem, hη_diff, hη_0, hη_alg⟩ :=
                B.ray_lift (Nat.succ_pos m') (fun M => by
                  obtain ⟨x, hx, hgt⟩ := hunb M
                  exact ⟨x, hx, by simpa using hgt⟩)
              obtain ⟨R', hRR', halg_last⟩ := isAlgFn_of_mvpoly_root
                (splitLast d (P_of j)) (d_of j)
                (fun l u => B.param (η u) l) (fun u => ξ j (η u))
                hη_alg
                (fun u hu => hξ_zero j (η u) (hη_mem u hu))
                (fun l hl u hu => by
                  have hd := hξ_deg j (η u) (hη_mem u hu)
                  have h0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hd.symm ▸ hl)
                  simpa [specPoly, Polynomial.coeff_map] using h0)
                (fun u hu => by simpa [specPoly, Polynomial.coeff_map] using hξ_lc j (η u) (hη_mem u hu))
              refine ⟨R', η, hR1.trans hRR',
                fun u hu => hη_mem u (hRR'.trans_lt hu),
                hη_diff.mono (Set.Ioi_subset_Ioi hRR'),
                fun u hu => by simpa using hη_0 u (hRR'.trans_lt hu),
                fun i => ?_⟩
              cases i using Fin.lastCases with
              | last => simpa using halg_last
              | cast l => simpa using (hη_alg l).mono hRR' }
        -- Generic open-interval fiber cell over `B` with a `C¹` algebraic section `sec`.
        let mkFiber (P_in : (Fin B.dim → ℝ) → ℝ → Prop)
            (hopen_in : IsOpen {z : Fin (B.dim + 1) → ℝ |
              (fun i : Fin B.dim => z i.castSucc) ∈ B.dom ∧
              P_in (fun i => z i.castSucc) (z (Fin.last B.dim))})
            (hconn_in : ∀ x ∈ B.dom, IsConnected {t : ℝ | P_in x t})
            (sec : (Fin B.dim → ℝ) → ℝ)
            (hsec_cd : ContDiffOn ℝ 1 sec B.dom)
            (hsec_in : ∀ x ∈ B.dom, P_in x (sec x))
            (hsec_alg : ∀ (R : ℝ) (η : ℝ → (Fin B.dim → ℝ)), 1 ≤ R → (∀ u > R, η u ∈ B.dom) →
              (∀ l : Fin d, IsAlgFn R (fun u => B.param (η u) l)) →
              ∃ R' ≥ R, IsAlgFn R' (fun u => sec (η u))) : AlgCell (d + 1) :=
          { dim := B.dim + 1
            dom := {z | (fun i : Fin B.dim => z i.castSucc) ∈ B.dom ∧
              P_in (fun i => z i.castSucc) (z (Fin.last B.dim))}
            dom_open := hopen_in
            dom_conn := by
              let S := {z : Fin (B.dim + 1) → ℝ | (fun i : Fin B.dim => z i.castSucc) ∈ B.dom ∧
                P_in (fun i => z i.castSucc) (z (Fin.last B.dim))}
              let secV (x : Fin B.dim → ℝ) : Fin (B.dim + 1) → ℝ := Fin.snoc x (sec x)
              have hsec_mem (x : Fin B.dim → ℝ) (hx : x ∈ B.dom) : secV x ∈ S :=
                ⟨by simpa [secV] using hx, by simpa [secV] using hsec_in x hx⟩
              have hsec_conn : IsConnected (secV '' B.dom) :=
                B.dom_conn.image secV (continuousOn_pi.mpr fun i => by
                  cases i using Fin.lastCases with
                  | last => simpa [secV] using hsec_cd.continuousOn
                  | cast l => simpa [secV] using (continuous_apply l).continuousOn)
              refine ⟨?_, isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
              · obtain ⟨x₀, hx₀⟩ := B.dom_conn.nonempty
                exact ⟨secV x₀, hsec_mem x₀ hx₀⟩
              · intro U V hUo hVo hcov hdisj
                by_contra hnot
                have hnotU : ∃ zU ∈ S, zU ∉ U := by
                  by_contra h; push Not at h; exact hnot (Or.inl h)
                have hnotV : ∃ zV ∈ S, zV ∉ V := by
                  by_contra h; push Not at h; exact hnot (Or.inr h)
                obtain ⟨zU, hzUS, hzUnU⟩ := hnotU
                obtain ⟨zV, hzVS, hzVnV⟩ := hnotV
                have hzUV : zU ∈ V := (hcov hzUS).resolve_left hzUnU
                have hzVU : zV ∈ U := (hcov hzVS).resolve_right hzVnV
                have hseg_in {z : Fin (B.dim + 1) → ℝ} (hz : z ∈ S) :
                    (z ∈ U → secV (fun i => z i.castSucc) ∈ U) ∧ (z ∈ V → secV (fun i => z i.castSucc) ∈ V) := by
                  let x : Fin B.dim → ℝ := fun i => z i.castSucc
                  let seg (t : ℝ) : Fin (B.dim + 1) → ℝ := Fin.snoc x t
                  have hsub : seg '' {t : ℝ | P_in x t} ⊆ S := by
                    rintro _ ⟨t, ht, rfl⟩
                    exact ⟨by simpa [seg, x] using hz.1, by simpa [seg, x] using ht⟩
                  have hconn_seg : IsConnected (seg '' {t : ℝ | P_in x t}) :=
                    (hconn_in x hz.1).image seg (continuous_pi fun i => by
                      cases i using Fin.lastCases with
                      | last =>
                        exact continuous_id.congr fun t => (Fin.snoc_last (α := fun _ => ℝ) t x).symm
                      | cast l =>
                        exact (continuous_const (y := x l)).congr fun t => (Fin.snoc_castSucc (α := fun _ => ℝ) t x l).symm).continuousOn
                  have hz_seg : z ∈ seg '' {t : ℝ | P_in x t} :=
                    ⟨z (Fin.last B.dim), hz.2, funext fun i => by
                      cases i using Fin.lastCases with
                      | last => exact Fin.snoc_last (α := fun _ => ℝ) _ x
                      | cast l => exact Fin.snoc_castSucc (α := fun _ => ℝ) _ x l⟩
                  have hsec_seg : secV x ∈ seg '' {t : ℝ | P_in x t} :=
                    ⟨sec x, hsec_in x hz.1, rfl⟩
                  have hdisj_seg : seg '' {t : ℝ | P_in x t} ∩ (U ∩ V) = ∅ :=
                    Set.eq_empty_of_subset_empty ((Set.inter_subset_inter_left _ hsub).trans hdisj.le)
                  have hnot_both {w : Fin (B.dim + 1) → ℝ} (hwS : w ∈ S) (hwU : w ∈ U) (hwV : w ∈ V) : False :=
                    Set.eq_empty_iff_forall_notMem.mp hdisj w ⟨hwS, hwU, hwV⟩
                  rcases isPreconnected_iff_subset_of_disjoint.mp hconn_seg.isPreconnected U V hUo hVo
                    (hsub.trans hcov) hdisj_seg with hU | hV
                  · exact ⟨fun _ => hU hsec_seg, fun hzV => False.elim (hnot_both hz (hU hz_seg) hzV)⟩
                  · exact ⟨fun hzU => False.elim (hnot_both hz hzU (hV hz_seg)), fun _ => hV hsec_seg⟩
                have hsec_sub : secV '' B.dom ⊆ S := by rintro _ ⟨x, hx, rfl⟩; exact hsec_mem x hx
                have hdisj_sec : secV '' B.dom ∩ (U ∩ V) = ∅ :=
                  Set.eq_empty_of_subset_empty ((Set.inter_subset_inter_left _ hsec_sub).trans hdisj.le)
                have hnot_both {w : Fin (B.dim + 1) → ℝ} (hwS : w ∈ S) (hwU : w ∈ U) (hwV : w ∈ V) : False :=
                  Set.eq_empty_iff_forall_notMem.mp hdisj w ⟨hwS, hwU, hwV⟩
                rcases isPreconnected_iff_subset_of_disjoint.mp hsec_conn.isPreconnected U V hUo hVo
                  (hsec_sub.trans hcov) hdisj_sec with hU | hV
                · exact hnot_both (hsec_mem _ hzUS.1) (hU ⟨_, hzUS.1, rfl⟩) ((hseg_in hzUS).2 hzUV)
                · exact hnot_both (hsec_mem _ hzVS.1) ((hseg_in hzVS).1 hzVU) (hV ⟨_, hzVS.1, rfl⟩)
            param := fun z => Fin.snoc (α := fun _ => ℝ) (B.param fun i => z i.castSucc) (z (Fin.last B.dim))
            param_cd := contDiffOn_pi.mpr fun i => by
              cases i using Fin.lastCases with
              | last =>
                have hfl : (fun z : Fin (B.dim + 1) → ℝ =>
                    Fin.snoc (α := fun _ => ℝ) (B.param fun i => z i.castSucc) (z (Fin.last B.dim)) (Fin.last d)) =
                    (fun z => z (Fin.last B.dim)) :=
                  funext fun z => Fin.snoc_last (α := fun _ => ℝ) (z (Fin.last B.dim)) _
                rw [hfl]; exact (contDiff_apply ℝ ℝ (Fin.last B.dim)).contDiffOn
              | cast l =>
                have hfl : (fun z : Fin (B.dim + 1) → ℝ =>
                    Fin.snoc (α := fun _ => ℝ) (B.param fun i => z i.castSucc) (z (Fin.last B.dim)) l.castSucc) =
                    (fun z => B.param (fun i => z i.castSucc) l) :=
                  funext fun z => Fin.snoc_castSucc (α := fun _ => ℝ) (z (Fin.last B.dim)) _ l
                rw [hfl]
                exact (contDiff_apply ℝ ℝ l).comp_contDiffOn
                  (B.param_cd.comp (contDiffOn_pi.mpr fun j => (contDiff_apply ℝ ℝ j.castSucc).contDiffOn)
                    fun z hz => hz.1)
            ray_lift := fun _ hunb => by
              obtain ⟨R, η, hR1, hη_mem, hη_diff, hη_0, hη_alg⟩ :=
                B.ray_lift (Nat.succ_pos m') (fun M => by
                  obtain ⟨z, hz, hgt⟩ := hunb M
                  exact ⟨fun i => z i.castSucc, hz.1, by simpa using hgt⟩)
              obtain ⟨R', hRR', hsec_a⟩ := hsec_alg R η hR1 hη_mem hη_alg
              let η' (u : ℝ) : Fin (B.dim + 1) → ℝ := Fin.snoc (η u) (sec (η u))
              refine ⟨R', η', hR1.trans hRR', ?_, ?_, ?_, ?_⟩
              · intro u hu
                have hm := hη_mem u (hRR'.trans_lt hu)
                exact ⟨by simpa [η'] using hm, by simpa [η'] using hsec_in (η u) hm⟩
              · refine differentiableOn_pi.mpr fun i => ?_
                cases i using Fin.lastCases with
                | last =>
                  have hfl : (fun u : ℝ => η' u (Fin.last B.dim)) = (fun u => sec (η u)) :=
                    funext fun u => Fin.snoc_last _ _
                  rw [hfl]
                  intro u hu
                  exact ((hsec_cd.differentiableOn (by norm_num)).differentiableAt
                    (B.dom_open.mem_nhds (hη_mem u (hRR'.trans_lt hu)))).comp u
                    (hη_diff.differentiableAt (isOpen_Ioi.mem_nhds (hRR'.trans_lt hu)))
                  |>.differentiableWithinAt
                | cast l =>
                  simpa [η'] using (differentiableOn_pi.mp hη_diff l).mono (Set.Ioi_subset_Ioi hRR')
              · intro u hu; simpa [η'] using hη_0 u (hRR'.trans_lt hu)
              · intro i
                cases i using Fin.lastCases with
                | last => simpa [η'] using hsec_a
                | cast l => simpa [η'] using (hη_alg l).mono hRR' }
        have hξ_alg (j : Fin r) (R : ℝ) (η : ℝ → (Fin B.dim → ℝ)) (_hR1 : 1 ≤ R)
            (hη_mem : ∀ u > R, η u ∈ B.dom)
            (hη_alg : ∀ l : Fin d, IsAlgFn R (fun u => B.param (η u) l)) :
            ∃ R' ≥ R, IsAlgFn R' (fun u => ξ j (η u)) :=
          isAlgFn_of_mvpoly_root (splitLast d (P_of j)) (d_of j)
            (fun l u => B.param (η u) l) (fun u => ξ j (η u))
            hη_alg (fun u hu => hξ_zero j (η u) (hη_mem u hu))
            (fun l hl u hu => by
              have h0 := Polynomial.coeff_eq_zero_of_natDegree_lt ((hξ_deg j (η u) (hη_mem u hu)).symm ▸ hl)
              simpa [specPoly, Polynomial.coeff_map] using h0)
            (fun u hu => by simpa [specPoly, Polynomial.coeff_map] using hξ_lc j (η u) (hη_mem u hu))
        have hproj_cont : Continuous (fun w : Fin (B.dim + 1) → ℝ => fun i : Fin B.dim => w i.castSucc) :=
          continuous_pi fun i => continuous_apply i.castSucc
        have hopen_lt_fn (f : (Fin B.dim → ℝ) → ℝ) (hf : ContinuousOn f B.dom) :
            IsOpen {z : Fin (B.dim + 1) → ℝ | (fun i : Fin B.dim => z i.castSucc) ∈ B.dom ∧
              f (fun i => z i.castSucc) < z (Fin.last B.dim)} := by
          rw [isOpen_iff_mem_nhds]
          intro z ⟨hzB, hzlt⟩
          have hf_at : ContinuousAt (fun w : Fin (B.dim + 1) → ℝ => f (fun i => w i.castSucc)) z :=
            (hf.continuousAt (B.dom_open.mem_nhds hzB)).comp hproj_cont.continuousAt
          exact (hproj_cont.continuousAt.eventually (B.dom_open.mem_nhds hzB)).and
            (((continuousAt_apply (Fin.last B.dim) z).sub hf_at).eventually
              (Ioi_mem_nhds (sub_pos.mpr hzlt)) |>.mono fun w hw => sub_pos.mp hw)
        have hopen_gt_fn (f : (Fin B.dim → ℝ) → ℝ) (hf : ContinuousOn f B.dom) :
            IsOpen {z : Fin (B.dim + 1) → ℝ | (fun i : Fin B.dim => z i.castSucc) ∈ B.dom ∧
              z (Fin.last B.dim) < f (fun i => z i.castSucc)} := by
          rw [isOpen_iff_mem_nhds]
          intro z ⟨hzB, hzlt⟩
          have hf_at : ContinuousAt (fun w : Fin (B.dim + 1) → ℝ => f (fun i => w i.castSucc)) z :=
            (hf.continuousAt (B.dom_open.mem_nhds hzB)).comp hproj_cont.continuousAt
          exact (hproj_cont.continuousAt.eventually (B.dom_open.mem_nhds hzB)).and
            ((hf_at.sub (continuousAt_apply (Fin.last B.dim) z)).eventually
              (Ioi_mem_nhds (sub_pos.mpr hzlt)) |>.mono fun w hw => sub_pos.mp hw)
        -- On any fiber avoiding all `ξ j x`, `P` has constant sign!
        have hband_cs (P_in : (Fin B.dim → ℝ) → ℝ → Prop)
            (hopen_in : IsOpen {z : Fin (B.dim + 1) → ℝ |
              (fun i : Fin B.dim => z i.castSucc) ∈ B.dom ∧
              P_in (fun i => z i.castSucc) (z (Fin.last B.dim))})
            (hconn_in : ∀ x ∈ B.dom, IsConnected {t : ℝ | P_in x t})
            (sec : (Fin B.dim → ℝ) → ℝ)
            (hsec_cd : ContDiffOn ℝ 1 sec B.dom)
            (hsec_in : ∀ x ∈ B.dom, P_in x (sec x))
            (hsec_alg : ∀ (R : ℝ) (η : ℝ → (Fin B.dim → ℝ)), 1 ≤ R → (∀ u > R, η u ∈ B.dom) →
              (∀ l : Fin d, IsAlgFn R (fun u => B.param (η u) l)) →
              ∃ R' ≥ R, IsAlgFn R' (fun u => sec (η u)))
            (havoid : ∀ x ∈ B.dom, ∀ t, P_in x t → ∀ j, t ≠ ξ j x)
            (P : MvPolynomial (Fin (d + 1)) ℝ) (hP : P ∈ Ps) :
            ConstSignOn P (mkFiber P_in hopen_in hconn_in sec hsec_cd hsec_in hsec_alg).carrier := by
          let C := mkFiber P_in hopen_in hconn_in sec hsec_cd hsec_in hsec_alg
          have hC_conn : IsConnected C.carrier := C.dom_conn.image C.param C.param_cd.continuousOn
          by_cases h0 : ∃ z ∈ C.dom, MvPolynomial.eval (C.param z) P = 0
          · left
            obtain ⟨z₀, hz₀, hev0⟩ := h0
            rintro _ ⟨z, hz, rfl⟩
            exact hzero_avoid P hP _ hz₀.1 _ (havoid _ hz₀.1 _ hz₀.2) hev0 _ hz.1 _
          · push Not at h0
            exact constSignOn_of_ne_zero_of_isConnected P hC_conn (by rintro _ ⟨z, hz, rfl⟩; exact h0 z hz)
        by_cases hr0 : r = 0
        · -- No roots at all: single fiber cell `univ`!
          have hC_open : IsOpen {z : Fin (B.dim + 1) → ℝ |
              (fun i : Fin B.dim => z i.castSucc) ∈ B.dom ∧ True} := by
            have h := B.dom_open.preimage hproj_cont
            simpa [Set.preimage] using h
          let C_all := mkFiber (fun _ _ => True) hC_open
            (fun _ _ => isConnected_univ) (fun _ => 0) contDiffOn_const
            (fun _ _ => trivial) (fun R _ _ _ _ => ⟨R, le_rfl, (isAlgFn_const 0).mono (by linarith)⟩)
          refine ⟨[C_all], ?_, ?_⟩
          · rintro _ ⟨x, hx, rfl⟩ y
            exact ⟨C_all, List.mem_singleton_self _, Fin.snoc x y, ⟨by simpa using hx, trivial⟩, by simp [C_all, mkFiber]⟩
          · intro C hC P hP
            rw [List.mem_singleton.mp hC]
            exact hband_cs (fun _ _ => True) hC_open
              (fun _ _ => isConnected_univ) (fun _ => 0) contDiffOn_const
              (fun _ _ => trivial) (fun R _ _ _ _ => ⟨R, le_rfl, (isAlgFn_const 0).mono (by linarith)⟩)
              (fun _ _ _ _ j => (Nat.not_lt_zero j.val (hr0 ▸ j.2)).elim) P hP
        · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
          let hopenB := hopen_gt_fn (ξ ⟨0, hr_pos⟩) (hξ_cd ⟨0, hr_pos⟩).continuousOn
          let hconnB : ∀ x ∈ B.dom, IsConnected {t : ℝ | t < ξ ⟨0, hr_pos⟩ x} :=
            fun x _ => isConnected_Iio (a := ξ ⟨0, hr_pos⟩ x)
          let hcdB : ContDiffOn ℝ 1 (fun x => ξ ⟨0, hr_pos⟩ x - 1) B.dom :=
            (hξ_cd ⟨0, hr_pos⟩).sub contDiffOn_const
          let hinB : ∀ x ∈ B.dom, ξ ⟨0, hr_pos⟩ x - 1 < ξ ⟨0, hr_pos⟩ x := fun _ _ => by linarith
          let halgB : ∀ (R : ℝ) (η : ℝ → Fin B.dim → ℝ), 1 ≤ R → (∀ u > R, η u ∈ B.dom) →
              (∀ l : Fin d, IsAlgFn R (fun u => B.param (η u) l)) →
              ∃ R' ≥ R, IsAlgFn R' (fun u => ξ ⟨0, hr_pos⟩ (η u) - 1) := by
            intro R η hR1 hηm hηa
            obtain ⟨R1, hRR1, h1⟩ := hξ_alg ⟨0, hr_pos⟩ R η hR1 hηm hηa
            obtain ⟨R2, h2⟩ := isAlgFn_sub h1 (isAlgFn_const 1)
            exact ⟨max R1 R2, hRR1.trans (le_max_left _ _), h2.mono (le_max_right _ _)⟩
          let mkBelow := mkFiber (fun x t => t < ξ ⟨0, hr_pos⟩ x)
            hopenB hconnB (fun x => ξ ⟨0, hr_pos⟩ x - 1) hcdB hinB halgB
          let hopenA := hopen_lt_fn (ξ ⟨r - 1, Nat.sub_lt hr_pos one_pos⟩) (hξ_cd ⟨r - 1, Nat.sub_lt hr_pos one_pos⟩).continuousOn
          let hconnA : ∀ x ∈ B.dom, IsConnected {t : ℝ | ξ ⟨r - 1, Nat.sub_lt hr_pos one_pos⟩ x < t} :=
            fun x _ => isConnected_Ioi (a := ξ ⟨r - 1, Nat.sub_lt hr_pos one_pos⟩ x)
          let hcdA : ContDiffOn ℝ 1 (fun x => ξ ⟨r - 1, Nat.sub_lt hr_pos one_pos⟩ x + 1) B.dom :=
            (hξ_cd ⟨r - 1, Nat.sub_lt hr_pos one_pos⟩).add contDiffOn_const
          let hinA : ∀ x ∈ B.dom, ξ ⟨r - 1, Nat.sub_lt hr_pos one_pos⟩ x < ξ ⟨r - 1, Nat.sub_lt hr_pos one_pos⟩ x + 1 :=
            fun _ _ => by linarith
          let halgA : ∀ (R : ℝ) (η : ℝ → Fin B.dim → ℝ), 1 ≤ R → (∀ u > R, η u ∈ B.dom) →
              (∀ l : Fin d, IsAlgFn R (fun u => B.param (η u) l)) →
              ∃ R' ≥ R, IsAlgFn R' (fun u => ξ ⟨r - 1, Nat.sub_lt hr_pos one_pos⟩ (η u) + 1) := by
            intro R η hR1 hηm hηa
            obtain ⟨R1, hRR1, h1⟩ := hξ_alg ⟨r - 1, Nat.sub_lt hr_pos one_pos⟩ R η hR1 hηm hηa
            obtain ⟨R2, h2⟩ := isAlgFn_add h1 (isAlgFn_const 1)
            exact ⟨max R1 R2, hRR1.trans (le_max_left _ _), h2.mono (le_max_right _ _)⟩
          let mkAbove := mkFiber (fun x t => ξ ⟨r - 1, Nat.sub_lt hr_pos one_pos⟩ x < t)
            hopenA hconnA (fun x => ξ ⟨r - 1, Nat.sub_lt hr_pos one_pos⟩ x + 1) hcdA hinA halgA
          let mkBetween_cs (j : Fin (r - 1)) :
              {C : AlgCell (d + 1) //
                (∀ x ∈ B.dom, ∀ t : ℝ,
                  ξ ⟨j.val, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ x < t →
                  t < ξ ⟨j.val + 1, Nat.add_lt_of_lt_sub j.2⟩ x →
                  Fin.snoc (B.param x) t ∈ C.carrier) ∧
                (∀ P ∈ Ps, ConstSignOn P C.carrier)} := by
            let j1 : Fin r := ⟨j.val, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩
            let j2 : Fin r := ⟨j.val + 1, Nat.add_lt_of_lt_sub j.2⟩
            have hopenM : IsOpen {z : Fin (B.dim + 1) → ℝ |
                (fun i : Fin B.dim => z i.castSucc) ∈ B.dom ∧
                ξ j1 (fun i => z i.castSucc) < z (Fin.last B.dim) ∧
                z (Fin.last B.dim) < ξ j2 (fun i => z i.castSucc)} := by
              have h1 := hopen_lt_fn (ξ j1) (hξ_cd j1).continuousOn
              have h2 := hopen_gt_fn (ξ j2) (hξ_cd j2).continuousOn
              convert h1.inter h2 using 1
              ext z; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
            have hconnM : ∀ x ∈ B.dom, IsConnected {t : ℝ | ξ j1 x < t ∧ t < ξ j2 x} :=
              fun x hx => isConnected_Ioo (hξ_sm x hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
            have hcdM := ((hξ_cd j1).add (hξ_cd j2)).div_const 2
            have hinM : ∀ x ∈ B.dom, ξ j1 x < (ξ j1 x + ξ j2 x) / 2 ∧ (ξ j1 x + ξ j2 x) / 2 < ξ j2 x :=
              fun x hx => by
                have hlt : ξ j1 x < ξ j2 x := hξ_sm x hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
                constructor <;> linarith
            have halgM : ∀ (R : ℝ) (η : ℝ → Fin B.dim → ℝ), 1 ≤ R → (∀ u > R, η u ∈ B.dom) →
                (∀ l : Fin d, IsAlgFn R (fun u => B.param (η u) l)) →
                ∃ R' ≥ R, IsAlgFn R' (fun u => (ξ j1 (η u) + ξ j2 (η u)) / 2) := by
              intro R η hR1 hηm hηa
              obtain ⟨R1, hRR1, h1⟩ := hξ_alg j1 R η hR1 hηm hηa
              obtain ⟨R2, hRR2, h2⟩ := hξ_alg j2 R η hR1 hηm hηa
              obtain ⟨R3, h3⟩ := isAlgFn_add h1 h2
              obtain ⟨R4, h4⟩ := isAlgFn_div_const h3 2
              exact ⟨max (max R1 R2) R4, hRR1.trans ((le_max_left _ _).trans (le_max_left _ _)),
                h4.mono (le_max_right _ _)⟩
            refine ⟨mkFiber (fun x t => ξ j1 x < t ∧ t < ξ j2 x) hopenM hconnM
              (fun x => (ξ j1 x + ξ j2 x) / 2) hcdM hinM halgM, ?_, ?_⟩
            · intro x hx t h1 h2
              exact ⟨Fin.snoc x t, ⟨by simpa using hx, by simpa using h1, by simpa using h2⟩,
                by simp [mkFiber]⟩
            · intro P hP
              exact hband_cs (fun x t => ξ j1 x < t ∧ t < ξ j2 x) hopenM hconnM
                (fun x => (ξ j1 x + ξ j2 x) / 2) hcdM hinM halgM (fun x hx t ht k => by
                  by_cases h1 : k.val ≤ j.val
                  · have hle : k ≤ j1 := h1
                    have := (hξ_sm x hx).monotone hle
                    linarith [ht.1]
                  · have hle : j2 ≤ k := Fin.mk_le_of_le_val (by omega)
                    have := (hξ_sm x hx).monotone hle
                    linarith [ht.2]) P hP
          let liftCells := mkBelow :: mkAbove ::
            (List.ofFn mkGraph ++ List.ofFn fun j => (mkBetween_cs j).1)
          refine ⟨liftCells, ?_, ?_⟩
          · rintro _ ⟨x, hx, rfl⟩ y
            by_cases hm : ∃ j : Fin r, y = ξ j x
            · obtain ⟨j, rfl⟩ := hm
              refine ⟨mkGraph j, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))), x, hx, rfl⟩
            · push Not at hm
              by_cases hlt0 : y < ξ ⟨0, hr_pos⟩ x
              · exact ⟨mkBelow, List.mem_cons_self, Fin.snoc x y, ⟨by simpa using hx, by simpa using hlt0⟩,
                  by simp [mkBelow, mkFiber]⟩
              · by_cases hgt : ξ ⟨r - 1, by omega⟩ x < y
                · exact ⟨mkAbove, List.mem_cons_of_mem _ List.mem_cons_self, Fin.snoc x y,
                    ⟨by simpa using hx, by simpa using hgt⟩, by simp [mkAbove, mkFiber]⟩
                · push Not at hlt0 hgt
                  let S := Finset.univ.filter fun j : Fin r => ξ j x < y
                  have hSne : S.Nonempty := ⟨⟨0, hr_pos⟩, Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, lt_of_le_of_ne hlt0 (hm _).symm⟩⟩
                  let j := S.max' hSne
                  have hj_lt : ξ j x < y := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
                  have hj_last : j.val < r - 1 := by
                    by_contra hge
                    have hjeq : j = ⟨r - 1, Nat.sub_lt hr_pos one_pos⟩ :=
                      Fin.ext (by change j.val = r - 1; omega)
                    rw [hjeq] at hj_lt; linarith
                  have hsucc : y < ξ ⟨j.val + 1, by omega⟩ x := by
                    by_contra! hle
                    have hmem' : (⟨j.val + 1, by omega⟩ : Fin r) ∈ S :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hle (hm _).symm⟩
                    have := Finset.le_max' S _ hmem'
                    have : j.val + 1 ≤ j.val := this
                    omega
                  exact ⟨(mkBetween_cs ⟨j.val, hj_last⟩).1,
                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨⟨j.val, hj_last⟩, rfl⟩))),
                    (mkBetween_cs ⟨j.val, hj_last⟩).2.1 x hx y hj_lt hsucc⟩
          · intro C hC P hP
            rcases List.mem_cons.mp hC with rfl | hC
            · exact hband_cs (fun x t => t < ξ ⟨0, hr_pos⟩ x) hopenB hconnB
                (fun x => ξ ⟨0, hr_pos⟩ x - 1) hcdB hinB halgB (fun x hx t ht j => by
                  have := (hξ_sm x hx).monotone (show (⟨0, hr_pos⟩ : Fin r) ≤ j from Nat.zero_le _)
                  linarith [show t < ξ ⟨0, hr_pos⟩ x from ht]) P hP
            · rcases List.mem_cons.mp hC with rfl | hC
              · exact hband_cs (fun x t => ξ ⟨r - 1, Nat.sub_lt hr_pos one_pos⟩ x < t) hopenA hconnA
                  (fun x => ξ ⟨r - 1, Nat.sub_lt hr_pos one_pos⟩ x + 1) hcdA hinA halgA (fun x hx t ht j => by
                    have hle : j ≤ ⟨r - 1, Nat.sub_lt hr_pos one_pos⟩ := Nat.le_sub_one_of_lt j.2
                    have := (hξ_sm x hx).monotone hle
                    linarith [show ξ ⟨r - 1, Nat.sub_lt hr_pos one_pos⟩ x < t from ht]) P hP
              · rcases List.mem_append.mp hC with hgr | hbt
                · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hgr
                  have hcar : (mkGraph j).carrier = {p | ∃ x ∈ B.dom, p = Fin.snoc (B.param x) (ξ j x)} := by
                    ext p; simp [mkGraph, AlgCell.carrier, eq_comm]
                  rw [hcar]
                  exact hcs_graph P hP j
                · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hbt
                  exact (mkBetween_cs j).2.2 P hP
      choose liftOf hlift_cov hlift_cs using fun B : {B // B ∈ baseCells} => hlift B.1 B.2
      refine ⟨baseCells.attach.flatMap liftOf, ?_, ?_⟩
      · intro p
        let x : Fin d → ℝ := fun i => p i.castSucc
        let y : ℝ := p (Fin.last d)
        obtain ⟨B, hB, hxB⟩ := hcov x
        obtain ⟨C, hC, hpC⟩ := hlift_cov ⟨B, hB⟩ x hxB y
        have hpeq : Fin.snoc (α := fun _ => ℝ) x y = p := funext fun i => by
          cases i using Fin.lastCases with
          | last => exact Fin.snoc_last (α := fun _ => ℝ) y x
          | cast l => exact Fin.snoc_castSucc (α := fun _ => ℝ) y x l
        rw [hpeq] at hpC
        exact ⟨C, List.mem_flatMap.mpr ⟨⟨B, hB⟩, List.mem_attach _ _, hC⟩, hpC⟩
      · intro C hC P hP
        obtain ⟨B, _, hCB⟩ := List.mem_flatMap.mp hC
        exact hlift_cs B C hCB P hP

end CommonDelin

/-! #### 5.6 Curve Extraction for the Escalating Flag System -/

section CurveExtract

open Filter Polynomial
open scoped BigOperators Topology
open OMA.MO53609.CAD OMA.MO53609.AlgSylvester OMA.MO53609.AlgSylvester.Germ OMA.MO53609.Delin

/-- Extract an escalating differentiable algebraic curve from a flag of polynomial solutions. -/
theorem extract_escalating_curve {d k : ℕ}
    (v : Fin k → Fin d → ℝ) (c : Fin d → ℝ)
    (polys : List (MvPolynomial (Fin d) ℝ))
    (hflag : ∀ T : ℝ, 1 < T →
      ∃ (x : Fin d → ℝ) (t : Fin k → ℝ),
        (∀ P ∈ polys, MvPolynomial.eval x P = 0) ∧
        (∑ l, (x l - c l - ∑ i, t i * v i l) ^ 2) < (1 / T) ^ 2 ∧
        (∀ i, T < t i) ∧
        ∀ i j : Fin k, i.val + 1 = j.val → T * t j < t i) :
    ∃ (R : ℝ) (x : ℝ → Fin d → ℝ) (t : Fin k → ℝ → ℝ),
      1 ≤ R ∧
      (∀ i, DifferentiableOn ℝ (t i) (Set.Ioi R)) ∧
      (∀ i, IsAlgFn R (t i)) ∧
      (∀ u > R, ∀ P ∈ polys, MvPolynomial.eval (x u) P = 0) ∧
      (∀ u > R, (∑ l, (x u l - c l - ∑ i, t i u * v i l) ^ 2) < (1 / u) ^ 2) ∧
      (∀ u > R, ∀ i, u < t i u) ∧
      (∀ u > R, ∀ i j : Fin k, i.val + 1 = j.val → u * t j u < t i u) := by
  classical
  let N := 1 + k + d
  have hN_pos : 1 ≤ N := by omega
  let idxT : Fin N := ⟨0, by omega⟩
  let idxt (i : Fin k) : Fin N := ⟨1 + i.val, by omega⟩
  let idxx (l : Fin d) : Fin N := ⟨1 + k + l.val, by omega⟩
  let xPart (p : Fin N → ℝ) : Fin d → ℝ := fun l => p (idxx l)
  -- Polynomials defining the flag set `W ⊆ ℝ^N`:
  let pT : MvPolynomial (Fin N) ℝ := MvPolynomial.X idxT - 1
  let pErr : MvPolynomial (Fin N) ℝ :=
    1 - (MvPolynomial.X idxT) ^ 2 *
      ∑ l : Fin d, (MvPolynomial.X (idxx l) - MvPolynomial.C (c l) -
        ∑ i : Fin k, MvPolynomial.X (idxt i) * MvPolynomial.C (v i l)) ^ 2
  let pLow (i : Fin k) : MvPolynomial (Fin N) ℝ := MvPolynomial.X (idxt i) - MvPolynomial.X idxT
  let pGap (p : Fin k × Fin k) : MvPolynomial (Fin N) ℝ :=
    MvPolynomial.X (idxt p.1) - MvPolynomial.X idxT * MvPolynomial.X (idxt p.2)
  let pSys (P : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin N) ℝ := MvPolynomial.rename idxx P
  let Ps : Finset (MvPolynomial (Fin N) ℝ) :=
    {pT, pErr} ∪
    (Finset.univ.image pLow) ∪
    ((Finset.univ.filter fun p : Fin k × Fin k => p.1.val + 1 = p.2.val).image pGap) ∪
    (polys.toFinset.image pSys)
  obtain ⟨cells, hcov, hcs⟩ := cad_exists N hN_pos Ps
  -- Define the flag predicate `inW p`.
  let inW (p : Fin N → ℝ) : Prop :=
    0 < MvPolynomial.eval p pT ∧
    0 < MvPolynomial.eval p pErr ∧
    (∀ i : Fin k, 0 < MvPolynomial.eval p (pLow i)) ∧
    (∀ i j : Fin k, i.val + 1 = j.val → 0 < MvPolynomial.eval p (pGap (i, j))) ∧
    (∀ P ∈ polys, MvPolynomial.eval p (pSys P) = 0)
  -- Since `cells` is finite and `W` contains points with arbitrarily large `T`,
  -- some cell `C ∈ cells` meets `W` AND has unbounded `T`-projection!
  have hex_cell : ∃ C ∈ cells,
      (∃ p ∈ C.carrier, inW p) ∧ (∀ M : ℝ, ∃ y ∈ C.dom, M < C.param y idxT) := by
    by_contra hno
    push Not at hno
    have hbd (C : AlgCell N) (hC : C ∈ cells) : ∃ M : ℝ, ∀ p ∈ C.carrier, inW p → p idxT ≤ M := by
      by_cases hmeet : ∃ p ∈ C.carrier, inW p
      · obtain ⟨M, hM⟩ := hno C hC hmeet
        refine ⟨M, fun _ ⟨y, hy, heq⟩ _ => ?_⟩
        rw [← heq]; exact hM y hy
      · exact ⟨0, fun p hp hW => (hmeet ⟨p, hp, hW⟩).elim⟩
    choose M_of hM_of using fun i : Fin cells.length => hbd cells[i] (List.getElem_mem i.2)
    let M_tot : ℝ := 1 + ∑ i : Fin cells.length, |M_of i|
    have hT_gt : 1 < M_tot + 1 := by
      have : 0 ≤ ∑ i : Fin cells.length, |M_of i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    obtain ⟨x, t, hx_sys, hx_err, hx_low, hx_gap⟩ := hflag (M_tot + 1) hT_gt
    let p : Fin N → ℝ := fun q =>
      if h0 : q.val = 0 then M_tot + 1
      else if h1 : q.val < 1 + k then t ⟨q.val - 1, by omega⟩
      else x ⟨q.val - (1 + k), by omega⟩
    have hpT : p idxT = M_tot + 1 := by simp [p, idxT]
    have hpt (i : Fin k) : p (idxt i) = t i := by
      simp [p, idxt, show 1 + i.val < 1 + k by omega]
    have hpx (l : Fin d) : p (idxx l) = x l := by
      simp [p, idxx, show ¬(1 + k + l.val < 1 + k) by omega]
    have hpW : inW p := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [pT, map_sub, MvPolynomial.eval_X, map_one, hpT]; linarith
      · simp only [pErr, map_sub, map_one, map_mul, map_pow, MvPolynomial.eval_X,
          map_sum, MvPolynomial.eval_C, hpT, hpt, hpx]
        have hTpos : 0 < M_tot + 1 := by linarith
        have hx_err' : ∑ l, (x l - c l - ∑ i, t i * v i l) ^ 2 < 1 / (M_tot + 1) ^ 2 := by
          simpa [one_div, inv_pow] using hx_err
        have hmul := (lt_div_iff₀ (sq_pos_of_pos hTpos)).mp hx_err'
        linarith
      · intro i; simp only [pLow, map_sub, MvPolynomial.eval_X, hpt, hpT]; linarith [hx_low i]
      · intro i j hij; simp only [pGap, map_sub, map_mul, MvPolynomial.eval_X, hpt, hpT]
        linarith [hx_gap i j hij]
      · intro P hP
        simp only [pSys, MvPolynomial.eval_rename]
        rw [show p ∘ idxx = x from funext hpx]
        exact hx_sys P hP
    obtain ⟨C, hC, hpC⟩ := hcov p
    obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hC
    have hle := hM_of ⟨idx, hidx_lt⟩ p hpC hpW
    have habs : M_of ⟨idx, hidx_lt⟩ ≤ ∑ i : Fin cells.length, |M_of i| :=
      (le_abs_self _).trans (Finset.single_le_sum (s := Finset.univ)
        (f := fun i : Fin cells.length => |M_of i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ (⟨idx, hidx_lt⟩ : Fin cells.length)))
    linarith [hpT]
  obtain ⟨C, hC, ⟨p₀, hp₀, hp₀W⟩, hunb⟩ := hex_cell
  have hsub : ∀ p ∈ C.carrier, inW p := by
    intro p hp
    have hpos_of {Q : MvPolynomial (Fin N) ℝ} (hQ : Q ∈ Ps) (h0 : 0 < MvPolynomial.eval p₀ Q) :
        0 < MvPolynomial.eval p Q := by
      rcases hcs C hC Q hQ with hz | hpos | hn
      · exact (h0.ne' (hz p₀ hp₀)).elim
      · exact hpos p hp
      · exact (lt_asymm h0 (hn p₀ hp₀)).elim
    have hzero_of {Q : MvPolynomial (Fin N) ℝ} (hQ : Q ∈ Ps) (h0 : MvPolynomial.eval p₀ Q = 0) :
        MvPolynomial.eval p Q = 0 := by
      rcases hcs C hC Q hQ with hz | hpos | hn
      · exact hz p hp
      · exact ((hpos p₀ hp₀).ne' h0).elim
      · exact ((hn p₀ hp₀).ne h0).elim
    refine ⟨hpos_of (by simp [Ps]) hp₀W.1, hpos_of (by simp [Ps]) hp₀W.2.1,
      fun i => hpos_of (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))) (hp₀W.2.2.1 i),
      fun i j hij => hpos_of (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩)))
        (hp₀W.2.2.2.1 i j hij),
      fun P hP => hzero_of (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨P, List.mem_toFinset.mpr hP, rfl⟩)) (hp₀W.2.2.2.2 P hP)⟩
  obtain ⟨R, η, hR1, hη_mem, hη_diff, hη_0, hη_alg⟩ := C.ray_lift hN_pos hunb
  let x_c (u : ℝ) : Fin d → ℝ := fun l => C.param (η u) (idxx l)
  let t_c (i : Fin k) (u : ℝ) : ℝ := C.param (η u) (idxt i)
  refine ⟨R, x_c, t_c, hR1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i u hu
    have hcomp := ((contDiff_apply ℝ ℝ (idxt i)).comp_contDiffOn C.param_cd).differentiableOn (by norm_num)
    exact ((hcomp.differentiableAt (C.dom_open.mem_nhds (hη_mem u hu))).comp u
      (hη_diff.differentiableAt (isOpen_Ioi.mem_nhds hu))).differentiableWithinAt
  · intro i; exact hη_alg (idxt i)
  · intro u hu P hP
    have hW := hsub (C.param (η u)) ⟨η u, hη_mem u hu, rfl⟩
    have := hW.2.2.2.2 P hP
    simpa [pSys, MvPolynomial.eval_rename, x_c, Function.comp_def] using this
  · intro u hu
    have hW := hsub (C.param (η u)) ⟨η u, hη_mem u hu, rfl⟩
    have h2 := hW.2.1
    simp only [pErr, map_sub, map_one, map_mul, map_pow, MvPolynomial.eval_X,
      map_sum, MvPolynomial.eval_C, show C.param (η u) idxT = u from hη_0 u hu] at h2
    have hu_pos : 0 < u := by linarith
    have : ∑ l, (x_c u l - c l - ∑ i, t_c i u * v i l) ^ 2 < 1 / u ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hu_pos)]
      linarith
    simpa [one_div, inv_pow] using this
  · intro u hu i
    have hW := hsub (C.param (η u)) ⟨η u, hη_mem u hu, rfl⟩
    have h3 := hW.2.2.1 i
    simp only [pLow, map_sub, MvPolynomial.eval_X, show C.param (η u) idxT = u from hη_0 u hu] at h3
    change u < C.param (η u) (idxt i); linarith
  · intro u hu i j hij
    have hW := hsub (C.param (η u)) ⟨η u, hη_mem u hu, rfl⟩
    have h4 := hW.2.2.2.1 i j hij
    simp only [pGap, map_sub, map_mul, MvPolynomial.eval_X, show C.param (η u) idxT = u from hη_0 u hu] at h4
    change u * C.param (η u) (idxt j) < C.param (η u) (idxt i); linarith

end CurveExtract


section FinalSolution

open OMA.S_mo_53609 OMA.R_mo_53609_R1 Filter
open scoped BigOperators Topology

private noncomputable def codeToMvPoly (n : ℕ) (p : PolynomialCode) : MvPolynomial (Fin n) ℝ :=
  (p.map fun term =>
    MvPolynomial.C (coefficientValue term.2) *
      ∏ i : Fin n, (MvPolynomial.X i) ^ (term.1[i.val]?.getD 0)).sum

private lemma eval_codeToMvPoly {n : ℕ} (p : PolynomialCode) (x : Fin n → ℝ) :
    MvPolynomial.eval x (codeToMvPoly n p) = evaluate p x := by
  induction p with
  | nil => simp [codeToMvPoly, evaluate]
  | cons term rest ih =>
    simp only [codeToMvPoly, evaluate, List.map_cons, List.sum_cons, map_add, map_mul,
      MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X]
    congr 1

theorem OMA.solution : OMA.R_mo_53609_R1.H3 := by
  intro input k v c _hvalid _hk _hortho _hc_orth hflag hint hsep
  obtain ⟨ε, hε, hε_bd⟩ := hsep
  by_cases hk0 : k = 0
  · subst hk0
    have hz_ex (j : Fin input.1) : ∃ z : ℤ, c j = (z : ℝ) := by
      let e_j : Fin input.1 → ℤ := fun l => if l = j then 1 else 0
      obtain ⟨z, hz⟩ := hint e_j (fun i => Fin.elim0 i)
      refine ⟨z, ?_⟩
      simpa [e_j] using hz
    choose z hz using hz_ex
    let T : ℝ := max 2 (1 / ε + 1)
    have hT_gt1 : 1 < T := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    obtain ⟨x, t, hx_sys, hx_err, _, _⟩ := hflag T hT_gt1
    have hx_bd := hε_bd x hx_sys z
    have hsum_eq : ∑ l : Fin input.1, (x l - (z l : ℝ)) ^ 2 =
        ∑ l : Fin input.1, (x l - c l - ∑ i : Fin 0, t i * v i l) ^ 2 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [hz l]
    rw [hsum_eq] at hx_bd
    have hinv_lt : 1 / T < ε := by
      rw [div_lt_iff₀ (by linarith)]
      have h1 : 1 / ε < T := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      linarith [(div_lt_iff₀ hε).mp h1]
    have hsq_lt : (1 / T) ^ 2 < ε ^ 2 :=
      sq_lt_sq' (by linarith [div_pos one_pos (show 0 < T by linarith)]) hinv_lt
    exact (not_lt_of_ge hx_bd) (hx_err.trans hsq_lt)
  · let polys : List (MvPolynomial (Fin input.1) ℝ) := input.2.map (codeToMvPoly input.1)
    have hflag_mv : ∀ T : ℝ, 1 < T →
        ∃ (x : Fin input.1 → ℝ) (t : Fin k → ℝ),
          (∀ P ∈ polys, MvPolynomial.eval x P = 0) ∧
          (∑ l, (x l - c l - ∑ i, t i * v i l) ^ 2) < (1 / T) ^ 2 ∧
          (∀ i, T < t i) ∧
          ∀ i j : Fin k, i.val + 1 = j.val → T * t j < t i := by
      intro T hT
      obtain ⟨x, t, hsys, herr, hlow, hgap⟩ := hflag T hT
      refine ⟨x, t, ?_, herr, hlow, hgap⟩
      intro P hP
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hP
      rw [eval_codeToMvPoly]
      exact hsys p hp
    obtain ⟨R, x, t, hR1, ht_diff, ht_alg, hx_sys, hx_err, hx_low, hx_gap⟩ :=
      extract_escalating_curve v c polys hflag_mv
    have hgap_pow (u : ℝ) (hu : R < u) (i j : Fin k) (hij : i.val < j.val) :
        u ^ (j.val - i.val) * t j u < t i u := by
      have hu_pos : 0 < u := by linarith
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
      induction d generalizing i j with
      | zero =>
        have hstep : i.val + 1 = j.val := by omega
        have h1 : j.val - i.val = 1 := by omega
        rw [h1, pow_one]
        exact hx_gap u hu i j hstep
      | succ d ih =>
        let m : Fin k := ⟨i.val + 1, by omega⟩
        have hm_val : m.val = i.val + 1 := rfl
        have h1 : u * t m u < t i u := hx_gap u hu i m rfl
        have h2 : u ^ (j.val - m.val) * t j u < t m u := ih m j (by omega) (by omega)
        have h3 : j.val - i.val = 1 + (j.val - m.val) := by omega
        rw [h3, pow_add, pow_one, mul_assoc]
        exact (mul_lt_mul_of_pos_left h2 hu_pos).trans h1
    let R0 : ℝ := R + 1
    have ht_cont (i : Fin k) : ContinuousOn (t i) (Set.Ici R0) :=
      (ht_diff i).continuousOn.mono fun u hu => by
        change R < u
        have hu' : R + 1 ≤ u := hu
        linarith
    have ht_tend (i : Fin k) : Tendsto (t i) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ tendsto_id
      filter_upwards [eventually_gt_atTop R] with u hu
      exact (hx_low u hu i).le
    have ht_mono (i : Fin k) : ∃ R' ≥ R0, StrictMonoOn (t i) (Set.Ici R') := by
      have hdiff0 : DifferentiableOn ℝ (t i) (Set.Ioi R0) :=
        (ht_diff i).mono fun u hu => by
          change R < u
          have hu' : R + 1 < u := hu
          linarith
      obtain ⟨R', hRR', hsm⟩ := (ht_alg i).mono (show R ≤ R0 by linarith)
        |>.strictMonoOn_eventually hdiff0 (ht_tend i)
      exact ⟨R', hRR', hsm⟩
    have ht_inc (i j : Fin k) (hij : i.val < j.val) (M : ℝ) :
        ∃ R' ≥ R0, StrictMonoOn (fun u => t i u - M * t j u) (Set.Ici R') := by
      obtain ⟨R2, h2⟩ := OMA.MO53609.AlgSylvester.Germ.isAlgFn_mul
        (OMA.MO53609.AlgSylvester.Germ.isAlgFn_const M) (ht_alg j)
      obtain ⟨Rm, hRm⟩ := OMA.MO53609.AlgSylvester.Germ.isAlgFn_sub (ht_alg i) h2
      let R1 : ℝ := max R0 Rm
      have hdiff_ij : DifferentiableOn ℝ (fun u => t i u - M * t j u) (Set.Ioi R1) :=
        ((ht_diff i).mono fun u hu => by
          change R < u
          have : R + 1 ≤ R1 := le_max_left _ _
          have : R1 < u := hu
          linarith).sub
        (((ht_diff j).mono fun u hu => by
          change R < u
          have : R + 1 ≤ R1 := le_max_left _ _
          have : R1 < u := hu
          linarith).const_mul M)
      have htend_ij : Tendsto (fun u => t i u - M * t j u) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop one_pos)
        filter_upwards [eventually_gt_atTop (max R (max 1 (M + 1)))] with u hu
        have huR : R < u := lt_of_le_of_lt (le_max_left _ _) hu
        have hu1 : 1 < u := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hu
        have huM : M + 1 < u := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hu
        have hp_ge : u ≤ u ^ (j.val - i.val) := by
          have := pow_le_pow_right₀ hu1.le (show 1 ≤ j.val - i.val by omega)
          simpa using this
        have hgap := hgap_pow u huR i j hij
        have htj_gt : u < t j u := hx_low u huR j
        have htj_pos : 0 < t j u := by linarith
        have hstep1 : u * t j u ≤ t i u :=
          (mul_le_mul_of_nonneg_right hp_ge htj_pos.le).trans hgap.le
        have hstep2 : 1 * t j u ≤ (u - M) * t j u :=
          mul_le_mul_of_nonneg_right (by linarith) htj_pos.le
        simp only [one_mul, id_eq]
        linarith
      obtain ⟨R', hRR', hsm⟩ := (hRm.mono (le_max_right R0 Rm)).strictMonoOn_eventually
        hdiff_ij htend_ij
      exact ⟨R', (le_max_left R0 Rm).trans hRR', hsm⟩
    have herr_ev : ∀ δ > 0, ∃ R' ≥ R0, ∀ u ≥ R',
        ∑ l, (x u l - c l - ∑ i, t i u * v i l) ^ 2 < δ ^ 2 := by
      intro δ hδ
      let R' : ℝ := max R0 (1 / δ + 1)
      refine ⟨R', le_max_left _ _, fun u hu => ?_⟩
      have huR : R < u := by linarith [le_max_left R0 (1 / δ + 1)]
      have hu_gt : 1 / δ < u := by linarith [le_max_right R0 (1 / δ + 1)]
      have h1 := hx_err u huR
      have hinv : 1 / u < δ := by
        rw [div_lt_iff₀ (by linarith)]
        linarith [(div_lt_iff₀ hδ).mp hu_gt]
      have hsq : (1 / u) ^ 2 < δ ^ 2 :=
        sq_lt_sq' (by linarith [div_pos one_pos (show 0 < u by linarith)]) hinv
      exact h1.trans hsq
    obtain ⟨u, hu, z, hz⟩ := OMA.MO53609.TorusTheory.exists_close_int_of_escalating_curve
      v c hint R0 x t ht_cont ht_tend ht_mono ht_inc herr_ev ε hε
    have huR : R < u := by simp only [R0] at hu; linarith
    have hsys_u : ∀ polynomial ∈ input.2, evaluate polynomial (x u) = 0 := by
      intro polynomial hp
      have := hx_sys u huR (codeToMvPoly input.1 polynomial) (List.mem_map.mpr ⟨polynomial, hp, rfl⟩)
      rwa [eval_codeToMvPoly] at this
    exact (not_lt_of_ge (hε_bd (x u) hsys_u z)) hz

end FinalSolution
