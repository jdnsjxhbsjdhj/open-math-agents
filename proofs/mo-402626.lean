import OMAStatements.S_mo_402626
import Mathlib

namespace Aux402626
open scoped ContDiff Topology Interval
open Set Filter MeasureTheory

section integral
universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- moment integral along the segment family `s ↦ L₀ x + s L₁ x` -/
noncomputable def mom [NormedAddCommGroup F] [NormedSpace ℂ F] (L₀ L₁ : E →L[ℂ] E) (h : E → F)
    (k : ℕ) (x : E) : F :=
  ∫ s in (0 : ℝ)..1, ((s : ℂ) ^ k) • h (L₀ x + (s : ℂ) • L₁ x)

lemma cont_aux [NormedAddCommGroup F] [NormedSpace ℂ F] {U V : Set E} (L₀ L₁ : E →L[ℂ] E)
    (hV : ∀ x ∈ V, ∀ s ∈ Icc (0 : ℝ) 1, L₀ x + (s : ℂ) • L₁ x ∈ U) {h : E → F}
    (hh : ContinuousOn h U) (k : ℕ) :
    ContinuousOn (fun z : E × ℝ => ((z.2 : ℂ) ^ k) • h (L₀ z.1 + (z.2 : ℂ) • L₁ z.1))
      (V ×ˢ Icc (0 : ℝ) 1) := by
  refine ContinuousOn.smul (by fun_prop) (hh.comp (by fun_prop) ?_)
  rintro ⟨x, s⟩ ⟨hx, hs⟩
  exact hV x hx s hs

lemma intg_aux [NormedAddCommGroup F] [NormedSpace ℂ F] {U V : Set E} (L₀ L₁ : E →L[ℂ] E)
    (hV : ∀ x ∈ V, ∀ s ∈ Icc (0 : ℝ) 1, L₀ x + (s : ℂ) • L₁ x ∈ U) {h : E → F}
    (hh : ContinuousOn h U) (k : ℕ) {x : E} (hx : x ∈ V) :
    ContinuousOn (fun s : ℝ => ((s : ℂ) ^ k) • h (L₀ x + (s : ℂ) • L₁ x)) (Icc (0 : ℝ) 1) :=
  (cont_aux L₀ L₁ hV hh k).comp (f := fun s : ℝ => (x, s)) (by fun_prop) fun s hs => ⟨hx, hs⟩

lemma mom_deriv [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U V : Set E} (hU : IsOpen U) (hVo : IsOpen V) (L₀ L₁ : E →L[ℂ] E)
    (hV : ∀ x ∈ V, ∀ s ∈ Icc (0 : ℝ) 1, L₀ x + (s : ℂ) • L₁ x ∈ U) {h : E → F}
    (hh : ContDiffOn ℂ 1 h U) (k : ℕ) {x : E} (hx : x ∈ V) :
    HasFDerivAt (mom L₀ L₁ h k)
      ((mom L₀ L₁ (fderiv ℂ h) k x).comp L₀ + (mom L₀ L₁ (fderiv ℂ h) (k + 1) x).comp L₁) x := by
  haveI : ProperSpace E := FiniteDimensional.proper ℂ E
  have hd : ContinuousOn (fderiv ℂ h) U := hh.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hVo.mem_nhds hx)
  let F' : E → ℝ → E →L[ℂ] F := fun y s =>
    (((s : ℂ) ^ k) • fderiv ℂ h (L₀ y + (s : ℂ) • L₁ y)).comp (L₀ + (s : ℂ) • L₁)
  have hF'c : ContinuousOn (fun z : E × ℝ => F' z.1 z.2) (V ×ˢ Icc (0 : ℝ) 1) :=
    (cont_aux L₀ L₁ hV hd k).clm_comp (by fun_prop)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x r).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (hF'c.mono (prod_mono hrV subset_rfl))
  have hI : Ι (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hmeas : ∀ {G : Type u} [NormedAddCommGroup G] {f : ℝ → G},
      ContinuousOn f (Icc (0 : ℝ) 1) → AEStronglyMeasurable f (volume.restrict (Ι (0 : ℝ) 1)) := by
    intro G _ f hf
    exact ((hf.aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc)).mono_measure
      (Measure.restrict_mono hI le_rfl)
  have hint : ∀ {G : Type u} [NormedAddCommGroup G] {f : ℝ → G},
      ContinuousOn f (Icc (0 : ℝ) 1) → IntervalIntegrable f volume 0 1 := by
    intro G _ f hf
    exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  have key := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
    (μ := volume) (a := 0) (b := 1) (bound := fun _ => C) (F' := F')
    (F := fun y (s : ℝ) => ((s : ℂ) ^ k) • h (L₀ y + (s : ℂ) • L₁ y))
    (Metric.ball_mem_nhds x hr)
    (by filter_upwards [hVo.mem_nhds hx] with y hy
        exact hmeas (intg_aux L₀ L₁ hV hh.continuousOn k hy))
    (hint (intg_aux L₀ L₁ hV hh.continuousOn k hx))
    (hmeas (hF'c.comp (f := fun s : ℝ => (x, s)) (by fun_prop) fun s hs => ⟨hx, hs⟩))
    (Eventually.of_forall fun s hs y hy => hC (y, s) ⟨Metric.ball_subset_closedBall hy, hI hs⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun s hs y hy => by
      have hyU := hV y (hrV (Metric.ball_subset_closedBall hy)) s (hI hs)
      have h1 : HasFDerivAt h (fderiv ℂ h (L₀ y + (s : ℂ) • L₁ y)) (L₀ y + (s : ℂ) • L₁ y) :=
        ((hh.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hyU)).hasFDerivAt
      have h2 : HasFDerivAt (fun y => L₀ y + (s : ℂ) • L₁ y) (L₀ + (s : ℂ) • L₁) y :=
        (L₀ + (s : ℂ) • L₁).hasFDerivAt
      exact ((h1.comp y h2).const_smul ((s : ℂ) ^ k)))
  refine key.congr_fderiv ?_
  have e : ∀ s : ℝ, F' x s =
      (ContinuousLinearMap.compL ℂ E E F).flip L₀ (((s : ℂ) ^ k) • fderiv ℂ h (L₀ x + (s : ℂ) • L₁ x))
      + (ContinuousLinearMap.compL ℂ E E F).flip L₁
        (((s : ℂ) ^ (k + 1)) • fderiv ℂ h (L₀ x + (s : ℂ) • L₁ x)) := by
    intro s
    ext v
    simp [F', pow_succ, mul_smul]
    exact smul_comm _ _ _
  have i0 := hint (intg_aux L₀ L₁ hV hd k hx)
  have i1 := hint (intg_aux L₀ L₁ hV hd (k + 1) hx)
  have j0 := hint (((ContinuousLinearMap.compL ℂ E E F).flip L₀).continuous.comp_continuousOn
    (intg_aux L₀ L₁ hV hd k hx))
  have j1 := hint (((ContinuousLinearMap.compL ℂ E E F).flip L₁).continuous.comp_continuousOn
    (intg_aux L₀ L₁ hV hd (k + 1) hx))
  simp only [e]
  exact (intervalIntegral.integral_add j0 j1).trans (congrArg₂ (· + ·)
    (ContinuousLinearMap.intervalIntegral_comp_comm _ i0)
    (ContinuousLinearMap.intervalIntegral_comp_comm _ i1))

lemma mom_smooth_nat (n : ℕ) : ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {U V : Set E} (_ : IsOpen U) (_ : IsOpen V) (L₀ L₁ : E →L[ℂ] E)
    (_ : ∀ x ∈ V, ∀ s ∈ Icc (0 : ℝ) 1, L₀ x + (s : ℂ) • L₁ x ∈ U) {h : E → F}
    (_ : ContDiffOn ℂ ∞ h U) (k : ℕ), ContDiffOn ℂ n (mom L₀ L₁ h k) V := by
  induction n with
  | zero =>
    intro F _ _ _ U V hU hVo L₀ L₁ hV h hh k
    refine contDiffOn_zero.2 fun x hx => ?_
    exact (mom_deriv hU hVo L₀ L₁ hV (hh.of_le (by exact_mod_cast le_top)) k hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro F _ _ _ U V hU hVo L₀ L₁ hV h hh k
    have hd : ContDiffOn ℂ ∞ (fderiv ℂ h) U := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hh).2
    have hD := fun x (hx : x ∈ V) =>
      mom_deriv hU hVo L₀ L₁ hV (hh.of_le (by exact_mod_cast le_top)) k hx
    rw [Nat.cast_succ]
    refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := (n : ℕ∞ω)) hVo).2
      ⟨fun x hx => (hD x hx).differentiableAt.differentiableWithinAt, fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
    refine ContDiffOn.congr ?_ fun x hx => (hD x hx).fderiv
    exact ((ih hU hVo L₀ L₁ hV hd k).clm_comp contDiffOn_const).add
      ((ih hU hVo L₀ L₁ hV hd (k + 1)).clm_comp contDiffOn_const)

lemma mom_smooth [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U V : Set E} (hU : IsOpen U) (hVo : IsOpen V) (L₀ L₁ : E →L[ℂ] E)
    (hV : ∀ x ∈ V, ∀ s ∈ Icc (0 : ℝ) 1, L₀ x + (s : ℂ) • L₁ x ∈ U) {h : E → F}
    (hh : ContDiffOn ℂ ∞ h U) (k : ℕ) : ContDiffOn ℂ ∞ (mom L₀ L₁ h k) V :=
  contDiffOn_infty.2 fun n => mom_smooth_nat n hU hVo L₀ L₁ hV hh k

end integral

section hadamard
universe u
variable {Q P G : Type u} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- Hadamard's lemma along `p = 0`. -/
lemma hadamard {U : Set (Q × P)} (hU : IsOpen U) {f : Q × P → G} (hf : ContDiffOn ℂ ∞ f U)
    {q₀ : Q} (hq : (q₀, (0 : P)) ∈ U) :
    ∃ V ⊆ U, IsOpen V ∧ (q₀, (0 : P)) ∈ V ∧ ∃ K : Q × P → (Q × P →L[ℂ] G),
      ContDiffOn ℂ ∞ K V ∧ (∀ x ∈ V, (x.1, (0 : P)) ∈ V) ∧
      (∀ x ∈ V, f x = f (x.1, 0) + K x (0, x.2)) ∧
      ∀ x ∈ V, K (x.1, 0) = fderiv ℂ f (x.1, 0) := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU _ hq
  let L₀ : Q × P →L[ℂ] Q × P := (ContinuousLinearMap.inl ℂ Q P).comp (ContinuousLinearMap.fst ℂ Q P)
  let L₁ : Q × P →L[ℂ] Q × P := (ContinuousLinearMap.inr ℂ Q P).comp (ContinuousLinearMap.snd ℂ Q P)
  have hL : ∀ (x : Q × P) (s : ℂ), L₀ x + s • L₁ x = (x.1, s • x.2) := by
    intro x s; ext <;> simp [L₀, L₁]
  have hV : ∀ x ∈ Metric.ball (q₀, (0 : P)) r, ∀ s ∈ Icc (0 : ℝ) 1,
      L₀ x + (s : ℂ) • L₁ x ∈ Metric.ball (q₀, (0 : P)) r := by
    intro x hx s hs
    rw [hL]
    rw [← ball_prod_same] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have h2 := hx.2
    simp only [mem_ball_zero_iff] at h2 ⊢
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt h2
  have hd : ContDiffOn ℂ ∞ (fderiv ℂ f) (Metric.ball (q₀, (0 : P)) r) :=
    (((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hf).2).mono hrU
  have h0 : ∀ x ∈ Metric.ball (q₀, (0 : P)) r, (x.1, (0 : P)) ∈ Metric.ball (q₀, (0 : P)) r := by
    intro x hx
    have := hV x hx 0 (by simp)
    rw [hL] at this
    simpa only [Complex.ofReal_zero, zero_smul] using this
  refine ⟨Metric.ball (q₀, 0) r, hrU, Metric.isOpen_ball, Metric.mem_ball_self hr,
    mom L₀ L₁ (fderiv ℂ f) 0, mom_smooth Metric.isOpen_ball Metric.isOpen_ball L₀ L₁ hV hd 0, h0,
    ?_, ?_⟩
  · intro x hx
    have hci := intg_aux L₀ L₁ hV hd.continuousOn 0 hx
    have hii : IntervalIntegrable (fun s : ℝ => ((s : ℂ) ^ 0) • fderiv ℂ f (L₀ x + (s : ℂ) • L₁ x))
        volume 0 1 := ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f (L₀ x + (s : ℂ) • L₁ x))
        ((((s : ℂ) ^ 0) • fderiv ℂ f (L₀ x + (s : ℂ) • L₁ x)) (0, x.2)) s := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      have hm := hrU (hV x hx s hs)
      have h1 : HasFDerivAt f (fderiv ℂ f (L₀ x + (s : ℂ) • L₁ x)) (L₀ x + (s : ℂ) • L₁ x) :=
        ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hm)).hasFDerivAt
      have h2 : HasDerivAt (fun s : ℝ => L₀ x + (s : ℂ) • L₁ x) (0, x.2) s := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := s)).smul_const (L₁ x)).const_add (L₀ x)
        simpa [L₁] using this
      have := (h1.restrictScalars ℝ).comp_hasDerivAt s h2
      simpa [Function.comp_def] using this
    have hci2 : IntervalIntegrable (fun s : ℝ =>
        (((s : ℂ) ^ 0) • fderiv ℂ f (L₀ x + (s : ℂ) • L₁ x)) (0, x.2)) volume 0 1 :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le zero_le_one]; exact hci.clm_apply continuousOn_const)
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci2
    have h3 := ContinuousLinearMap.intervalIntegral_comp_comm
      (ContinuousLinearMap.apply ℂ G ((0, x.2) : Q × P)) hii
    simp only [ContinuousLinearMap.apply_apply] at h3
    rw [h3] at this
    unfold mom
    rw [this]
    have e1 : L₀ x + ((1 : ℝ) : ℂ) • L₁ x = x := by rw [hL]; simp
    have e0 : L₀ x + ((0 : ℝ) : ℂ) • L₁ x = (x.1, 0) := by rw [hL]; simp
    rw [e1, e0]; abel
  · intro x hx
    have : ∀ s : ℝ, ((s : ℂ) ^ 0) • fderiv ℂ f (L₀ (x.1, 0) + (s : ℂ) • L₁ (x.1, 0)) =
        fderiv ℂ f (x.1, 0) := by
      intro s; rw [hL]; simp
    unfold mom
    simp only [this]
    simp

/-- extension of `f (q, t p) / t` across `t = 0` -/
noncomputable def ext0 (f : Q × P → G) (z : ℂ × (Q × P)) : G :=
  if z.1 = 0 then fderiv ℂ f (z.2.1, 0) (0, z.2.2) else z.1⁻¹ • f (z.2.1, z.1 • z.2.2)

/-- `(t, q, p) ↦ (q, t p)` -/
def dil (z : ℂ × (Q × P)) : Q × P := (z.2.1, z.1 • z.2.2)

lemma dil_smooth : ContDiff ℂ ∞ (dil : ℂ × (Q × P) → Q × P) := by
  unfold dil; fun_prop

lemma ext0_smooth {U : Set (Q × P)} (hU : IsOpen U) {f : Q × P → G} (hf : ContDiffOn ℂ ∞ f U)
    (h0 : ∀ q, (q, (0 : P)) ∈ U → f (q, 0) = 0) :
    ContDiffOn ℂ ∞ (ext0 f) (dil ⁻¹' U) := by
  have hWo : IsOpen (dil ⁻¹' U : Set (ℂ × (Q × P))) := hU.preimage dil_smooth.continuous
  rintro ⟨t, q, p⟩ hz
  apply ContDiffAt.contDiffWithinAt
  by_cases ht : t = 0
  · subst ht
    have hq : (q, (0 : P)) ∈ U := by simpa [dil] using hz
    obtain ⟨V, hVU, hVo, hqV, K, hK, hV0, hfK, hK0⟩ := hadamard hU hf hq
    have hV' : (dil ⁻¹' V : Set (ℂ × (Q × P))) ∈ 𝓝 ((0 : ℂ), (q, p)) :=
      (hVo.preimage dil_smooth.continuous).mem_nhds (by simpa [dil] using hqV)
    have hs : ContDiffAt ℂ ∞ (fun z : ℂ × (Q × P) => K (dil z) (0, z.2.2)) (0, (q, p)) := by
      refine ContDiffAt.clm_apply ?_ (by fun_prop)
      exact (hK.comp dil_smooth.contDiffOn (fun z hz => hz)).contDiffAt hV'
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [hV'] with z hz
    unfold ext0
    split_ifs with h
    · have : dil z = (z.2.1, 0) := by simp [dil, h]
      rw [this]
      have h' := hK0 _ hz
      rw [this] at h'
      rw [h']
    · have h1 := hfK _ hz
      have h2 : f ((dil z).1, 0) = 0 := h0 _ (hVU (hV0 _ hz))
      rw [h2, zero_add] at h1
      change z.1⁻¹ • f (dil z) = _
      rw [h1]
      have : ((0 : Q), (dil z).2) = z.1 • ((0 : Q), z.2.2) := by ext <;> simp [dil]
      rw [this, map_smul, smul_smul, inv_mul_cancel₀ h, one_smul]
  · have h1 : ContDiffAt ℂ ∞ (fun z : ℂ × (Q × P) => z.1⁻¹ • f (dil z)) (t, (q, p)) := by
      refine ContDiffAt.smul (contDiffAt_fst.inv ht) ?_
      exact (hf.comp dil_smooth.contDiffOn (fun z hz => hz)).contDiffAt (hWo.mem_nhds hz)
    refine h1.congr_of_eventuallyEq ?_
    have : {z : ℂ × (Q × P) | z.1 ≠ 0} ∈ 𝓝 (t, (q, p)) :=
      (isOpen_ne.preimage continuous_fst).mem_nhds ht
    filter_upwards [this] with z hz
    have hz' : z.1 ≠ 0 := hz
    simp [ext0, dil, hz']

end hadamard
end Aux402626
namespace Aux402626
section bilinear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- a 2-form as a continuous bilinear map, linearly in the form -/
noncomputable def bi : (E [⋀^Fin 2]→L[ℂ] ℂ) →L[ℂ] (E →L[ℂ] E →L[ℂ] ℂ) :=
  let c : (E [×1]→L[ℂ] ℂ) →L[ℂ] (E →L[ℂ] ℂ) :=
    ((continuousMultilinearCurryFin1 ℂ E ℂ).toContinuousLinearEquiv : _ →L[ℂ] _)
  let b : (E [×2]→L[ℂ] ℂ) →L[ℂ] (E →L[ℂ] E [×1]→L[ℂ] ℂ) :=
    ((continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin 2 => E) ℂ).toContinuousLinearEquiv :
      ContinuousMultilinearMap ℂ (fun _ : Fin 2 => E) ℂ →L[ℂ] _)
  (ContinuousLinearMap.compL ℂ E (E [×1]→L[ℂ] ℂ) (E →L[ℂ] ℂ) c).comp
    (b.comp (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℂ))

lemma bi_apply (α : E [⋀^Fin 2]→L[ℂ] ℂ) (v w : E) : bi α v w = α ![v, w] := by
  change α _ = _
  congr 1
  ext i; fin_cases i <;> rfl

lemma bi_swap (α : E [⋀^Fin 2]→L[ℂ] ℂ) (v w : E) : bi α v w = - bi α w v := by
  rw [bi_apply, bi_apply]
  have := α.toAlternatingMap.map_swap ![w, v] (i := 0) (j := 1) (by decide)
  have e : (![w, v] ∘ Equiv.swap (0 : Fin 2) 1) = ![v, w] := by
    ext i; fin_cases i <;> simp
  rw [e] at this
  exact this

end bilinear
end Aux402626
namespace Aux402626
open scoped ContDiff Topology
open Set Filter OMA.S_mo_402626

section space
variable {ι : Type} {Q P : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  [FiniteDimensional ℂ Q] [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]

lemma eq_of_dense {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace Y]
    [T2Space Y] {W : Set (ℂ × E)} (hW : IsOpen W) {f g : ℂ × E → Y} (hf : ContinuousOn f W)
    (hg : ContinuousOn g W) (h : ∀ z ∈ W, z.1 ≠ 0 → f z = g z) : ∀ z ∈ W, f z = g z := by
  rintro ⟨t, x⟩ hz
  by_cases ht : t = 0
  · subst ht
    have hc : Tendsto (fun s : ℂ => (s, x)) (𝓝[≠] (0 : ℂ)) (𝓝 (0, x)) :=
      ((by fun_prop : Continuous fun s : ℂ => (s, x)).tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 := (hf.continuousAt (hW.mem_nhds hz)).tendsto.comp hc
    have h2 := (hg.continuousAt (hW.mem_nhds hz)).tendsto.comp hc
    refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
    filter_upwards [hc (hW.mem_nhds hz), self_mem_nhdsWithin] with s hs hs0
    exact h _ hs hs0
  · exact h _ hz ht

/-- the change of coordinates `(t, q, p) ↦ (t, Q(q, t p), P(q, t p) / t)` -/
noncomputable def lift (f : Q × P → Q × P) (z : ℂ × (Q × P)) : ℂ × (Q × P) :=
  (z.1, ((f (dil z)).1, ext0 (fun x => (f x).2) z))

noncomputable def tot (M : Gluing ι (Q × P)) : Gluing ι (ℂ × (Q × P)) where
  U i := dil ⁻¹' M.U i
  D i j := dil ⁻¹' M.D i j
  φ i j := lift (M.φ i j)

omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
lemma ext0_spec {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] (f : Q × P → G)
    (z : ℂ × (Q × P)) (h : z.1 = 0 → f (z.2.1, 0) = 0) : z.1 • ext0 f z = f (dil z) := by
  unfold ext0 dil
  split_ifs with h0
  · rw [h0, zero_smul, zero_smul, h h0]
  · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]

omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
lemma dil_zero {z : ℂ × (Q × P)} (h : z.1 = 0) : dil z = (z.2.1, 0) := by simp [dil, h]

omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
lemma dil_lift (f : Q × P → Q × P) (z : ℂ × (Q × P)) (h : z.1 = 0 → (f (z.2.1, 0)).2 = 0) :
    dil (lift f z) = f (dil z) :=
  Prod.ext rfl (ext0_spec (fun x => (f x).2) z h)

omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
lemma dil_inj {z w : ℂ × (Q × P)} (h1 : z.1 = w.1) (h0 : z.1 ≠ 0) (h : dil z = dil w) : z = w := by
  obtain ⟨t, q, p⟩ := z
  obtain ⟨s, q', p'⟩ := w
  simp only at h1 h0
  subst h1
  simp only [dil, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [smul_right_injective P h0 h]

lemma lift_smooth {U : Set (Q × P)} (hU : IsOpen U) {f : Q × P → Q × P} (hf : ContDiffOn ℂ ∞ f U)
    (h : ∀ q, (q, (0 : P)) ∈ U → (f (q, 0)).2 = 0) : ContDiffOn ℂ ∞ (lift f) (dil ⁻¹' U) := by
  have h1 : ContDiffOn ℂ ∞ (fun z => f (dil z)) (dil ⁻¹' U) :=
    hf.comp dil_smooth.contDiffOn fun z hz => hz
  exact contDiffOn_fst.prodMk ((contDiff_fst.comp_contDiffOn h1).prodMk
    (ext0_smooth hU (contDiff_snd.comp_contDiffOn hf) h))

/-- the changes of coordinates preserve the locus `p = 0` -/
def Pres (M : Gluing ι (Q × P)) : Prop :=
  ∀ i j, ∀ x ∈ M.D i j, ((M.φ i j x).2 = 0 ↔ x.2 = 0)

variable {M : Gluing ι (Q × P)}

omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
lemma Pres.zero (hP : Pres M) {i j : ι} {q : Q} (h : (q, (0 : P)) ∈ M.D i j) :
    (M.φ i j (q, 0)).2 = 0 := (hP i j _ h).2 rfl

omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
lemma Pres.dil (hP : Pres M) {i j : ι} {z : ℂ × (Q × P)} (h : z ∈ (tot M).D i j) :
    Aux402626.dil ((tot M).φ i j z) = M.φ i j (Aux402626.dil z) := by
  refine dil_lift _ _ fun h0 => hP.zero ?_
  have : Aux402626.dil z ∈ M.D i j := h
  rwa [dil_zero h0] at this

lemma tot_smooth (hM : IsComplexManifold M) (hP : Pres M) (i j : ι) :
    ContDiffOn ℂ ∞ ((tot M).φ i j) ((tot M).D i j) :=
  lift_smooth (hM.isOpen i j) (hM.holomorphic i j) fun _ hq => hP.zero hq

lemma tot_manifold (hM : IsComplexManifold M) (hP : Pres M) : IsComplexManifold (tot M) := by
  have ho : ∀ i j, IsOpen ((tot M).D i j) := fun i j =>
    (hM.isOpen i j).preimage dil_smooth.continuous
  refine ⟨ho, fun i => ?_, fun i j z hz => hM.subset i j hz, tot_smooth hM hP, ?_, ?_, ?_, ?_⟩
  · change dil ⁻¹' _ = dil ⁻¹' _
    rw [hM.self]
  · intro i j z hz
    change dil _ ∈ M.D j i
    rw [hP.dil hz]
    exact hM.mapsTo i j hz
  · intro i z hz
    have hU : (tot M).U i = (tot M).D i i := by
      change dil ⁻¹' _ = dil ⁻¹' _
      rw [hM.self]
    rw [hU] at hz
    refine eq_of_dense (ho i i) (f := (tot M).φ i i) (g := id) (tot_smooth hM hP i i).continuousOn
      continuousOn_id ?_ z hz
    intro w hw h0
    refine dil_inj rfl h0 ?_
    rw [hP.dil hw]
    exact hM.refl i _ (hM.subset i i hw)
  · intro i j k z hz hz'
    have hmem : ∀ w ∈ (tot M).D i j, (tot M).φ i j w ∈ (tot M).D j k →
        dil w ∈ M.D i k ∧ M.φ j k (M.φ i j (dil w)) = M.φ i k (dil w) := by
      intro w hw hw'
      refine hM.cocycle i j k _ hw ?_
      rw [← hP.dil hw]; exact hw'
    refine ⟨(hmem z hz hz').1, ?_⟩
    have hWo : IsOpen ((tot M).D i j ∩ (tot M).φ i j ⁻¹' (tot M).D j k) :=
      (tot_smooth hM hP i j).continuousOn.isOpen_inter_preimage (ho i j) (ho j k)
    refine eq_of_dense hWo (f := fun w => (tot M).φ j k ((tot M).φ i j w))
      (g := (tot M).φ i k) ?_ ?_ ?_ z ⟨hz, hz'⟩
    · exact (tot_smooth hM hP j k).continuousOn.comp
        ((tot_smooth hM hP i j).continuousOn.mono inter_subset_left) fun w hw => hw.2
    · exact (tot_smooth hM hP i k).continuousOn.mono fun w hw => (hmem w hw.1 hw.2).1
    · intro w hw h0
      refine dil_inj rfl h0 ?_
      rw [hP.dil hw.2, hP.dil hw.1, hP.dil (hmem w hw.1 hw.2).1]
      exact (hmem w hw.1 hw.2).2
  · intro i j z hz w hw hne
    by_cases hid : dil z ∈ M.D i j ∧ M.φ i j (dil z) = dil w
    · have hz1 : z ∈ (tot M).D i j := hid.1
      have hne' : (tot M).φ i j z ≠ w := fun h => hne ⟨hz1, h⟩
      obtain ⟨A, B, hA, hB, hzA, hwB, hAB⟩ := t2_separation hne'
      refine ⟨(tot M).D i j ∩ (tot M).φ i j ⁻¹' A, B,
        (tot_smooth hM hP i j).continuousOn.isOpen_inter_preimage (ho i j) hA, hB,
        ⟨hz1, hzA⟩, hwB, ?_⟩
      intro y hy hyB
      exact Set.disjoint_left.1 hAB hy.1.2 hyB
    · obtain ⟨V, W, hV, hW, hzV, hwW, h⟩ := hM.separated i j _ hz _ hw hid
      refine ⟨dil ⁻¹' V, dil ⁻¹' W, hV.preimage dil_smooth.continuous,
        hW.preimage dil_smooth.continuous, hzV, hwW, ?_⟩
      intro y hy hyW
      have : dil ((tot M).φ i j y) ∈ W := hyW
      rw [hP.dil hy.2] at this
      exact h _ ⟨hy.1, hy.2⟩ this

lemma fibre_manifold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : Gluing ι (ℂ × E)} (hT : IsComplexManifold T)
    (hp : ∀ i j, ∀ x ∈ T.D i j, (T.φ i j x).1 = x.1) (t : ℂ) : IsComplexManifold (fibre T t) := by
  have hc : Continuous fun x : E => (t, x) := by fun_prop
  have hs : ContDiff ℂ ∞ fun x : E => (t, x) := by fun_prop
  have e : ∀ i j, ∀ x, (t, x) ∈ T.D i j → (t, (T.φ i j (t, x)).2) = T.φ i j (t, x) :=
    fun i j x hx => Prod.ext (hp i j _ hx).symm rfl
  have hsm : ∀ i j, ContDiffOn ℂ ∞ ((fibre T t).φ i j) ((fibre T t).D i j) := fun i j =>
    contDiff_snd.comp_contDiffOn ((hT.holomorphic i j).comp hs.contDiffOn fun x hx => hx)
  refine ⟨fun i j => (hT.isOpen i j).preimage hc, fun i => ?_, fun i j x hx => hT.subset i j hx,
    hsm, ?_, ?_, ?_, ?_⟩
  · change (fun x : E => (t, x)) ⁻¹' _ = (fun x : E => (t, x)) ⁻¹' _
    rw [hT.self]
  · intro i j x hx
    change (t, (T.φ i j (t, x)).2) ∈ T.D j i
    rw [e i j x hx]; exact hT.mapsTo i j hx
  · intro i x hx
    exact congrArg Prod.snd (hT.refl i _ hx)
  · intro i j k x hx hx'
    change (t, (T.φ i j (t, x)).2) ∈ T.D j k at hx'
    rw [e i j x hx] at hx'
    have := hT.cocycle i j k _ hx hx'
    refine ⟨this.1, ?_⟩
    change (T.φ j k (t, (T.φ i j (t, x)).2)).2 = (T.φ i k (t, x)).2
    rw [e i j x hx, this.2]
  · intro i j x hx y hy hne
    obtain ⟨V, W, hV, hW, hzV, hwW, h⟩ := hT.separated i j (t, x) hx (t, y) hy fun h =>
      hne ⟨h.1, congrArg Prod.snd h.2⟩
    refine ⟨(fun x : E => (t, x)) ⁻¹' V, (fun x : E => (t, x)) ⁻¹' W, hV.preimage hc,
      hW.preimage hc, hzV, hwW, ?_⟩
    intro z hz hzW
    refine h _ ⟨hz.1, hz.2⟩ ?_
    have : (t, (T.φ i j (t, z)).2) ∈ W := hzW
    rwa [e i j z hz.2] at this

end space
end Aux402626
namespace Aux402626
open scoped ContDiff Topology
open Set Filter OMA.S_mo_402626

section form
variable {ι : Type} {Q P : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  [FiniteDimensional ℂ Q] [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]

lemma clm_cd {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z] (L : Y →L[ℂ] Z) {f : X → Y}
    {s : Set X} (hf : ContDiffOn ℂ ∞ f s) : ContDiffOn ℂ ∞ (fun x => L (f x)) s :=
  L.contDiff.comp_contDiffOn hf

lemma clm_fd {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z] (L : Y →L[ℂ] Z) {f : X → Y}
    {f' : X →L[ℂ] Y} {x : X} (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun x => L (f x)) (L.comp f') x :=
  L.hasFDerivAt.comp x hf

lemma bi_ext {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {α β : E [⋀^Fin 2]→L[ℂ] ℂ}
    (h : ∀ v w, bi α v w = bi β v w) : α = β := by
  ext v
  have := h (v 0) (v 1)
  rw [bi_apply, bi_apply] at this
  have e : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  rwa [e] at this

noncomputable def res {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (L : E →L[ℂ] E) :
    (E [⋀^Fin 2]→L[ℂ] ℂ) →L[ℂ] (E [⋀^Fin 2]→L[ℂ] ℂ) :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM L

lemma bi_res {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (L : E →L[ℂ] E)
    (α : E [⋀^Fin 2]→L[ℂ] ℂ) (v w : E) : bi (res L α) v w = bi α (L v) (L w) := by
  rw [bi_apply, bi_apply]
  change α _ = _
  congr 1
  ext i; fin_cases i <;> rfl

noncomputable def pQ : Q × P →L[ℂ] Q × P :=
  (ContinuousLinearMap.inl ℂ Q P).comp (ContinuousLinearMap.fst ℂ Q P)
noncomputable def pP : Q × P →L[ℂ] Q × P :=
  (ContinuousLinearMap.inr ℂ Q P).comp (ContinuousLinearMap.snd ℂ Q P)
/-- `(q, p) ↦ (q, t p)` -/
noncomputable def dl (t : ℂ) : Q × P →L[ℂ] Q × P := pQ + t • pP

omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
@[simp] lemma pQ_apply (v : Q × P) : pQ v = (v.1, 0) := rfl
omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
@[simp] lemma pP_apply (v : Q × P) : pP v = (0, v.2) := rfl
omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
lemma dl_apply (t : ℂ) (v : Q × P) : dl t v = (v.1, t • v.2) := by simp [dl]

omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
lemma bi_split (α : (Q × P) [⋀^Fin 2]→L[ℂ] ℂ) (v w : Q × P) (s t : ℂ) :
    bi α (dl s v) (dl t w) = bi α (pQ v) (pQ w) + t * bi α (pQ v) (pP w)
      + s * bi α (pP v) (pQ w) + s * t * bi α (pP v) (pP w) := by
  simp only [dl, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul,
    smul_eq_mul]
  ring

omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
lemma bi_split1 (α : (Q × P) [⋀^Fin 2]→L[ℂ] ℂ) (v w : Q × P) :
    bi α v w = bi α (pQ v) (pQ w) + bi α (pQ v) (pP w)
      + bi α (pP v) (pQ w) + bi α (pP v) (pP w) := by
  have := bi_split α v w 1 1
  simpa [dl_apply] using this

/-- the family of forms `t⁻¹ δ_t^* Ω`, extended over `t = 0` -/
noncomputable def sg (Ω : Q × P → (Q × P) [⋀^Fin 2]→L[ℂ] ℂ) (z : ℂ × (Q × P)) :
    (Q × P) [⋀^Fin 2]→L[ℂ] ℂ :=
  ext0 (fun x => res pQ (Ω x)) z + (Ω (dil z) - res pQ (Ω (dil z)) - res pP (Ω (dil z)))
    + z.1 • res pP (Ω (dil z))

omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
lemma sg_spec (Ω : Q × P → (Q × P) [⋀^Fin 2]→L[ℂ] ℂ) (z : ℂ × (Q × P))
    (h : z.1 = 0 → res pQ (Ω (z.2.1, 0)) = 0) (v w : Q × P) :
    z.1 * bi (sg Ω z) v w = bi (Ω (dil z)) (dl z.1 v) (dl z.1 w) := by
  have h1 := congrArg (fun α => bi α v w) (ext0_spec (fun x => res pQ (Ω x)) z h)
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, bi_res] at h1
  rw [bi_split, ← h1]
  simp only [sg, map_add, map_sub, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, bi_res]
  rw [bi_split1 (Ω (dil z)) v w]
  ring

omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
lemma iso_res {α : (Q × P) [⋀^Fin 2]→L[ℂ] ℂ} (h : ∀ a b : Q, α ![(a, 0), (b, 0)] = 0) :
    res pQ α = 0 := by
  refine bi_ext fun v w => ?_
  rw [bi_res, bi_apply]
  simpa using h v.1 w.1

lemma sg_smooth {U : Set (Q × P)} (hU : IsOpen U) {Ω : Q × P → (Q × P) [⋀^Fin 2]→L[ℂ] ℂ}
    (hΩ : ContDiffOn ℂ ∞ Ω U) (h : ∀ q, (q, (0 : P)) ∈ U → res pQ (Ω (q, 0)) = 0) :
    ContDiffOn ℂ ∞ (sg Ω) (dil ⁻¹' U) := by
  have h1 : ContDiffOn ℂ ∞ (fun z => Ω (dil z)) (dil ⁻¹' U) :=
    hΩ.comp dil_smooth.contDiffOn fun z hz => hz
  have hr : ∀ L : Q × P →L[ℂ] Q × P, ContDiffOn ℂ ∞ (fun z => res L (Ω (dil z))) (dil ⁻¹' U) :=
    fun L => clm_cd (res L) h1
  have h2 : ContDiffOn ℂ ∞ (fun x => res pQ (Ω x)) U := clm_cd (res pQ) hΩ
  have h3 : ContDiffOn ℂ ∞ (ext0 fun x => res pQ (Ω x)) (dil ⁻¹' U) := ext0_smooth hU h2 h
  have h4 : ContDiffOn ℂ ∞ (fun z : ℂ × (Q × P) => z.1 • res pP (Ω (dil z))) (dil ⁻¹' U) :=
    contDiffOn_fst.smul (hr pP)
  exact (h3.add ((h1.sub (hr pQ)).sub (hr pP))).add h4

omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
lemma dil_deriv (w : ℂ × (Q × P)) (u : ℂ × (Q × P)) :
    fderiv ℂ dil w u = (u.2.1, w.1 • u.2.2 + u.1 • w.2.2) := by
  have h1 : HasFDerivAt (fun z : ℂ × (Q × P) => z.1 • z.2.2) _ w :=
    (hasFDerivAt_fst (𝕜 := ℂ)).smul
      ((ContinuousLinearMap.snd ℂ Q P).comp (ContinuousLinearMap.snd ℂ ℂ (Q × P))).hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℂ × (Q × P) => z.2.1)
      ((ContinuousLinearMap.fst ℂ Q P).comp (ContinuousLinearMap.snd ℂ ℂ (Q × P))) w :=
    ((ContinuousLinearMap.fst ℂ Q P).comp (ContinuousLinearMap.snd ℂ ℂ (Q × P))).hasFDerivAt
  have : fderiv ℂ dil w = _ := (h2.prodMk h1).fderiv
  rw [this]
  simp

variable {M : Gluing ι (Q × P)} {Ω : ι → Q × P → (Q × P) [⋀^Fin 2]→L[ℂ] ℂ}

lemma tot_deriv (hM : IsComplexManifold M) (hP : Pres M) {i j : ι} {z : ℂ × (Q × P)}
    (hz : z ∈ (tot M).D i j) (v : Q × P) :
    dl z.1 (fderiv ℂ ((tot M).φ i j) z (0, v)).2 = fderiv ℂ (M.φ i j) (dil z) (dl z.1 v) := by
  have ho := (tot_manifold hM hP).isOpen i j
  have hd : DifferentiableAt ℂ ((tot M).φ i j) z :=
    ((tot_smooth hM hP i j).differentiableOn (by simp)).differentiableAt (ho.mem_nhds hz)
  have hd' : DifferentiableAt ℂ (M.φ i j) (dil z) :=
    ((hM.holomorphic i j).differentiableOn (by simp)).differentiableAt
      ((hM.isOpen i j).mem_nhds hz)
  have hdil : ∀ w : ℂ × (Q × P), DifferentiableAt ℂ dil w := fun w =>
    dil_smooth.differentiable (by simp) w
  have e : (fun w => dil ((tot M).φ i j w)) =ᶠ[𝓝 z] fun w => M.φ i j (dil w) := by
    filter_upwards [ho.mem_nhds hz] with w hw using hP.dil hw
  have h1 := e.fderiv_eq (𝕜 := ℂ)
  have h2 : fderiv ℂ (fun w => dil ((tot M).φ i j w)) z =
      (fderiv ℂ dil ((tot M).φ i j z)).comp (fderiv ℂ ((tot M).φ i j) z) :=
    fderiv_comp z (hdil _) hd
  have h3 : fderiv ℂ (fun w => M.φ i j (dil w)) z =
      (fderiv ℂ (M.φ i j) (dil z)).comp (fderiv ℂ dil z) :=
    fderiv_comp z hd' (hdil _)
  rw [h2, h3] at h1
  have h4 := DFunLike.congr_fun h1 (0, v)
  simp only [ContinuousLinearMap.comp_apply] at h4
  rw [dil_deriv, dil_deriv] at h4
  have h5 : (fderiv ℂ ((tot M).φ i j) z (0, v)).1 = 0 := by
    have hf : HasFDerivAt (fun w => ((tot M).φ i j w).1)
        ((ContinuousLinearMap.fst ℂ ℂ (Q × P)).comp (fderiv ℂ ((tot M).φ i j) z)) z :=
      hd.hasFDerivAt.fst
    have hg : HasFDerivAt (fun w => ((tot M).φ i j w).1) (ContinuousLinearMap.fst ℂ ℂ (Q × P)) z :=
      (ContinuousLinearMap.fst ℂ ℂ (Q × P)).hasFDerivAt
    exact DFunLike.congr_fun (hf.unique hg) (0, v)
  rw [h5, zero_smul, zero_smul, add_zero, add_zero] at h4
  rw [dl_apply, dl_apply]
  exact h4

/-- the restriction of the form to `X` vanishes -/
def Iso (M : Gluing ι (Q × P)) (Ω : ι → Q × P → (Q × P) [⋀^Fin 2]→L[ℂ] ℂ) : Prop :=
  ∀ i q, (q, (0 : P)) ∈ M.U i → res pQ (Ω i (q, 0)) = 0

lemma isOpen_U {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {A : Gluing ι E}
    (hA : IsComplexManifold A) (i : ι) : IsOpen (A.U i) := hA.self i ▸ hA.isOpen i i

omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
lemma sg_spec' (hI : Iso M Ω) {i : ι} {z : ℂ × (Q × P)} (hz : z ∈ (tot M).U i) (v w : Q × P) :
    z.1 * bi (sg (Ω i) z) v w = bi (Ω i (dil z)) (dl z.1 v) (dl z.1 w) := by
  refine sg_spec _ _ (fun h0 => hI i _ ?_) v w
  have : dil z ∈ M.U i := hz
  rwa [dil_zero h0] at this

lemma sg_smooth' (hM : IsComplexManifold M) (hΩ : IsSymplectic M Ω) (hI : Iso M Ω) (i : ι) :
    ContDiffOn ℂ ∞ (sg (Ω i)) ((tot M).U i) :=
  sg_smooth (isOpen_U hM i) (hΩ.holomorphic i) fun q hq => hI i q hq

lemma sg_compat (hM : IsComplexManifold M) (hP : Pres M) (hΩ : IsSymplectic M Ω) (hI : Iso M Ω)
    (i j : ι) (v w : Q × P) : ∀ z ∈ (tot M).D i j,
    bi (sg (Ω j) ((tot M).φ i j z)) (fderiv ℂ ((tot M).φ i j) z (0, v)).2
      (fderiv ℂ ((tot M).φ i j) z (0, w)).2 = bi (sg (Ω i) z) v w := by
  have hT := tot_manifold hM hP
  have ho := hT.isOpen i j
  have hs := tot_smooth hM hP i j
  have hd : ContinuousOn (fderiv ℂ ((tot M).φ i j)) ((tot M).D i j) :=
    hs.continuousOn_fderiv_of_isOpen ho (by simp)
  have hdv : ∀ v : Q × P, ContinuousOn (fun z => (fderiv ℂ ((tot M).φ i j) z (0, v)).2)
      ((tot M).D i j) := fun v => continuous_snd.comp_continuousOn (hd.clm_apply continuousOn_const)
  refine eq_of_dense ho ?_ ?_ ?_
  · refine ContinuousOn.clm_apply (ContinuousOn.clm_apply ?_ (hdv v)) (hdv w)
    refine bi.continuous.comp_continuousOn ?_
    exact (sg_smooth' hM hΩ hI j).continuousOn.comp hs.continuousOn
      fun z hz => hT.subset _ _ (hT.mapsTo i j hz)
  · refine ContinuousOn.clm_apply (ContinuousOn.clm_apply ?_ continuousOn_const) continuousOn_const
    exact bi.continuous.comp_continuousOn
      ((sg_smooth' hM hΩ hI i).continuousOn.mono (hT.subset i j))
  · intro z hz h0
    refine mul_left_cancel₀ h0 ?_
    have h1 := sg_spec' (z := (tot M).φ i j z) hI (hT.subset _ _ (hT.mapsTo i j hz))
      (fderiv ℂ ((tot M).φ i j) z (0, v)).2 (fderiv ℂ ((tot M).φ i j) z (0, w)).2
    have h2 : ((tot M).φ i j z).1 = z.1 := rfl
    rw [h2] at h1
    rw [h1, sg_spec' hI (hT.subset i j hz), tot_deriv hM hP hz, tot_deriv hM hP hz, hP.dil hz,
      bi_apply, bi_apply]
    exact hΩ.compatible i j _ hz _ _

omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
lemma sg_ne (Ω : Q × P → (Q × P) [⋀^Fin 2]→L[ℂ] ℂ) {t : ℂ} (h0 : t ≠ 0) (y : Q × P) :
    sg Ω (t, y) = t⁻¹ • res (dl t) (Ω (dl t y)) := by
  refine bi_ext fun v w => ?_
  have h := sg_spec Ω (t, y) (fun h => absurd h h0) v w
  have h2 : dil (t, y) = dl t y := by rw [dl_apply]; rfl
  rw [h2] at h
  rw [map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    eq_inv_mul_iff_mul_eq₀ h0, bi_res]
  exact h

lemma closed_ne (hM : IsComplexManifold M) (hΩ : IsSymplectic M Ω) (i : ι) {t : ℂ} (h0 : t ≠ 0)
    {y : Q × P} (hy : dl t y ∈ M.U i) : extDeriv (fun y => sg (Ω i) (t, y)) y = 0 := by
  have hd : DifferentiableAt ℂ (Ω i) (dl t y) :=
    ((hΩ.holomorphic i).differentiableOn (by simp)).differentiableAt ((isOpen_U hM i).mem_nhds hy)
  have e : ∀ y, fderiv ℂ (fun y : Q × P => dl t y) y = dl t := fun y =>
    (dl t : Q × P →L[ℂ] Q × P).fderiv
  have hc : ContDiffAt ℂ ∞ (fun y : Q × P => dl t y) y := (dl t : Q × P →L[ℂ] Q × P).contDiff.contDiffAt
  have h1 := extDeriv_pullback (r := ∞) («ω» := Ω i) (f := fun y : Q × P => dl t y) hd hc
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  rw [hΩ.closed i _ hy] at h1
  simp only [e] at h1
  have h2 : (fun y => sg (Ω i) (t, y)) = fun y => t⁻¹ • res (dl t) (Ω i (dl t y)) :=
    funext fun y => sg_ne (Ω i) h0 y
  have h3 : extDeriv (fun y => res (dl t) (Ω i (dl t y))) y = 0 := by
    refine h1.trans ?_
    ext v; rfl
  have h4 := extDeriv_fun_smul (x := y) (t⁻¹) (fun y => res (dl t) (Ω i (dl t y)))
  rw [h2]
  refine h4.trans ?_
  rw [h3, smul_zero]

lemma sg_closed (hM : IsComplexManifold M) (hP : Pres M) (hΩ : IsSymplectic M Ω) (hI : Iso M Ω)
    (i : ι) : ∀ z ∈ (tot M).U i, extDeriv (fun y => sg (Ω i) (z.1, y)) z.2 = 0 := by
  have ho := isOpen_U (tot_manifold hM hP) i
  have hs := sg_smooth' hM hΩ hI i
  have hd : ContinuousOn (fderiv ℂ (sg (Ω i))) ((tot M).U i) :=
    hs.continuousOn_fderiv_of_isOpen ho (by simp)
  have e : ∀ z ∈ (tot M).U i, extDeriv (fun y => sg (Ω i) (z.1, y)) z.2 =
      ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ (Q × P) ℂ
        ((fderiv ℂ (sg (Ω i)) z).comp (ContinuousLinearMap.inr ℂ ℂ (Q × P))) := by
    intro z hz
    have h1 : HasFDerivAt (sg (Ω i)) (fderiv ℂ (sg (Ω i)) z) (z.1, z.2) :=
      ((hs.differentiableOn (by simp)).differentiableAt (ho.mem_nhds hz)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Q × P => (z.1, y)) (ContinuousLinearMap.inr ℂ ℂ (Q × P)) z.2 :=
      hasFDerivAt_prodMk_right _ _
    have h3 := (h1.comp z.2 h2).fderiv
    unfold extDeriv
    change ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℂ ((sg (Ω i)) ∘ fun y : Q × P => (z.1, y)) z.2) = _
    rw [h3]
    rfl
  refine eq_of_dense ho (f := fun z => extDeriv (fun y => sg (Ω i) (z.1, y)) z.2)
    (g := fun _ => 0) ?_ continuousOn_const ?_
  · refine ContinuousOn.congr ?_ e
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ (Q × P) ℂ).continuous.comp_continuousOn
      (hd.clm_comp continuousOn_const)
  · intro z hz h0
    refine closed_ne hM hΩ i h0 ?_
    rw [dl_apply]; exact hz

end form
end Aux402626
namespace Aux402626
open scoped ContDiff Topology
open Set Filter OMA.S_mo_402626

section cot
variable {ι : Type} {Q P : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  [NormedAddCommGroup P] [NormedSpace ℂ P]

lemma zeroLocus_manifold {M : Gluing ι (Q × P)} (hM : IsComplexManifold M) (hP : Pres M) :
    IsComplexManifold (zeroLocus M) := by
  have hs : ContDiff ℂ ∞ fun q : Q => (q, (0 : P)) := by fun_prop
  have hc := hs.continuous
  have e : ∀ i j, ∀ q, (q, (0 : P)) ∈ M.D i j → ((M.φ i j (q, 0)).1, (0 : P)) = M.φ i j (q, 0) :=
    fun i j q hq => Prod.ext rfl (hP.zero hq).symm
  refine ⟨fun i j => (hM.isOpen i j).preimage hc, fun i => ?_, fun i j x hx => hM.subset i j hx,
    fun i j => contDiff_fst.comp_contDiffOn ((hM.holomorphic i j).comp hs.contDiffOn
      fun x hx => hx), ?_, ?_, ?_, ?_⟩
  · change (fun q : Q => (q, (0 : P))) ⁻¹' _ = (fun q : Q => (q, (0 : P))) ⁻¹' _
    rw [hM.self]
  · intro i j x hx
    change ((M.φ i j (x, 0)).1, (0 : P)) ∈ M.D j i
    rw [e i j x hx]; exact hM.mapsTo i j hx
  · intro i x hx
    exact congrArg Prod.fst (hM.refl i _ hx)
  · intro i j k x hx hx'
    change ((M.φ i j (x, 0)).1, (0 : P)) ∈ M.D j k at hx'
    rw [e i j x hx] at hx'
    have := hM.cocycle i j k _ hx hx'
    refine ⟨this.1, ?_⟩
    change (M.φ j k ((M.φ i j (x, 0)).1, 0)).1 = (M.φ i k (x, 0)).1
    rw [e i j x hx, this.2]
  · intro i j x hx y hy hne
    obtain ⟨V, W, hV, hW, hzV, hwW, h⟩ := hM.separated i j (x, 0) hx (y, 0) hy fun h =>
      hne ⟨h.1, congrArg Prod.fst h.2⟩
    refine ⟨(fun q : Q => (q, (0 : P))) ⁻¹' V, (fun q : Q => (q, (0 : P))) ⁻¹' W, hV.preimage hc,
      hW.preimage hc, hzV, hwW, ?_⟩
    intro z hz hzW
    refine h _ ⟨hz.1, hz.2⟩ ?_
    have : ((M.φ i j (z, 0)).1, (0 : P)) ∈ W := hzW
    rwa [e i j z hz.2] at this

variable {X : Gluing ι Q}

lemma back (hX : IsComplexManifold X) {i j : ι} {x : Q} (hx : x ∈ X.D i j) :
    X.φ j i (X.φ i j x) = x := by
  rw [(hX.cocycle i j i x hx (hX.mapsTo i j hx)).2, hX.refl i x (hX.subset i j hx)]

lemma diffAt (hX : IsComplexManifold X) {i j : ι} {x : Q} (hx : x ∈ X.D i j) :
    DifferentiableAt ℂ (X.φ i j) x :=
  ((hX.holomorphic i j).differentiableOn (by simp)).differentiableAt ((hX.isOpen i j).mem_nhds hx)

lemma chain (hX : IsComplexManifold X) {i j k : ι} {x : Q} (hx : x ∈ X.D i j)
    (hx' : X.φ i j x ∈ X.D j k) :
    fderiv ℂ (X.φ i k) x = (fderiv ℂ (X.φ j k) (X.φ i j x)).comp (fderiv ℂ (X.φ i j) x) := by
  rw [← fderiv_comp x (diffAt hX hx') (diffAt hX hx)]
  refine Filter.EventuallyEq.fderiv_eq ?_
  have ho := (hX.holomorphic i j).continuousOn.isOpen_inter_preimage (hX.isOpen i j)
    (hX.isOpen j k)
  filter_upwards [ho.mem_nhds ⟨hx, hx'⟩] with y hy
  exact (hX.cocycle i j k y hy.1 hy.2).2.symm

lemma deriv_refl (hX : IsComplexManifold X) {i : ι} {x : Q} (hx : x ∈ X.U i) :
    fderiv ℂ (X.φ i i) x = ContinuousLinearMap.id ℂ Q := by
  rw [← fderiv_id (𝕜 := ℂ) (x := x)]
  refine Filter.EventuallyEq.fderiv_eq ?_
  have ho : IsOpen (X.U i) := hX.self i ▸ hX.isOpen i i
  filter_upwards [ho.mem_nhds hx] with y hy using hX.refl i y hy

lemma inv_deriv (hX : IsComplexManifold X) {i j : ι} {x : Q} (hx : x ∈ X.D i j) :
    (fderiv ℂ (X.φ i j) x).comp (fderiv ℂ (X.φ j i) (X.φ i j x)) = ContinuousLinearMap.id ℂ Q := by
  have hy := hX.mapsTo i j hx
  have h := chain hX (i := j) (j := i) (k := j) hy (by rwa [back hX hx])
  rw [back hX hx, deriv_refl hX (hX.subset _ _ hy)] at h
  exact h.symm

lemma cotangent_manifold (hX : IsComplexManifold X) : IsComplexManifold (cotangent X) := by
  have ho : ∀ i j, IsOpen ((cotangent X).D i j) := fun i j =>
    (hX.isOpen i j).preimage continuous_fst
  have hs : ∀ i j, ContDiffOn ℂ ∞ ((cotangent X).φ i j) ((cotangent X).D i j) := by
    intro i j
    have h1 : ContDiffOn ℂ ∞ (fun y : Q × (Q →L[ℂ] ℂ) => X.φ i j y.1) ((cotangent X).D i j) :=
      (hX.holomorphic i j).comp contDiffOn_fst fun y hy => hy
    refine h1.prodMk (contDiffOn_snd.clm_comp ?_)
    exact ((contDiffOn_infty_iff_fderiv_of_isOpen (hX.isOpen j i)).1 (hX.holomorphic j i)).2.comp h1
      fun y hy => hX.mapsTo i j hy
  refine ⟨ho, fun i => ?_, fun i j y hy => hX.subset i j hy, hs, fun i j y hy => hX.mapsTo i j hy,
    ?_, ?_, ?_⟩
  · change Prod.fst ⁻¹' _ = Prod.fst ⁻¹' _
    rw [hX.self]
  · intro i y hy
    have hy' : y.1 ∈ X.U i := hy
    refine Prod.ext (hX.refl i _ hy') ?_
    change y.2.comp (fderiv ℂ (X.φ i i) (X.φ i i y.1)) = y.2
    rw [hX.refl i _ hy', deriv_refl hX hy', ContinuousLinearMap.comp_id]
  · intro i j k y hy hy'
    have hy1 : y.1 ∈ X.D i j := hy
    have hy2 : X.φ i j y.1 ∈ X.D j k := hy'
    have hc := hX.cocycle i j k _ hy1 hy2
    refine ⟨hc.1, Prod.ext hc.2 ?_⟩
    change (y.2.comp (fderiv ℂ (X.φ j i) (X.φ i j y.1))).comp
      (fderiv ℂ (X.φ k j) (X.φ j k (X.φ i j y.1))) =
      y.2.comp (fderiv ℂ (X.φ k i) (X.φ i k y.1))
    have hz := hX.mapsTo j k hy2
    have h := chain hX (i := k) (j := j) (k := i) hz (by rw [back hX hy2]; exact hX.mapsTo i j hy1)
    rw [back hX hy2, hc.2] at h
    rw [h, hc.2, ContinuousLinearMap.comp_assoc]
  · intro i j z hz w hw hne
    by_cases hid : z.1 ∈ X.D i j ∧ X.φ i j z.1 = w.1
    · have hz1 : z ∈ (cotangent X).D i j := hid.1
      have hne' : (cotangent X).φ i j z ≠ w := fun h => hne ⟨hz1, h⟩
      obtain ⟨A, B, hA, hB, hzA, hwB, hAB⟩ := t2_separation hne'
      refine ⟨(cotangent X).D i j ∩ (cotangent X).φ i j ⁻¹' A, B,
        (hs i j).continuousOn.isOpen_inter_preimage (ho i j) hA, hB, ⟨hz1, hzA⟩, hwB, ?_⟩
      intro y hy hyB
      exact Set.disjoint_left.1 hAB hy.1.2 hyB
    · obtain ⟨V, W, hV, hW, hzV, hwW, h⟩ := hX.separated i j _ hz _ hw hid
      exact ⟨Prod.fst ⁻¹' V, Prod.fst ⁻¹' W, hV.preimage continuous_fst,
        hW.preimage continuous_fst, hzV, hwW, fun y hy hyW => h _ ⟨hy.1, hy.2⟩ hyW⟩

end cot
end Aux402626
namespace Aux402626
open scoped ContDiff Topology
open Set Filter OMA.S_mo_402626

section kappa
variable {ι : Type} {Q P : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  [FiniteDimensional ℂ Q] [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]

/-- `α ↦ (p ↦ (a ↦ α((a,0),(0,p))))` -/
noncomputable def lam : ((Q × P) [⋀^Fin 2]→L[ℂ] ℂ) →L[ℂ] (P →L[ℂ] (Q →L[ℂ] ℂ)) :=
  let fl : ((Q × P) →L[ℂ] (Q × P) →L[ℂ] ℂ) →L[ℂ] ((Q × P) →L[ℂ] (Q × P) →L[ℂ] ℂ) :=
    ((ContinuousLinearMap.flipₗᵢ ℂ (Q × P) (Q × P) ℂ).toContinuousLinearEquiv : _ →L[ℂ] _)
  let a : ((Q × P) →L[ℂ] (Q × P) →L[ℂ] ℂ) →L[ℂ] (P →L[ℂ] (Q × P) →L[ℂ] ℂ) :=
    (ContinuousLinearMap.compL ℂ P (Q × P) ((Q × P) →L[ℂ] ℂ)).flip (ContinuousLinearMap.inr ℂ Q P)
  let b : (P →L[ℂ] (Q × P) →L[ℂ] ℂ) →L[ℂ] (P →L[ℂ] (Q →L[ℂ] ℂ)) :=
    ContinuousLinearMap.compL ℂ P ((Q × P) →L[ℂ] ℂ) (Q →L[ℂ] ℂ)
      ((ContinuousLinearMap.compL ℂ Q (Q × P) ℂ).flip (ContinuousLinearMap.inl ℂ Q P))
  b.comp (a.comp (fl.comp bi))

omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
lemma lam_apply (α : (Q × P) [⋀^Fin 2]→L[ℂ] ℂ) (p : P) (a : Q) :
    lam α p a = bi α (a, 0) (0, p) := rfl

lemma finrank_dual : Module.finrank ℂ (Q →L[ℂ] ℂ) = Module.finrank ℂ Q := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Q) (F' := ℂ)).finrank_eq]
  exact Subspace.dual_finrank_eq

omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
lemma iso_bi {α : (Q × P) [⋀^Fin 2]→L[ℂ] ℂ} (h : res pQ α = 0) (a b : Q) :
    bi α (a, 0) (b, 0) = 0 := by
  have := congrArg (fun β => bi β (a, 0) (b, 0)) h
  simpa [bi_res] using this

lemma lam_equiv (hdim : Module.finrank ℂ Q = Module.finrank ℂ P)
    {α : (Q × P) [⋀^Fin 2]→L[ℂ] ℂ} (h : res pQ α = 0)
    (hn : ∀ v, (∀ w, α ![v, w] = 0) → v = 0) :
    ∃ e : P ≃L[ℂ] (Q →L[ℂ] ℂ), (e : P →L[ℂ] (Q →L[ℂ] ℂ)) = lam α := by
  let μ : Q →ₗ[ℂ] (P →L[ℂ] ℂ) :=
    { toFun := fun a => (bi α (a, 0)).comp (ContinuousLinearMap.inr ℂ Q P)
      map_add' := by
        intro a b
        have : ((a + b, 0) : Q × P) = (a, 0) + (b, 0) := by simp
        rw [this, map_add]; rfl
      map_smul' := by
        intro c a
        have : ((c • a, 0) : Q × P) = c • (a, 0) := by simp
        rw [this, map_smul]; rfl }
  have hμ : ∀ a p, μ a p = bi α (a, 0) (0, p) := fun a p => rfl
  have hinj : Function.Injective μ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have := hn (a, 0) fun w => by
      rw [← bi_apply]
      have e : w = (w.1, 0) + (0, w.2) := by simp
      rw [e, map_add, iso_bi h, ← hμ, ha]; simp
    exact congrArg Prod.fst this
  have hsurj : Function.Surjective μ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_dual, hdim])).1 hinj
  have hl : Function.Injective (lam α : P →ₗ[ℂ] (Q →L[ℂ] ℂ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun f => ?_
    obtain ⟨a, rfl⟩ := hsurj f
    rw [hμ, ← lam_apply]
    exact DFunLike.congr_fun hp a
  let e := LinearEquiv.ofInjectiveOfFinrankEq (lam α : P →ₗ[ℂ] (Q →L[ℂ] ℂ)) hl
    (by rw [finrank_dual, hdim])
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  ext p a
  rfl

noncomputable def kap (Ω : Q × P → (Q × P) [⋀^Fin 2]→L[ℂ] ℂ) (x : Q × P) : Q × (Q →L[ℂ] ℂ) :=
  (x.1, lam (Ω (x.1, 0)) x.2)

variable {M : Gluing ι (Q × P)} {Ω : ι → Q × P → (Q × P) [⋀^Fin 2]→L[ℂ] ℂ}

omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
lemma mem0 {i : ι} {x : Q × P} : x ∈ (fibre (tot M) 0).U i ↔ (x.1, (0 : P)) ∈ M.U i := by
  change dil ((0 : ℂ), x) ∈ M.U i ↔ _
  rw [dil_zero rfl]

omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
lemma mem0' {i j : ι} {x : Q × P} :
    x ∈ (fibre (tot M) 0).D i j ↔ (x.1, (0 : P)) ∈ M.D i j := by
  change dil ((0 : ℂ), x) ∈ M.D i j ↔ _
  rw [dil_zero rfl]

omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
lemma diffM (hM : IsComplexManifold M) {i j : ι} {x : Q × P} (hx : x ∈ M.D i j) :
    DifferentiableAt ℂ (M.φ i j) x :=
  ((hM.holomorphic i j).differentiableOn (by simp)).differentiableAt ((hM.isOpen i j).mem_nhds hx)

omit [FiniteDimensional ℂ Q] [FiniteDimensional ℂ P] in
lemma normal (hM : IsComplexManifold M) {i j : ι} {x : Q × P}
    (hx : (x.1, (0 : P)) ∈ M.D i j) : (fibre (tot M) 0).φ i j x =
      ((M.φ i j (x.1, 0)).1, (fderiv ℂ (M.φ i j) (x.1, 0) (0, x.2)).2) := by
  refine Prod.ext ?_ ?_
  · change (M.φ i j (dil (0, x))).1 = _
    rw [dil_zero rfl]
  · change ext0 (fun x => (M.φ i j x).2) (0, x) = _
    unfold ext0
    rw [if_pos rfl, ((diffM hM hx).hasFDerivAt.snd).fderiv]
    rfl

lemma kap_diffAt (hM : IsComplexManifold M) (hΩ : IsSymplectic M Ω) {i : ι} {x : Q × P}
    (hx : (x.1, (0 : P)) ∈ M.U i) :
    HasFDerivAt (kap (Ω i)) ((ContinuousLinearMap.fst ℂ Q P).prod
      ((lam (Ω i (x.1, 0))).comp (ContinuousLinearMap.snd ℂ Q P) +
        (lam.comp ((fderiv ℂ (Ω i) (x.1, 0)).comp pQ)).flip x.2)) x := by
  have h1 : HasFDerivAt (Ω i) (fderiv ℂ (Ω i) (x.1, 0)) (pQ x) :=
    (((hΩ.holomorphic i).differentiableOn (by simp)).differentiableAt
      ((isOpen_U hM i).mem_nhds hx)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Q × P => lam (Ω i (pQ y)))
      (lam.comp ((fderiv ℂ (Ω i) (x.1, 0)).comp pQ)) x :=
by
    have h3 : HasFDerivAt (fun y : Q × P => Ω i (pQ y))
        ((fderiv ℂ (Ω i) (x.1, 0)).comp pQ) x :=
      h1.comp x (pQ : Q × P →L[ℂ] Q × P).hasFDerivAt
    exact clm_fd (Z := P →L[ℂ] (Q →L[ℂ] ℂ)) lam h3
  exact hasFDerivAt_fst.prodMk (h2.clm_apply hasFDerivAt_snd)

lemma kap_deriv (hM : IsComplexManifold M) (hΩ : IsSymplectic M Ω) {i : ι} {x : Q × P}
    (hx : (x.1, (0 : P)) ∈ M.U i) (v : Q × P) : fderiv ℂ (kap (Ω i)) x v =
      (v.1, lam (Ω i (x.1, 0)) v.2 + lam (fderiv ℂ (Ω i) (x.1, 0) (v.1, 0)) x.2) := by
  rw [(kap_diffAt hM hΩ hx).fderiv]
  rfl

lemma sg_zero (hM : IsComplexManifold M) (hΩ : IsSymplectic M Ω) {i : ι} {x : Q × P}
    (hx : (x.1, (0 : P)) ∈ M.U i) (v w : Q × P) : bi (sg (Ω i) (0, x)) v w =
      bi (fderiv ℂ (Ω i) (x.1, 0) (0, x.2)) (v.1, 0) (w.1, 0)
        + bi (Ω i (x.1, 0)) (v.1, 0) (0, w.2) + bi (Ω i (x.1, 0)) (0, v.2) (w.1, 0) := by
  have h1 : HasFDerivAt (Ω i) (fderiv ℂ (Ω i) (x.1, 0)) (x.1, 0) :=
    (((hΩ.holomorphic i).differentiableOn (by simp)).differentiableAt
      ((isOpen_U hM i).mem_nhds hx)).hasFDerivAt
  have h2 : HasFDerivAt (fun y => res pQ (Ω i y)) ((res pQ).comp (fderiv ℂ (Ω i) (x.1, 0)))
      (x.1, 0) := clm_fd (res pQ) h1
  have z0 : ∀ β : (Q × P) [⋀^Fin 2]→L[ℂ] ℂ, ((0 : ℂ), x).1 • β = 0 := fun β => zero_smul ℂ β
  unfold sg ext0
  rw [if_pos rfl, dil_zero rfl, z0]
  simp only [h2.fderiv, zero_smul, add_zero, map_add, map_sub, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, bi_res]
  rw [bi_split1 (Ω i (x.1, 0)) v w]
  simp only [pQ_apply, pP_apply]
  ring

lemma closed_id (hΩ : IsSymplectic M Ω) {i : ι} {x : Q × P} (hx : x ∈ M.U i) (u v w : Q × P) :
    bi (fderiv ℂ (Ω i) x u) v w - bi (fderiv ℂ (Ω i) x v) u w + bi (fderiv ℂ (Ω i) x w) u v = 0 := by
  have h := DFunLike.congr_fun (hΩ.closed i x hx) ![u, v, w]
  unfold extDeriv at h
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three] at h
  have e0 : Fin.removeNth 0 ![u, v, w] = ![v, w] := by funext i; fin_cases i <;> rfl
  have e1 : Fin.removeNth 1 ![u, v, w] = ![u, w] := by funext i; fin_cases i <;> rfl
  have e2 : Fin.removeNth 2 ![u, v, w] = ![u, v] := by funext i; fin_cases i <;> rfl
  rw [e0, e1, e2] at h
  simp only [bi_apply]
  simpa [sub_eq_add_neg] using h

lemma kap_form (hM : IsComplexManifold M) (hΩ : IsSymplectic M Ω) {i : ι} {x : Q × P}
    (hx : (x.1, (0 : P)) ∈ M.U i) (v w : Q × P) :
    canonicalForm (fderiv ℂ (kap (Ω i)) x v) (fderiv ℂ (kap (Ω i)) x w) =
      bi (sg (Ω i) (0, x)) v w := by
  rw [kap_deriv hM hΩ hx, kap_deriv hM hΩ hx, sg_zero hM hΩ hx]
  unfold canonicalForm
  simp only [ContinuousLinearMap.add_apply, lam_apply]
  have h := closed_id hΩ hx (0, x.2) (v.1, 0) (w.1, 0)
  rw [bi_swap (fderiv ℂ (Ω i) (x.1, 0) (v.1, 0)) (0, x.2),
    bi_swap (fderiv ℂ (Ω i) (x.1, 0) (w.1, 0)) (0, x.2)] at h
  rw [bi_swap (Ω i (x.1, 0)) (0, v.2)]
  linear_combination -h

lemma nondeg_zero (hdim : Module.finrank ℂ Q = Module.finrank ℂ P)
    (hM : IsComplexManifold M) (hΩ : IsSymplectic M Ω) (hI : Iso M Ω) {i : ι} {x : Q × P}
    (hx : (x.1, (0 : P)) ∈ M.U i) (v : Q × P) (h : ∀ w, bi (sg (Ω i) (0, x)) v w = 0) : v = 0 := by
  obtain ⟨e, he⟩ := lam_equiv hdim (hI i _ hx) (hΩ.nondegenerate i _ hx)
  have he' : ∀ p, e p = lam (Ω i (x.1, 0)) p := fun p => DFunLike.congr_fun he p
  have h1 : ∀ p : P, lam (Ω i (x.1, 0)) p v.1 = 0 := by
    intro p
    have := h (0, p)
    rw [sg_zero hM hΩ hx] at this
    simp only [Prod.mk_zero_zero, map_zero, zero_add, add_zero] at this
    exact this
  have h2 : v.1 = 0 := by
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun f => ?_
    rw [← e.apply_symm_apply f, he']
    exact h1 _
  have h3 : lam (Ω i (x.1, 0)) v.2 = 0 := by
    ext a
    have := h (a, 0)
    rw [sg_zero hM hΩ hx, h2] at this
    simp only [Prod.mk_zero_zero, map_zero, zero_add, ContinuousLinearMap.zero_apply] at this
    rw [lam_apply, bi_swap, this]; simp
  refine Prod.ext h2 (e.injective ?_)
  rw [he', h3, Prod.snd_zero, map_zero]

lemma kap_biholo (hdim : Module.finrank ℂ Q = Module.finrank ℂ P)
    (hM : IsComplexManifold M) (hP : Pres M) (hΩ : IsSymplectic M Ω) (hI : Iso M Ω) :
    IsBiholomorphism (fibre (tot M) 0) (cotangent (zeroLocus M)) fun i => kap (Ω i) := by
  have hz : ContDiff ℂ ∞ fun q : Q => (q, (0 : P)) := by fun_prop
  have hl : ∀ i, ContDiffOn ℂ ∞ (fun q : Q => lam (Ω i (q, 0))) ((zeroLocus M).U i) := by
    intro i
    have h3 : ContDiffOn ℂ ∞ (fun q : Q => Ω i (q, 0)) ((zeroLocus M).U i) :=
      (hΩ.holomorphic i).comp hz.contDiffOn fun q hq => hq
    exact clm_cd (Z := P →L[ℂ] (Q →L[ℂ] ℂ)) lam h3
  have hX := zeroLocus_manifold hM hP
  refine ⟨fun i => ?_, fun i x hx => mem0.1 hx, fun i => ?_, fun i j x hx => mem0', ?_⟩
  · exact contDiffOn_fst.prodMk (((hl i).comp contDiffOn_fst fun x hx => mem0.1 hx).clm_apply
      contDiffOn_snd)
  · refine ⟨fun y => (y.1, (lam (Ω i (y.1, 0))).inverse y.2), ?_, fun y hy => mem0.2 hy, ?_, ?_⟩
    · refine contDiffOn_fst.prodMk (ContDiffOn.clm_apply ?_ contDiffOn_snd)
      intro y hy
      obtain ⟨e, he⟩ := lam_equiv hdim (hI i _ hy) (hΩ.nondegenerate i _ hy)
      have h1 : ContDiffAt ℂ ∞ ContinuousLinearMap.inverse (lam (Ω i (y.1, 0))) := by
        haveI : CompleteSpace P := FiniteDimensional.complete ℂ P
        rw [← he]; exact contDiffAt_map_inverse e
      exact h1.comp_contDiffWithinAt (f := fun y : Q × (Q →L[ℂ] ℂ) => lam (Ω i (y.1, 0))) y
        (((hl i).comp contDiffOn_fst fun x hx => hx) y hy)
    · intro x hx
      obtain ⟨e, he⟩ := lam_equiv hdim (hI i _ (mem0.1 hx)) (hΩ.nondegenerate i _ (mem0.1 hx))
      refine Prod.ext rfl ?_
      change (lam (Ω i (x.1, 0))).inverse (lam (Ω i (x.1, 0)) x.2) = x.2
      rw [← he, ContinuousLinearMap.inverse_equiv]
      exact e.symm_apply_apply _
    · intro y hy
      obtain ⟨e, he⟩ := lam_equiv hdim (hI i _ hy) (hΩ.nondegenerate i _ hy)
      refine Prod.ext rfl ?_
      change lam (Ω i (y.1, 0)) ((lam (Ω i (y.1, 0))).inverse y.2) = y.2
      rw [← he, ContinuousLinearMap.inverse_equiv]
      exact e.apply_symm_apply _
  · intro i j x hx
    have hx' : (x.1, (0 : P)) ∈ M.D i j := mem0'.1 hx
    have hxX : x.1 ∈ (zeroLocus M).D i j := hx'
    have e0 : ((M.φ i j (x.1, 0)).1, (0 : P)) = M.φ i j (x.1, 0) :=
      Prod.ext rfl (hP.zero hx').symm
    rw [normal hM hx']
    refine Prod.ext rfl ?_
    ext a
    change bi (Ω j ((M.φ i j (x.1, 0)).1, 0)) (a, 0)
      (0, (fderiv ℂ (M.φ i j) (x.1, 0) (0, x.2)).2) =
      bi (Ω i (x.1, 0)) (fderiv ℂ ((zeroLocus M).φ j i) ((zeroLocus M).φ i j x.1) a, 0) (0, x.2)
    set c := fderiv ℂ ((zeroLocus M).φ j i) ((zeroLocus M).φ i j x.1) a with hc
    have hca : fderiv ℂ ((zeroLocus M).φ i j) x.1 c = a :=
      DFunLike.congr_fun (inv_deriv hX hxX) a
    have hD : fderiv ℂ (M.φ i j) (x.1, 0) (c, 0) = (a, 0) := by
      have g1 : HasFDerivAt (fun q : Q => M.φ i j (q, 0)) ((fderiv ℂ (M.φ i j) (x.1, 0)).comp
          (ContinuousLinearMap.inl ℂ Q P)) x.1 :=
        (diffM hM hx').hasFDerivAt.comp x.1 (hasFDerivAt_prodMk_left x.1 (0 : P))
      have g2 : HasFDerivAt (fun q : Q => ((zeroLocus M).φ i j q, (0 : P)))
          ((fderiv ℂ ((zeroLocus M).φ i j) x.1).prod 0) x.1 :=
        (diffAt hX hxX).hasFDerivAt.prodMk (hasFDerivAt_const _ _)
      have g3 : (fun q : Q => M.φ i j (q, 0)) =ᶠ[𝓝 x.1]
          fun q : Q => ((zeroLocus M).φ i j q, (0 : P)) := by
        filter_upwards [(hX.isOpen i j).mem_nhds hxX] with q hq
        exact Prod.ext rfl (hP.zero hq)
      have g4 := DFunLike.congr_fun (g1.unique (g2.congr_of_eventuallyEq g3)) c
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hca] at g4
      exact g4
    have key := hΩ.compatible i j _ hx' (c, 0) (0, x.2)
    rw [← bi_apply, ← bi_apply, hD, ← e0] at key
    rw [← key]
    set n := fderiv ℂ (M.φ i j) (x.1, 0) (0, x.2)
    have en : n = (n.1, 0) + (0, n.2) := by simp
    have hy : ((M.φ i j (x.1, 0)).1, (0 : P)) ∈ M.U j := by
      rw [e0]; exact hM.subset _ _ (hM.mapsTo i j hx')
    conv_rhs => rw [en, map_add, iso_bi (hI j _ hy), zero_add]

lemma fibre_deriv (hM : IsComplexManifold M) (hP : Pres M) {i j : ι} {t : ℂ} {x : Q × P}
    (hx : x ∈ (fibre (tot M) t).D i j) (v : Q × P) :
    fderiv ℂ ((fibre (tot M) t).φ i j) x v = (fderiv ℂ ((tot M).φ i j) (t, x) (0, v)).2 := by
  have h1 := (((tot_smooth hM hP i j).differentiableOn (by simp)).differentiableAt
    (((tot_manifold hM hP).isOpen i j).mem_nhds hx)).hasFDerivAt
  have h2 : HasFDerivAt ((fibre (tot M) t).φ i j) _ x :=
    (h1.comp x (hasFDerivAt_prodMk_right t x)).snd
  rw [h2.fderiv]
  rfl

lemma fibre_symplectic (hdim : Module.finrank ℂ Q = Module.finrank ℂ P)
    (hM : IsComplexManifold M) (hP : Pres M) (hΩ : IsSymplectic M Ω) (hI : Iso M Ω) (t : ℂ) :
    IsSymplectic (fibre (tot M) t) fun i x => sg (Ω i) (t, x) := by
  have hs : ContDiff ℂ ∞ fun x : Q × P => (t, x) := by fun_prop
  refine ⟨fun i => (sg_smooth' hM hΩ hI i).comp hs.contDiffOn fun x hx => hx,
    fun i x hx => sg_closed hM hP hΩ hI i (t, x) hx, ?_, ?_⟩
  · intro i x hx v hv
    simp only [← bi_apply] at hv
    by_cases ht : t = 0
    · subst ht
      exact nondeg_zero hdim hM hΩ hI (mem0.1 hx) v hv
    · have h1 : dl t v = 0 := by
        refine hΩ.nondegenerate i _ hx _ fun w => ?_
        have := sg_spec' hI hx v (dl t⁻¹ w)
        simp only at this
        rw [hv, mul_zero] at this
        have e : dl t (dl t⁻¹ w) = w := by simp [dl_apply, smul_smul, ht]
        rw [e] at this
        rw [← bi_apply]; exact this.symm
      rw [dl_apply, Prod.mk_eq_zero, smul_eq_zero_iff_right ht] at h1
      exact Prod.ext h1.1 h1.2
  · intro i j x hx v w
    rw [fibre_deriv hM hP hx, fibre_deriv hM hP hx, ← bi_apply, ← bi_apply]
    exact sg_compat hM hP hΩ hI i j v w (t, x) hx

lemma fibre_biholo (hM : IsComplexManifold M) (hP : Pres M) {t : ℂ} (ht : t ≠ 0) :
    IsBiholomorphism (fibre (tot M) t) M fun _ x => (x.1, t • x.2) := by
  refine ⟨fun i => by fun_prop, fun i x hx => hx, fun i => ?_, fun i j x hx => Iff.rfl, ?_⟩
  · refine ⟨fun y => (y.1, t⁻¹ • y.2), by fun_prop, ?_, ?_, ?_⟩
    · intro y hy
      change (y.1, t • t⁻¹ • y.2) ∈ M.U i
      rwa [smul_smul, mul_inv_cancel₀ ht, one_smul]
    · intro x _
      simp [smul_smul, ht]
    · intro x _
      simp [smul_smul, ht]
  · intro i j x hx
    exact hP.dil (z := (t, x)) hx

end kappa
end Aux402626

open Aux402626 in
theorem OMA.solution : type_of% @OMA.S_mo_402626.main := by
  intro ι Q P _ _ _ _ _ _ hdim M hM Ω hΩ hX
  have hP : Pres M := hX.locus
  have hI : Iso M Ω := fun i q hq => iso_res (hX.isotropic i q hq)
  have hT := tot_manifold hM hP
  refine ⟨tot M, fun i t x => sg (Ω i) (t, x), fun i => kap (Ω i), hT, fun _ _ _ _ => rfl,
    fun i => sg_smooth' hM hΩ hI i,
    fun t => ⟨fibre_manifold hT (fun _ _ _ _ => rfl) t, fibre_symplectic hdim hM hP hΩ hI t⟩,
    ?_, fun t ht => ⟨fibre_biholo hM hP ht, ?_⟩, fun i j x hx => normal hM (mem0'.1 hx),
    cotangent_manifold (zeroLocus_manifold hM hP), kap_biholo hdim hM hP hΩ hI, ?_, ?_⟩
  · intro i t q
    change dil (t, (q, (0 : P))) ∈ M.U i ↔ _
    simp [dil]
  · intro i x hx v w
    have h := (sg_spec' hI hx v w).symm
    rw [dl_apply, dl_apply] at h
    rw [← bi_apply, ← bi_apply]
    exact h
  · intro i q _
    exact Prod.ext rfl (map_zero _)
  · intro i x hx v w
    rw [← bi_apply]
    exact kap_form hM hΩ (mem0.1 hx) v w
