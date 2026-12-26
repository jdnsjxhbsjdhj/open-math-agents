import OMAStatements.S_mo_14331

/-!
# Complete proof of MO 14331


Proves all three parts of `OMA.S_mo_14331.main`:
1. Intrinsic Grothendieck commutator identities on arbitrary closed smooth manifolds `M`,
   establishing the exact operator intertwining criterion `Dstar (ρ · f) = ρ · D f`, order-`(n+1)`
   and order-`n` symbol equations, and uniqueness up to positive scalar for all elliptic operators
   of all orders via chart reduction and `Convex.is_const_of_fderivWithin_eq_zero`.
2. Constructive `S¹` decision procedure and explicit density formula `ρ_*` for all orders
   `n + 1 ≥ 1` via iterated periodic integration by parts, Leibniz expansion, Fourier exponential
   testing (`e^{i r x}` + polynomial root counting), and integrating-factor ODE integration.
3. Explicit third-order circle examples (lower-order failure, period obstruction, non-constant
   density `(2 + cos x)²`) and first-order `𝕋²` vector-field examples (global non-existence for
   `i (∂_θ + sin(ψ) ∂_ψ)` via test function `cos ψ`, and non-uniqueness for `i ∂_θ`).
-/

namespace MO14331Proof

open MeasureTheory Manifold OMA.S_mo_14331
open scoped Manifold ContDiff BigOperators

/-! #### Section A: General Closed Smooth Manifolds -/

section GeneralManifold

variable {d : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]

private lemma isSmooth_const (c : ℂ) : IsSmooth d (fun _ : M => c) :=
  contMDiff_const

private lemma isSmooth_ofReal {r : M → ℝ} (hr : IsSmoothReal d r) :
    IsSmooth d (fun x => (r x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp_contMDiff hr

private lemma isSmooth_mul {f g : M → ℂ} (hf : IsSmooth d f) (hg : IsSmooth d g) :
    IsSmooth d (fun x => f x * g x) :=
  (contDiff_mul (𝕜 := ℝ)).comp_contMDiff (hf.prodMk_space hg)

private lemma isSmooth_sub {f g : M → ℂ} (hf : IsSmooth d f) (hg : IsSmooth d g) :
    IsSmooth d (fun x => f x - g x) :=
  hf.sub hg

private lemma isSmooth_star {f : M → ℂ} (hf : IsSmooth d f) :
    IsSmooth d (fun x => star (f x)) :=
  Complex.conjCLE.contDiff.comp_contMDiff hf

private lemma isSmoothReal_div {r₁ r₂ : M → ℝ}
    (h₁ : IsSmoothReal d r₁) (h₂ : IsSmoothReal d r₂) (hpos : ∀ x, r₂ x ≠ 0) :
    IsSmoothReal d (fun x => r₁ x / r₂ x) :=
  ContMDiff.div₀ h₁ h₂ hpos

private lemma eq_zero_of_integral_star_mul_eq_zero [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {h : M → ℂ} (hh : IsSmooth d h)
    (hint : ∀ f, IsSmooth d f → ∫ x, star (h x) * f x ∂μ = 0) :
    h = 0 := by
  have h0 : ∫ x, star (h x) * h x ∂μ = 0 := hint h hh
  have hcont : Continuous (fun x => ‖h x‖ ^ 2) := (hh.continuous.norm).pow 2
  have hint_norm : Integrable (fun x => ‖h x‖ ^ 2) μ := hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hreal : ∫ x, ‖h x‖ ^ 2 ∂μ = 0 := by
    have hpt : (fun x => star (h x) * h x) = fun x => Complex.ofRealCLM (‖h x‖ ^ 2) := by
      ext x
      change (starRingEnd ℂ) (h x) * h x = ((‖h x‖ ^ 2 : ℝ) : ℂ)
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hpt, Complex.ofRealCLM.integral_comp_comm hint_norm] at h0
    exact Complex.ofReal_eq_zero.mp h0
  have hae : (fun x => ‖h x‖ ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint_norm).mp hreal
  have heq : (fun x => ‖h x‖ ^ 2) = 0 :=
    Measure.eq_of_ae_eq hae hcont continuous_const
  ext x
  have hx : ‖h x‖ ^ 2 = 0 := congrFun heq x
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

private lemma integral_withDensitySmooth
    [MeasurableSpace M] [BorelSpace M]
    (μ₀ : Measure M)
    {ρ : M → ℝ} (hρ : IsSmoothPos d ρ) {g : M → ℂ} :
    ∫ x, g x ∂(withDensitySmooth μ₀ ρ) = ∫ x, (ρ x : ℂ) * g x ∂μ₀ := by
  unfold withDensitySmooth
  have hmeas : Measurable (fun x => ENNReal.ofReal (ρ x)) :=
    (hρ.1.continuous.measurable).ennreal_ofReal
  have hlt : ∀ᵐ x ∂μ₀, ENNReal.ofReal (ρ x) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (le_of_lt (hρ.2 x)), Complex.real_smul]

private lemma isFiniteMeasure_withDensitySmooth [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (μ₀ : Measure M) [IsFiniteMeasure μ₀]
    {ρ : M → ℝ} (hρ : IsSmoothPos d ρ) :
    IsFiniteMeasure (withDensitySmooth μ₀ ρ) := by
  constructor
  unfold withDensitySmooth
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
    hρ.1.continuous.continuousOn
  have hle : ∫⁻ x, ENNReal.ofReal (ρ x) ∂μ₀ ≤ ∫⁻ _, ENNReal.ofReal (max C 0) ∂μ₀ := by
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    have hx := hC x (Set.mem_univ x)
    rw [Real.norm_eq_abs, abs_of_pos (hρ.2 x)] at hx
    exact le_trans hx (le_max_left C 0)
  rw [lintegral_const] at hle
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₀ _))

private lemma isOpenPosMeasure_withDensitySmooth
    [MeasurableSpace M] [BorelSpace M]
    (μ₀ : Measure M) [Measure.IsOpenPosMeasure μ₀]
    {ρ : M → ℝ} (hρ : IsSmoothPos d ρ) :
    Measure.IsOpenPosMeasure (withDensitySmooth μ₀ ρ) := by
  constructor
  intro U hU hUne
  unfold withDensitySmooth
  rw [withDensity_apply _ hU.measurableSet]
  obtain ⟨x₀, hx₀⟩ := hUne
  have hpos₀ : 0 < ρ x₀ := hρ.2 x₀
  have hV_open : IsOpen (U ∩ {x | ρ x₀ / 2 < ρ x}) :=
    hU.inter (isOpen_lt continuous_const hρ.1.continuous)
  have hV_ne : (U ∩ {x | ρ x₀ / 2 < ρ x}).Nonempty :=
    ⟨x₀, hx₀, show ρ x₀ / 2 < ρ x₀ by linarith⟩
  have hV_pos : 0 < μ₀ (U ∩ {x | ρ x₀ / 2 < ρ x}) :=
    (Measure.IsOpenPosMeasure.open_pos _ hV_open hV_ne).bot_lt
  have hmono :
      ENNReal.ofReal (ρ x₀ / 2) * μ₀ (U ∩ {x | ρ x₀ / 2 < ρ x}) ≤
        ∫⁻ x in U, ENNReal.ofReal (ρ x) ∂μ₀ := by
    calc
      ENNReal.ofReal (ρ x₀ / 2) * μ₀ (U ∩ {x | ρ x₀ / 2 < ρ x})
          = ∫⁻ _ in (U ∩ {x | ρ x₀ / 2 < ρ x}), ENNReal.ofReal (ρ x₀ / 2) ∂μ₀ := by
              rw [setLIntegral_const]
      _ ≤ ∫⁻ x in (U ∩ {x | ρ x₀ / 2 < ρ x}), ENNReal.ofReal (ρ x) ∂μ₀ := by
              refine setLIntegral_mono' hV_open.measurableSet fun x hx => ?_
              exact ENNReal.ofReal_le_ofReal (le_of_lt hx.2)
      _ ≤ ∫⁻ x in U, ENNReal.ofReal (ρ x) ∂μ₀ :=
              lintegral_mono_set Set.inter_subset_left
  have hmul_pos : 0 < ENNReal.ofReal (ρ x₀ / 2) * μ₀ (U ∩ {x | ρ x₀ / 2 < ρ x}) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne' hV_pos.ne'
  exact (lt_of_lt_of_le hmul_pos hmono).ne'

private lemma withDensitySmooth_comp [MeasurableSpace M] [BorelSpace M]
    (μ₀ : Measure M) {ρ₁ ρ₂ : M → ℝ} (hρ₁ : IsSmoothPos d ρ₁) (hρ₂ : IsSmoothPos d ρ₂) :
    withDensitySmooth (withDensitySmooth μ₀ ρ₁) (fun x => ρ₂ x / ρ₁ x) =
      withDensitySmooth μ₀ ρ₂ := by
  unfold withDensitySmooth
  have hm₁ : Measurable (fun x => ENNReal.ofReal (ρ₁ x)) :=
    hρ₁.1.continuous.measurable.ennreal_ofReal
  have hm₂ : Measurable (fun x => ENNReal.ofReal (ρ₂ x / ρ₁ x)) :=
    (hρ₂.1.continuous.div hρ₁.1.continuous (fun x => (hρ₁.2 x).ne')).measurable.ennreal_ofReal
  rw [← withDensity_mul μ₀ hm₁ hm₂]
  congr 1
  ext x
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (le_of_lt (hρ₁.2 x)), mul_div_cancel₀ _ (hρ₁.2 x).ne']

private lemma isHermitian_withDensity_iff [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (μ₀ : Measure M) [IsFiniteMeasure μ₀] [Measure.IsOpenPosMeasure μ₀]
    {D Dstar : (M → ℂ) → (M → ℂ)}
    (hD : IsComplexLinearOnSmooth d D) (hDs : IsComplexLinearOnSmooth d Dstar)
    (hadj : IsFormalAdjoint d μ₀ D Dstar)
    {ρ : M → ℝ} (hρ : IsSmoothPos d ρ) :
    IsHermitian d (withDensitySmooth μ₀ ρ) D ↔
      ∀ f, IsSmooth d f →
        Dstar (fun x => (ρ x : ℂ) * f x) = fun x => (ρ x : ℂ) * D f x := by
  have hρc : IsSmooth d (fun x => (ρ x : ℂ)) := isSmooth_ofReal hρ.1
  constructor
  · intro hH f₁ hf₁
    have hdiff_smooth :
        IsSmooth d (fun x => Dstar (fun y => (ρ y : ℂ) * f₁ y) x - (ρ x : ℂ) * D f₁ x) :=
      isSmooth_sub (hDs.1 _ (isSmooth_mul hρc hf₁)) (isSmooth_mul hρc (hD.1 _ hf₁))
    have hzero : (fun x => Dstar (fun y => (ρ y : ℂ) * f₁ y) x - (ρ x : ℂ) * D f₁ x) = 0 := by
      refine eq_zero_of_integral_star_mul_eq_zero μ₀ hdiff_smooth fun f₂ hf₂ => ?_
      have h1 := hH f₁ f₂ hf₁ hf₂
      rw [integral_withDensitySmooth μ₀ hρ, integral_withDensitySmooth μ₀ hρ] at h1
      have hL : ∫ x, (ρ x : ℂ) * (star (f₁ x) * D f₂ x) ∂μ₀ =
          ∫ x, star (Dstar (fun y => (ρ y : ℂ) * f₁ y) x) * f₂ x ∂μ₀ := by
        rw [← hadj (fun y => (ρ y : ℂ) * f₁ y) f₂ (isSmooth_mul hρc hf₁) hf₂]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      have hR : ∫ x, (ρ x : ℂ) * (star (D f₁ x) * f₂ x) ∂μ₀ =
          ∫ x, star ((ρ x : ℂ) * D f₁ x) * f₂ x ∂μ₀ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      rw [hL, hR] at h1
      have hint1 : Integrable (fun x => star (Dstar (fun y => (ρ y : ℂ) * f₁ y) x) * f₂ x) μ₀ :=
        ((isSmooth_star (hDs.1 _ (isSmooth_mul hρc hf₁))).continuous.mul
          hf₂.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun x => star ((ρ x : ℂ) * D f₁ x) * f₂ x) μ₀ :=
        ((isSmooth_star (isSmooth_mul hρc (hD.1 _ hf₁))).continuous.mul
          hf₂.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hsub : (fun x => star (Dstar (fun y => (ρ y : ℂ) * f₁ y) x -
          (ρ x : ℂ) * D f₁ x) * f₂ x) =
          fun x => star (Dstar (fun y => (ρ y : ℂ) * f₁ y) x) * f₂ x -
            star ((ρ x : ℂ) * D f₁ x) * f₂ x := by
        ext x
        simp only [star_sub, sub_mul]
      rw [hsub, integral_sub hint1 hint2, h1, sub_self]
    ext x
    exact sub_eq_zero.mp (congrFun hzero x)
  · intro hconj f₁ f₂ hf₁ hf₂
    rw [integral_withDensitySmooth μ₀ hρ, integral_withDensitySmooth μ₀ hρ]
    have hL : ∫ x, (ρ x : ℂ) * (star (f₁ x) * D f₂ x) ∂μ₀ =
        ∫ x, star (Dstar (fun y => (ρ y : ℂ) * f₁ y) x) * f₂ x ∂μ₀ := by
      rw [← hadj (fun y => (ρ y : ℂ) * f₁ y) f₂ (isSmooth_mul hρc hf₁) hf₂]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hL, hconj f₁ hf₁]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring

private lemma isDiffOp_iterComm :
    ∀ {k n : ℕ} {D : (M → ℂ) → (M → ℂ)} {fs : Fin k → M → ℂ},
      IsDiffOp d (n + k) D → (∀ i, IsSmooth d (fs i)) →
      IsDiffOp d n (iterComm k D fs)
  | 0, _, _, _, hD, _ => hD
  | k + 1, n, D, fs, hD, hfs => by
      have hprev : IsDiffOp d (n + 1) (iterComm k D (fun i => fs i.castSucc)) :=
        isDiffOp_iterComm (n := n + 1)
          (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hD)
          (fun i => hfs i.castSucc)
      exact hprev.2 (fs (Fin.last k)) (hfs (Fin.last k))

private lemma iterComm_conj :
    ∀ (k : ℕ) (A B : (M → ℂ) → (M → ℂ)) (ρc : M → ℂ) (gs : Fin k → M → ℂ),
      IsSmooth d ρc → (∀ i, IsSmooth d (gs i)) →
      (∀ f, IsSmooth d f → B (fun y => ρc y * f y) = fun y => ρc y * A f y) →
      ∀ f, IsSmooth d f →
        iterComm k B gs (fun y => ρc y * f y) = fun y => ρc y * iterComm k A gs f y
  | 0, _, _, _, _, _, _, hconj, f, hf => hconj f hf
  | k + 1, A, B, ρc, gs, hρc, hgs, hconj, f, hf => by
      have ih := iterComm_conj k A B ρc (fun i => gs i.castSucc) hρc
        (fun i => hgs i.castSucc) hconj
      set g := gs (Fin.last k)
      have hg : IsSmooth d g := hgs (Fin.last k)
      ext x
      simp only [iterComm, commOp]
      have hgf : (fun y => g y * (ρc y * f y)) = fun y => ρc y * (g y * f y) := by
        ext y; ring
      rw [hgf, ih (fun y => g y * f y) (isSmooth_mul hg hf), ih f hf]
      ring

private lemma isFormalAdjoint_commOp [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ₀ : Measure M) [IsFiniteMeasure μ₀]
    {D Dstar : (M → ℂ) → (M → ℂ)}
    (hD : IsComplexLinearOnSmooth d D) (hDs : IsComplexLinearOnSmooth d Dstar)
    (hadj : IsFormalAdjoint d μ₀ D Dstar)
    {g : M → ℝ} (hg : IsSmoothReal d g) :
    IsFormalAdjoint d μ₀ (commOp D (fun x => (g x : ℂ)))
      (fun f x => -commOp Dstar (fun y => (g y : ℂ)) f x) := by
  have hgc : IsSmooth d (fun x => (g x : ℂ)) := isSmooth_ofReal hg
  intro f₁ f₂ hf₁ hf₂
  have hint_a : Integrable (fun x => star (f₁ x) * D (fun y => (g y : ℂ) * f₂ y) x) μ₀ :=
    ((isSmooth_star hf₁).continuous.mul
      (hD.1 _ (isSmooth_mul hgc hf₂)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_b : Integrable (fun x => star (f₁ x) * ((g x : ℂ) * D f₂ x)) μ₀ :=
    ((isSmooth_star hf₁).continuous.mul
      (hgc.continuous.mul (hD.1 _ hf₂).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_c : Integrable (fun x => star ((g x : ℂ) * Dstar f₁ x) * f₂ x) μ₀ :=
    ((isSmooth_star (isSmooth_mul hgc (hDs.1 _ hf₁))).continuous.mul
      hf₂.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_d : Integrable (fun x => star (Dstar (fun y => (g y : ℂ) * f₁ y) x) * f₂ x) μ₀ :=
    ((isSmooth_star (hDs.1 _ (isSmooth_mul hgc hf₁))).continuous.mul
      hf₂.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL : ∫ x, star (f₁ x) * commOp D (fun y => (g y : ℂ)) f₂ x ∂μ₀ =
      (∫ x, star (f₁ x) * D (fun y => (g y : ℂ) * f₂ y) x ∂μ₀) -
        (∫ x, star (f₁ x) * ((g x : ℂ) * D f₂ x) ∂μ₀) := by
    have hfun : (fun x => star (f₁ x) * commOp D (fun y => (g y : ℂ)) f₂ x) =
        fun x => star (f₁ x) * D (fun y => (g y : ℂ) * f₂ y) x -
          star (f₁ x) * ((g x : ℂ) * D f₂ x) := by
      ext x; simp only [commOp, mul_sub]
    rw [hfun, integral_sub hint_a hint_b]
  have hR : ∫ x, star (-commOp Dstar (fun y => (g y : ℂ)) f₁ x) * f₂ x ∂μ₀ =
      (∫ x, star ((g x : ℂ) * Dstar f₁ x) * f₂ x ∂μ₀) -
        (∫ x, star (Dstar (fun y => (g y : ℂ) * f₁ y) x) * f₂ x ∂μ₀) := by
    have hfun : (fun x => star (-commOp Dstar (fun y => (g y : ℂ)) f₁ x) * f₂ x) =
        fun x => star ((g x : ℂ) * Dstar f₁ x) * f₂ x -
          star (Dstar (fun y => (g y : ℂ) * f₁ y) x) * f₂ x := by
      ext x; simp only [commOp, neg_sub, star_sub, sub_mul]
    rw [hfun, integral_sub hint_c hint_d]
  rw [hL, hR]
  have h1 : ∫ x, star (f₁ x) * D (fun y => (g y : ℂ) * f₂ y) x ∂μ₀ =
      ∫ x, star ((g x : ℂ) * Dstar f₁ x) * f₂ x ∂μ₀ := by
    rw [hadj f₁ (fun y => (g y : ℂ) * f₂ y) hf₁ (isSmooth_mul hgc hf₂)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  have h2 : ∫ x, star (f₁ x) * ((g x : ℂ) * D f₂ x) ∂μ₀ =
      ∫ x, star (Dstar (fun y => (g y : ℂ) * f₁ y) x) * f₂ x ∂μ₀ := by
    rw [← hadj (fun y => (g y : ℂ) * f₁ y) f₂ (isSmooth_mul hgc hf₁) hf₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  rw [h1, h2]

private lemma isFormalAdjoint_iterComm [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ₀ : Measure M) [IsFiniteMeasure μ₀] :
    ∀ {k n : ℕ} {D Dstar : (M → ℂ) → (M → ℂ)} (fs : Fin k → M → ℝ),
      IsDiffOp d (n + k) D → IsDiffOp d (n + k) Dstar →
      IsFormalAdjoint d μ₀ D Dstar → (∀ i, IsSmoothReal d (fs i)) →
      IsFormalAdjoint d μ₀ (iterComm k D (fun i y => (fs i y : ℂ)))
        (fun f x => (-1 : ℂ) ^ k * iterComm k Dstar (fun i y => (fs i y : ℂ)) f x)
  | 0, _, _, _, _, _, _, hadj, _ => by
      intro f₁ f₂ hf₁ hf₂
      simpa [iterComm] using hadj f₁ f₂ hf₁ hf₂
  | k + 1, n, D, Dstar, fs, hD, hDs, hadj, hfs => by
      have hD' : IsDiffOp d (n + 1) (iterComm k D (fun i y => (fs i.castSucc y : ℂ))) :=
        isDiffOp_iterComm (n := n + 1)
          (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hD)
          (fun i => isSmooth_ofReal (hfs i.castSucc))
      have hDs' : IsDiffOp d (n + 1) (iterComm k Dstar (fun i y => (fs i.castSucc y : ℂ))) :=
        isDiffOp_iterComm (n := n + 1)
          (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hDs)
          (fun i => isSmooth_ofReal (hfs i.castSucc))
      have ih := isFormalAdjoint_iterComm μ₀ (k := k) (n := n + 1) (fun i => fs i.castSucc)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hD)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hDs)
        hadj (fun i => hfs i.castSucc)
      have hDs'_scaled : IsComplexLinearOnSmooth d
          (fun f x => (-1 : ℂ) ^ k * iterComm k Dstar (fun i y => (fs i.castSucc y : ℂ)) f x) := by
        refine ⟨?_, ?_, ?_⟩
        · intro f hf; exact isSmooth_mul (isSmooth_const _) (hDs'.1.1 f hf)
        · intro f g hf hg
          ext x
          dsimp only
          rw [congrFun (hDs'.1.2.1 f g hf hg) x]
          ring
        · intro c f hf
          ext x
          dsimp only
          rw [congrFun (hDs'.1.2.2 c f hf) x]
          ring
      have hstep := isFormalAdjoint_commOp μ₀ hD'.1 hDs'_scaled ih (hfs (Fin.last k))
      intro f₁ f₂ hf₁ hf₂
      have hcomm_eq : ∀ x,
          -commOp (fun f y => (-1 : ℂ) ^ k *
              iterComm k Dstar (fun i z => (fs i.castSucc z : ℂ)) f y)
            (fun y => (fs (Fin.last k) y : ℂ)) f₁ x =
          (-1 : ℂ) ^ (k + 1) *
            iterComm (k + 1) Dstar (fun i y => (fs i y : ℂ)) f₁ x := by
        intro x
        simp only [iterComm, commOp, pow_succ]
        ring
      have hres := hstep f₁ f₂ hf₁ hf₂
      dsimp only [iterComm] at hres ⊢
      refine hres.trans ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hcomm_eq x]
      rfl

private lemma principalSymbol_adjoint_eq [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (μ₀ : Measure M) [IsFiniteMeasure μ₀] [Measure.IsOpenPosMeasure μ₀]
    {n : ℕ} {D Dstar : (M → ℂ) → (M → ℂ)}
    (hD : IsDiffOp d n D) (hDs : IsDiffOp d n Dstar)
    (hadj : IsFormalAdjoint d μ₀ D Dstar)
    (fs : Fin n → M → ℝ) (hfs : ∀ i, IsSmoothReal d (fs i)) :
    ∀ x, star (principalSymbol n D (fun i y => (fs i y : ℂ)) x) =
      (-1 : ℂ) ^ n * principalSymbol n Dstar (fun i y => (fs i y : ℂ)) x := by
  have hD0 : IsDiffOp d 0 (iterComm n D (fun i y => (fs i y : ℂ))) :=
    isDiffOp_iterComm (n := 0) (by simpa using hD) (fun i => isSmooth_ofReal (hfs i))
  have hDs0 : IsDiffOp d 0 (iterComm n Dstar (fun i y => (fs i y : ℂ))) :=
    isDiffOp_iterComm (n := 0) (by simpa using hDs) (fun i => isSmooth_ofReal (hfs i))
  have hadj_n := isFormalAdjoint_iterComm μ₀ (k := n) (n := 0) fs
    (by simpa using hD) (by simpa using hDs) hadj hfs
  set a := principalSymbol n D (fun i y => (fs i y : ℂ))
  set b := principalSymbol n Dstar (fun i y => (fs i y : ℂ))
  have ha : IsSmooth d a := hD0.1.1 _ (isSmooth_const 1)
  have hb : IsSmooth d b := hDs0.1.1 _ (isSmooth_const 1)
  have hh : IsSmooth d (fun x => star (a x) - (-1 : ℂ) ^ n * b x) :=
    isSmooth_sub (isSmooth_star ha) (isSmooth_mul (isSmooth_const _) hb)
  have hzero : (fun x => star (a x) - (-1 : ℂ) ^ n * b x) = 0 := by
    refine eq_zero_of_integral_star_mul_eq_zero μ₀ hh fun f hf => ?_
    have hA_mul : iterComm n D (fun i y => (fs i y : ℂ)) f = fun x => f x * a x := by
      have hc := hD0.2 f (fun _ => 1) hf (isSmooth_const 1)
      ext x
      have hx : commOp (iterComm n D (fun i y => (fs i y : ℂ))) f (fun _ => 1) x = 0 :=
        congrFun hc x
      simp only [commOp, mul_one] at hx
      exact sub_eq_zero.mp hx
    have h1 := hadj_n (fun _ => 1) f (isSmooth_const 1) hf
    rw [hA_mul] at h1
    have hL : ∫ x, star (1 : ℂ) * (f x * a x) ∂μ₀ = ∫ x, a x * f x ∂μ₀ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [mul_comm]
    have hR : ∫ x, star ((-1 : ℂ) ^ n * iterComm n Dstar (fun i y => (fs i y : ℂ)) (fun _ => 1) x) *
          f x ∂μ₀ =
        ∫ x, ((-1 : ℂ) ^ n * star (b x)) * f x ∂μ₀ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change star ((-1 : ℂ) ^ n * b x) * f x = _
      simp [star_mul', star_pow, mul_comm]
    rw [hL, hR] at h1
    have hint1 : Integrable (fun x => a x * f x) μ₀ :=
      (ha.continuous.mul hf.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun x => ((-1 : ℂ) ^ n * star (b x)) * f x) μ₀ :=
      ((continuous_const.mul (isSmooth_star hb).continuous).mul
        hf.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hfun : (fun x => star (star (a x) - (-1 : ℂ) ^ n * b x) * f x) =
        fun x => a x * f x - ((-1 : ℂ) ^ n * star (b x)) * f x := by
      ext x
      simp only [star_sub, star_star, star_mul', star_pow, star_neg, star_one, sub_mul]
    rw [hfun, integral_sub hint1 hint2, h1, sub_self]
  intro x
  exact sub_eq_zero.mp (congrFun hzero x)

private lemma principalSymbol_eq_of_conj
    {n : ℕ} {D Dstar : (M → ℂ) → (M → ℂ)} {ρ : M → ℝ}
    (hDs : IsDiffOp d n Dstar) (hρ : IsSmoothPos d ρ)
    (hconj : ∀ f, IsSmooth d f → Dstar (fun y => (ρ y : ℂ) * f y) = fun y => (ρ y : ℂ) * D f y)
    (gs : Fin n → M → ℂ) (hgs : ∀ i, IsSmooth d (gs i)) :
    principalSymbol n Dstar gs = principalSymbol n D gs := by
  have hρc : IsSmooth d (fun y => (ρ y : ℂ)) := isSmooth_ofReal hρ.1
  have hstep := iterComm_conj n D Dstar (fun y => (ρ y : ℂ)) gs hρc hgs hconj
    (fun _ => 1) (isSmooth_const 1)
  have hDs0 : IsDiffOp d 0 (iterComm n Dstar gs) :=
    isDiffOp_iterComm (n := 0) (by simpa using hDs) hgs
  have hmul : iterComm n Dstar gs (fun y => (ρ y : ℂ) * 1) =
      fun y => (ρ y : ℂ) * principalSymbol n Dstar gs y := by
    have hc := hDs0.2 (fun y => (ρ y : ℂ)) (fun _ => 1) hρc (isSmooth_const 1)
    ext y
    have hy : commOp (iterComm n Dstar gs) (fun z => (ρ z : ℂ)) (fun _ => 1) y = 0 :=
      congrFun hc y
    simp only [commOp] at hy
    exact sub_eq_zero.mp hy
  ext x
  have hx : (ρ x : ℂ) * principalSymbol n Dstar gs x = (ρ x : ℂ) * principalSymbol n D gs x := by
    have := congrFun (hmul.symm.trans hstep) x
    simpa [principalSymbol] using this
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hρ.2 x).ne') hx

private lemma subprincipal_eq_of_conj
    {n : ℕ} {D Dstar : (M → ℂ) → (M → ℂ)} {ρ : M → ℝ}
    (hDs : IsDiffOp d (n + 1) Dstar) (hρ : IsSmoothPos d ρ)
    (hconj : ∀ f, IsSmooth d f → Dstar (fun y => (ρ y : ℂ) * f y) = fun y => (ρ y : ℂ) * D f y)
    (fs : Fin n → M → ℝ) (hfs : ∀ i, IsSmoothReal d (fs i)) :
    ∀ x, principalSymbol (n + 1) D
        (Fin.snoc (fun i y => (fs i y : ℂ)) (fun y => (ρ y : ℂ))) x =
      (ρ x : ℂ) *
        (iterComm n D (fun i y => (fs i y : ℂ)) (fun _ => 1) x -
          iterComm n Dstar (fun i y => (fs i y : ℂ)) (fun _ => 1) x) := by
  have hρc : IsSmooth d (fun y => (ρ y : ℂ)) := isSmooth_ofReal hρ.1
  set fsc : Fin n → M → ℂ := fun i y => (fs i y : ℂ)
  have hfsc : ∀ i, IsSmooth d (fsc i) := fun i => isSmooth_ofReal (hfs i)
  have hsnoc_smooth : ∀ i : Fin (n + 1),
      IsSmooth d (Fin.snoc (α := fun _ => M → ℂ) fsc (fun y => (ρ y : ℂ)) i) := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa using hρc
    · intro j; simpa using hfsc j
  have hps_eq := principalSymbol_eq_of_conj hDs hρ hconj
    (Fin.snoc (α := fun _ => M → ℂ) fsc (fun y => (ρ y : ℂ))) hsnoc_smooth
  have hstep := iterComm_conj n D Dstar (fun y => (ρ y : ℂ)) fsc hρc hfsc hconj
    (fun _ => 1) (isSmooth_const 1)
  intro x
  rw [← hps_eq]
  simp only [principalSymbol, iterComm, commOp]
  have hcast : (fun i : Fin n =>
      Fin.snoc (α := fun _ => M → ℂ) fsc (fun y => (ρ y : ℂ)) i.castSucc) = fsc := by
    ext i y; simp
  have hlast : Fin.snoc (α := fun _ => M → ℂ) fsc (fun y => (ρ y : ℂ)) (Fin.last n) =
      fun y => (ρ y : ℂ) := by
    ext y; simp
  rw [hcast, hlast]
  have hx := congrFun hstep x
  rw [hx]
  ring

private lemma isConst_of_mfderiv_eq_zero [ConnectedSpace M]
    {r : M → ℝ} (hr : IsSmoothReal d r)
    (hderiv : ∀ x : M, mfderiv (𝓡 d) 𝓘(ℝ, ℝ) r x = 0) :
    ∀ x y : M, r x = r y := by
  intro x y
  set S : Set M := {z : M | r z = r y}
  have hS_closed : IsClosed S := isClosed_eq hr.continuous continuous_const
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x₀ hx₀
    set e := chartAt (EuclideanSpace ℝ (Fin d)) x₀
    have he_tgt : e.target ∈ nhds (e x₀) :=
      e.open_target.mem_nhds (e.map_source (mem_chart_source _ x₀))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp he_tgt
    have hball_open : IsOpen (Metric.ball (e x₀) ε) := Metric.isOpen_ball
    have hball_conv : Convex ℝ (Metric.ball (e x₀) ε) := convex_ball (e x₀) ε
    set g : EuclideanSpace ℝ (Fin d) → ℝ := r ∘ e.symm
    have hg_diff : ∀ u ∈ Metric.ball (e x₀) ε,
        DifferentiableAt ℝ g u ∧ fderiv ℝ g u = 0 := by
      intro u hu
      have hu_tgt : u ∈ e.target := hball hu
      have he_symm_md : MDifferentiableAt (𝓡 d) (𝓡 d) e.symm u := by
        have hcd := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓡 d) (n := ∞)
          (IsManifold.chart_mem_maximalAtlas x₀) hu_tgt
        exact hcd.mdifferentiableAt (by simp)
      have hr_md : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) r (e.symm u) :=
        hr.mdifferentiable (by simp) (e.symm u)
      have hg_md : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) g u :=
        hr_md.comp u he_symm_md
      have hg_d : DifferentiableAt ℝ g u := mdifferentiableAt_iff_differentiableAt.mp hg_md
      have hfd : fderiv ℝ g u = 0 := by
        have h1 : mfderiv (𝓡 d) 𝓘(ℝ, ℝ) g u = fderiv ℝ g u := mfderiv_eq_fderiv
        rw [← h1, mfderiv_comp u hr_md he_symm_md, hderiv (e.symm u),
          ContinuousLinearMap.zero_comp]
        rfl
      exact ⟨hg_d, hfd⟩
    have hg_const : ∀ u ∈ Metric.ball (e x₀) ε, g u = g (e x₀) := by
      intro u hu
      refine Convex.is_const_of_fderivWithin_eq_zero hball_conv
        (fun v hv => (hg_diff v hv).1.differentiableWithinAt)
        (fun v hv => ?_) hu (Metric.mem_ball_self hε)
      rw [fderivWithin_of_isOpen hball_open hv]
      exact (hg_diff v hv).2
    have hU_open : IsOpen (e.source ∩ e ⁻¹' Metric.ball (e x₀) ε) :=
      e.continuousOn.isOpen_inter_preimage e.open_source hball_open
    have hx₀_U : x₀ ∈ e.source ∩ e ⁻¹' Metric.ball (e x₀) ε :=
      ⟨mem_chart_source _ x₀, Metric.mem_ball_self hε⟩
    refine Filter.mem_of_superset (hU_open.mem_nhds hx₀_U) ?_
    intro z hz
    show r z = r y
    have hgz := hg_const (e z) hz.2
    simp only [g, Function.comp_apply, e.left_inv hz.1,
      e.left_inv (mem_chart_source _ x₀)] at hgz
    exact hgz.trans hx₀
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨y, rfl⟩
  have hx_mem : x ∈ S := hS_univ ▸ Set.mem_univ x
  exact hx_mem

private theorem part1_general_manifold
    (d n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ₀ : Measure M) [IsFiniteMeasure μ₀] [Measure.IsOpenPosMeasure μ₀]
    (D Dstar : (M → ℂ) → (M → ℂ))
    (hD : IsDiffOp d (n + 1) D) (hDs : IsDiffOp d (n + 1) Dstar)
    (hadj : IsFormalAdjoint d μ₀ D Dstar) :
    (∀ ρ, IsSmoothPos d ρ →
      (IsHermitian d (withDensitySmooth μ₀ ρ) D ↔
        ∀ f, IsSmooth d f →
          Dstar (fun x => (ρ x : ℂ) * f x) = fun x => (ρ x : ℂ) * D f x)) ∧
    (∀ ρ, IsSmoothPos d ρ → IsHermitian d (withDensitySmooth μ₀ ρ) D →
      (∀ (fs : Fin (n + 1) → M → ℝ), (∀ i, IsSmoothReal d (fs i)) → ∀ x,
        star (principalSymbol (n + 1) D (fun i y => (fs i y : ℂ)) x) =
          (-1 : ℂ) ^ (n + 1) *
            principalSymbol (n + 1) D (fun i y => (fs i y : ℂ)) x) ∧
      (∀ (fs : Fin n → M → ℝ), (∀ i, IsSmoothReal d (fs i)) → ∀ x,
        principalSymbol (n + 1) D
          (Fin.snoc (fun i y => (fs i y : ℂ)) (fun y => (ρ y : ℂ))) x =
        (ρ x : ℂ) *
          (iterComm n D (fun i y => (fs i y : ℂ)) (fun _ => 1) x -
            iterComm n Dstar (fun i y => (fs i y : ℂ)) (fun _ => 1) x))) := by
  refine ⟨fun ρ hρ => isHermitian_withDensity_iff μ₀ hD.1 hDs.1 hadj hρ, ?_⟩
  intro ρ hρ hH
  have hconj := (isHermitian_withDensity_iff μ₀ hD.1 hDs.1 hadj hρ).mp hH
  refine ⟨?_, subprincipal_eq_of_conj hDs hρ hconj⟩
  intro fs hfs x
  have hadj_ps := principalSymbol_adjoint_eq μ₀ hD hDs hadj fs hfs x
  have hps_eq := principalSymbol_eq_of_conj hDs hρ hconj
    (fun i y => (fs i y : ℂ)) (fun i => isSmooth_ofReal (hfs i))
  rw [hps_eq] at hadj_ps
  exact hadj_ps

private theorem part1_elliptic_uniqueness
    (d n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ₀ : Measure M) [IsFiniteMeasure μ₀] [Measure.IsOpenPosMeasure μ₀]
    (D : (M → ℂ) → (M → ℂ)) (ρ₁ ρ₂ : M → ℝ)
    (hell : IsElliptic d (n + 1) D)
    (hρ₁ : IsSmoothPos d ρ₁) (hρ₂ : IsSmoothPos d ρ₂)
    (hH₁ : IsHermitian d (withDensitySmooth μ₀ ρ₁) D)
    (hH₂ : IsHermitian d (withDensitySmooth μ₀ ρ₂) D) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : M, ρ₂ x = c * ρ₁ x := by
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    set μ₁ := withDensitySmooth μ₀ ρ₁
    have hfin₁ : IsFiniteMeasure μ₁ := isFiniteMeasure_withDensitySmooth μ₀ hρ₁
    have hpos₁ : Measure.IsOpenPosMeasure μ₁ := isOpenPosMeasure_withDensitySmooth μ₀ hρ₁
    set r : M → ℝ := fun x => ρ₂ x / ρ₁ x
    have hr : IsSmoothPos d r :=
      ⟨isSmoothReal_div hρ₂.1 hρ₁.1 (fun x => (hρ₁.2 x).ne'),
        fun x => div_pos (hρ₂.2 x) (hρ₁.2 x)⟩
    have hH_r : IsHermitian d (withDensitySmooth μ₁ r) D := by
      simpa [μ₁, r, withDensitySmooth_comp μ₀ hρ₁ hρ₂] using hH₂
    have hconj := (isHermitian_withDensity_iff μ₁ hell.1.1 hell.1.1 hH₁ hr).mp hH_r
    have hsub := subprincipal_eq_of_conj hell.1 hr hconj (fun _ => r) (fun _ => hr.1)
    have hps_zero : ∀ x : M, principalSymbol (n + 1) D (fun _ y => (r y : ℂ)) x = 0 := by
      intro x
      have hx := hsub x
      have hsnoc : Fin.snoc (fun (_ : Fin n) (y : M) => (r y : ℂ)) (fun y => (r y : ℂ)) =
          fun (_ : Fin (n + 1)) (y : M) => (r y : ℂ) := by
        ext i y
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp
      rw [hsnoc, sub_self, mul_zero] at hx
      exact hx
    have hderiv : ∀ x : M, mfderiv (𝓡 d) 𝓘(ℝ, ℝ) r x = 0 :=
      fun x => hell.2 r hr.1 x (hps_zero x)
    have hconst := isConst_of_mfderiv_eq_zero hr.1 hderiv
    refine ⟨r x₀, hr.2 x₀, fun x => ?_⟩
    have hrx : ρ₂ x / ρ₁ x = r x₀ := hconst x x₀
    exact (div_eq_iff (hρ₁.2 x).ne').mp hrx
  · refine ⟨1, zero_lt_one, fun x => (hM ⟨x⟩).elim⟩

end GeneralManifold

/-! #### Section B: Complete Constructive Criterion on the Circle `S¹` -/

section CircleCriterion

private lemma contDiff_deriv_infty {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  rw [contDiff_infty]
  intro n
  have hle : ((n : ℕ) + 1 : WithTop ℕ∞) ≤ ∞ := by
    change (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  exact (hf.of_le hle).deriv'

private lemma isSmoothPeriodic_deriv {f : ℝ → ℂ} (hf : IsSmoothPeriodic f) :
    IsSmoothPeriodic (deriv f) := by
  refine ⟨contDiff_deriv_infty hf.1, fun x => ?_⟩
  have hadd : HasDerivAt (fun y : ℝ => y + 2 * Real.pi) 1 x :=
    (hasDerivAt_id' x).add_const (2 * Real.pi)
  have h1 : HasDerivAt (fun y => f (y + 2 * Real.pi)) (deriv f (x + 2 * Real.pi)) x := by
    have hd := HasDerivAt.scomp x (hf.1.differentiable (by simp) (x + 2 * Real.pi)).hasDerivAt hadd
    simpa [Function.comp_def] using hd
  have hfun : (fun y => f (y + 2 * Real.pi)) = f := funext hf.2
  rw [hfun] at h1
  exact h1.deriv.symm

private lemma isSmoothPeriodic_iteratedDeriv :
    ∀ (k : ℕ) {f : ℝ → ℂ}, IsSmoothPeriodic f → IsSmoothPeriodic (iteratedDeriv k f)
  | 0, _, hf => by simpa [iteratedDeriv_zero] using hf
  | k + 1, f, hf => by
      simpa [iteratedDeriv_succ] using isSmoothPeriodic_deriv (isSmoothPeriodic_iteratedDeriv k hf)

private lemma isSmoothPeriodic_mul {f g : ℝ → ℂ}
    (hf : IsSmoothPeriodic f) (hg : IsSmoothPeriodic g) :
    IsSmoothPeriodic (fun x => f x * g x) :=
  ⟨hf.1.mul hg.1, fun x => by simp [hf.2 x, hg.2 x]⟩

private lemma isSmoothPeriodic_star {f : ℝ → ℂ} (hf : IsSmoothPeriodic f) :
    IsSmoothPeriodic (fun x => star (f x)) :=
  ⟨Complex.conjCLE.contDiff.comp hf.1, fun x => by simp [hf.2 x]⟩

private lemma isSmoothPeriodic_ofReal {r : ℝ → ℝ}
    (hr1 : ContDiff ℝ ∞ r) (hr2 : Function.Periodic r (2 * Real.pi)) :
    IsSmoothPeriodic (fun x => (r x : ℂ)) :=
  ⟨Complex.ofRealCLM.contDiff.comp hr1, fun x => by simp [hr2 x]⟩

private lemma isSmoothPeriodic_circleDiffOp {m : ℕ} {a : Fin (m + 1) → ℝ → ℂ}
    (ha : ∀ k, IsSmoothPeriodic (a k)) {f : ℝ → ℂ} (hf : IsSmoothPeriodic f) :
    IsSmoothPeriodic (circleDiffOp m a f) := by
  refine ⟨?_, ?_⟩
  · refine ContDiff.sum fun k _ => ?_
    exact (ha k).1.mul (isSmoothPeriodic_iteratedDeriv k.1 hf).1
  · intro x
    simp only [circleDiffOp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(ha k).2 x, (isSmoothPeriodic_iteratedDeriv k.1 hf).2 x]

private lemma deriv_star_eq {g : ℝ → ℂ} {x : ℝ} (hg : DifferentiableAt ℝ g x) :
    deriv (fun y => star (g y)) x = star (deriv g x) := by
  have h1 : HasDerivAt (fun y => Complex.conjCLE (g y)) (Complex.conjCLE (deriv g x)) x :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hg.hasDerivAt
  simpa [Complex.conjCLE_apply] using h1.deriv

private lemma contDiff_iteratedDeriv :
    ∀ (k : ℕ) {g : ℝ → ℂ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ (iteratedDeriv k g)
  | 0, _, hg => by simpa [iteratedDeriv_zero] using hg
  | k + 1, g, hg => by
      rw [iteratedDeriv_succ]
      exact contDiff_deriv_infty (contDiff_iteratedDeriv k hg)

private lemma iteratedDeriv_star :
    ∀ (k : ℕ) {g : ℝ → ℂ}, ContDiff ℝ ∞ g →
      ∀ x, iteratedDeriv k (fun y => star (g y)) x = star (iteratedDeriv k g x)
  | 0, _, _, _ => by simp [iteratedDeriv_zero]
  | k + 1, g, hg, x => by
      have ih : iteratedDeriv k (fun y => star (g y)) = fun y => star (iteratedDeriv k g y) :=
        funext fun y => iteratedDeriv_star k hg y
      rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
      exact deriv_star_eq ((contDiff_iteratedDeriv k hg).differentiable (by simp) x)

private lemma iteratedDeriv_mul_eq_sum :
    ∀ (k : ℕ) {u f : ℝ → ℂ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ f →
      ∀ x, iteratedDeriv k (fun y => u y * f y) x =
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℂ) * iteratedDeriv (k - j) u x * iteratedDeriv j f x
  | 0, _, _, _, _, _ => by simp [iteratedDeriv_zero]
  | k + 1, u, f, hu, hf, x => by
      have ih : iteratedDeriv k (fun y => u y * f y) =
          fun y => ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℂ) * iteratedDeriv (k - j) u y * iteratedDeriv j f y :=
        funext fun y => iteratedDeriv_mul_eq_sum k hu hf y
      rw [iteratedDeriv_succ, ih]
      have hterm : ∀ j ∈ Finset.range (k + 1),
          HasDerivAt (fun y => (Nat.choose k j : ℂ) *
              iteratedDeriv (k - j) u y * iteratedDeriv j f y)
            ((Nat.choose k j : ℂ) * iteratedDeriv (k - j + 1) u x * iteratedDeriv j f x +
              (Nat.choose k j : ℂ) * iteratedDeriv (k - j) u x * iteratedDeriv (j + 1) f x) x := by
        intro j _
        have hdu : HasDerivAt (iteratedDeriv (k - j) u) (iteratedDeriv (k - j + 1) u x) x := by
          rw [iteratedDeriv_succ]
          exact ((contDiff_iteratedDeriv (k - j) hu).differentiable (by simp) x).hasDerivAt
        have hdf : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
          rw [iteratedDeriv_succ]
          exact ((contDiff_iteratedDeriv j hf).differentiable (by simp) x).hasDerivAt
        exact (hdu.const_mul (Nat.choose k j : ℂ)).mul hdf
      have hsum_deriv : HasDerivAt
          (fun y => ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℂ) * iteratedDeriv (k - j) u y * iteratedDeriv j f y)
          (∑ j ∈ Finset.range (k + 1),
            ((Nat.choose k j : ℂ) * iteratedDeriv (k - j + 1) u x * iteratedDeriv j f x +
              (Nat.choose k j : ℂ) * iteratedDeriv (k - j) u x * iteratedDeriv (j + 1) f x)) x :=
        HasDerivAt.fun_sum hterm
      rw [hsum_deriv.deriv, Finset.sum_add_distrib]
      have hA : ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℂ) * iteratedDeriv (k - j + 1) u x * iteratedDeriv j f x =
          iteratedDeriv (k + 1) u x * iteratedDeriv 0 f x +
            ∑ j ∈ Finset.range k,
              (Nat.choose k (j + 1) : ℂ) * iteratedDeriv (k - j) u x *
                iteratedDeriv (j + 1) f x := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have heq : 1 + (k - (j + 1)) = k - j := by omega
        rw [heq]
      have hB : ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℂ) * iteratedDeriv (k - j) u x * iteratedDeriv (j + 1) f x =
          (∑ j ∈ Finset.range k,
              (Nat.choose k j : ℂ) * iteratedDeriv (k - j) u x * iteratedDeriv (j + 1) f x) +
            iteratedDeriv 0 u x * iteratedDeriv (k + 1) f x := by
        rw [Finset.sum_range_succ]
        simp
      rw [hA, hB]
      have hRHS : ∑ j ∈ Finset.range (k + 2),
            (Nat.choose (k + 1) j : ℂ) * iteratedDeriv (k + 1 - j) u x * iteratedDeriv j f x =
          iteratedDeriv (k + 1) u x * iteratedDeriv 0 f x +
            (∑ j ∈ Finset.range k,
              (Nat.choose (k + 1) (j + 1) : ℂ) * iteratedDeriv (k - j) u x *
                iteratedDeriv (j + 1) f x) +
            iteratedDeriv 0 u x * iteratedDeriv (k + 1) f x := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
          Nat.sub_self, Nat.choose_self, Nat.succ_sub_succ]
        ring
      rw [hRHS]
      have hmid : ∑ j ∈ Finset.range k,
            (Nat.choose (k + 1) (j + 1) : ℂ) * iteratedDeriv (k - j) u x *
              iteratedDeriv (j + 1) f x =
          (∑ j ∈ Finset.range k,
            (Nat.choose k (j + 1) : ℂ) * iteratedDeriv (k - j) u x * iteratedDeriv (j + 1) f x) +
          (∑ j ∈ Finset.range k,
            (Nat.choose k j : ℂ) * iteratedDeriv (k - j) u x * iteratedDeriv (j + 1) f x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]
        ring
      rw [hmid]
      ring

private lemma ibp_periodic_one {u v : ℝ → ℂ}
    (hu : IsSmoothPeriodic u) (hv : IsSmoothPeriodic v) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), u x * deriv v x =
      -(∫ x in (0 : ℝ)..(2 * Real.pi), deriv u x * v x) := by
  have hu' : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt u (deriv u x) x :=
    fun x _ => (hu.1.differentiable (by simp) x).hasDerivAt
  have hv' : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt v (deriv v x) x :=
    fun x _ => (hv.1.differentiable (by simp) x).hasDerivAt
  have hiu : IntervalIntegrable (deriv u) volume (0 : ℝ) (2 * Real.pi) :=
    (isSmoothPeriodic_deriv hu).1.continuous.intervalIntegrable _ _
  have hiv : IntervalIntegrable (deriv v) volume (0 : ℝ) (2 * Real.pi) :=
    (isSmoothPeriodic_deriv hv).1.continuous.intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu' hv' hiu hiv
  have hu0 : u (2 * Real.pi) = u 0 := by simpa using hu.2 0
  have hv0 : v (2 * Real.pi) = v 0 := by simpa using hv.2 0
  rw [hibp, hu0, hv0, sub_self, zero_sub]

private lemma ibp_periodic_iterated :
    ∀ (k : ℕ) {u v : ℝ → ℂ}, IsSmoothPeriodic u → IsSmoothPeriodic v →
      ∫ x in (0 : ℝ)..(2 * Real.pi), u x * iteratedDeriv k v x =
        (-1 : ℂ) ^ k * ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv k u x * v x
  | 0, _, _, _, _ => by simp [iteratedDeriv_zero]
  | k + 1, u, v, hu, hv => by
      have h1 : ∫ x in (0 : ℝ)..(2 * Real.pi), u x * iteratedDeriv (k + 1) v x =
          -(∫ x in (0 : ℝ)..(2 * Real.pi), deriv u x * iteratedDeriv k v x) := by
        simpa [iteratedDeriv_succ] using
          ibp_periodic_one hu (isSmoothPeriodic_iteratedDeriv k hv)
      rw [h1, ibp_periodic_iterated k (isSmoothPeriodic_deriv hu) hv]
      have hcomm : ∀ x, iteratedDeriv k (deriv u) x = iteratedDeriv (k + 1) u x := by
        intro x
        rw [iteratedDeriv_succ']
      simp only [hcomm, pow_succ]
      ring

private noncomputable def circleAdjoint (m : ℕ) (a : Fin (m + 1) → ℝ → ℂ)
    (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ k : Fin (m + 1), (-1 : ℂ) ^ k.1 * iteratedDeriv k.1 (fun y => star (a k y) * f y) x

private lemma isSmoothPeriodic_circleAdjoint {m : ℕ} {a : Fin (m + 1) → ℝ → ℂ}
    (ha : ∀ k, IsSmoothPeriodic (a k)) {f : ℝ → ℂ} (hf : IsSmoothPeriodic f) :
    IsSmoothPeriodic (circleAdjoint m a f) := by
  refine ⟨?_, ?_⟩
  · refine ContDiff.sum fun k _ => ?_
    exact contDiff_const.mul
      (isSmoothPeriodic_iteratedDeriv k.1
        (isSmoothPeriodic_mul (isSmoothPeriodic_star (ha k)) hf)).1
  · intro x
    simp only [circleAdjoint]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(isSmoothPeriodic_iteratedDeriv k.1
      (isSmoothPeriodic_mul (isSmoothPeriodic_star (ha k)) hf)).2 x]

private lemma circleAdjoint_expand {m : ℕ} (a : Fin (m + 1) → ℝ → ℂ)
    (ha : ∀ k, IsSmoothPeriodic (a k)) {ρ : ℝ → ℝ} (hρ : IsSmoothPeriodicPos ρ)
    {f : ℝ → ℂ} (hf : IsSmoothPeriodic f) (x : ℝ) :
    circleAdjoint m a (fun y => (ρ y : ℂ) * f y) x =
      ∑ j : Fin (m + 1), circleAdjointCoeff m a ρ j x * iteratedDeriv j.1 f x := by
  have hρc : IsSmoothPeriodic (fun y => (ρ y : ℂ)) := isSmoothPeriodic_ofReal hρ.1 hρ.2.1
  simp only [circleAdjoint, circleAdjointCoeff]
  have hstep : ∀ k : Fin (m + 1),
      (-1 : ℂ) ^ k.1 * iteratedDeriv k.1 (fun y => star (a k y) * ((ρ y : ℂ) * f y)) x =
      ∑ j : Fin (m + 1),
        (if j.1 ≤ k.1 then
          (-1 : ℂ) ^ k.1 * (Nat.choose k.1 j.1 : ℂ) *
            iteratedDeriv (k.1 - j.1) (fun y => star (a k y) * (ρ y : ℂ)) x
        else 0) * iteratedDeriv j.1 f x := by
    intro k
    have hassoc : (fun y => star (a k y) * ((ρ y : ℂ) * f y)) =
        fun y => (star (a k y) * (ρ y : ℂ)) * f y := by ext y; ring
    rw [hassoc, iteratedDeriv_mul_eq_sum k.1
      (isSmoothPeriodic_mul (isSmoothPeriodic_star (ha k)) hρc).1 hf.1 x, Finset.mul_sum]
    have hfin : ∑ j : Fin (m + 1),
          (if j.1 ≤ k.1 then
            (-1 : ℂ) ^ k.1 * (Nat.choose k.1 j.1 : ℂ) *
              iteratedDeriv (k.1 - j.1) (fun y => star (a k y) * (ρ y : ℂ)) x
          else 0) * iteratedDeriv j.1 f x =
        ∑ j ∈ Finset.range (m + 1),
          if j ≤ k.1 then
            (-1 : ℂ) ^ k.1 * ((Nat.choose k.1 j : ℂ) *
              iteratedDeriv (k.1 - j) (fun y => star (a k y) * (ρ y : ℂ)) x *
              iteratedDeriv j f x)
          else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hfin, ← Finset.sum_filter]
    have hfilt : (Finset.range (m + 1)).filter (fun j => j ≤ k.1) = Finset.range (k.1 + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
  simp_rw [hstep, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma circle_ibp_adjoint {m : ℕ} {a : Fin (m + 1) → ℝ → ℂ}
    (ha : ∀ k, IsSmoothPeriodic (a k)) {ρ : ℝ → ℝ} (hρ : IsSmoothPeriodicPos ρ)
    {f₁ f₂ : ℝ → ℂ} (hf₁ : IsSmoothPeriodic f₁) (hf₂ : IsSmoothPeriodic f₂) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), star (f₁ x) * circleDiffOp m a f₂ x * (ρ x : ℂ) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        star (circleAdjoint m a (fun y => (ρ y : ℂ) * f₁ y) x) * f₂ x := by
  have hρc : IsSmoothPeriodic (fun y => (ρ y : ℂ)) := isSmoothPeriodic_ofReal hρ.1 hρ.2.1
  have hL : (fun x => star (f₁ x) * circleDiffOp m a f₂ x * (ρ x : ℂ)) =
      fun x => ∑ k : Fin (m + 1),
        (star (f₁ x) * a k x * (ρ x : ℂ)) * iteratedDeriv k.1 f₂ x := by
    ext x
    simp only [circleDiffOp, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hR : (fun x => star (circleAdjoint m a (fun y => (ρ y : ℂ) * f₁ y) x) * f₂ x) =
      fun x => ∑ k : Fin (m + 1),
        (-1 : ℂ) ^ k.1 *
          iteratedDeriv k.1 (fun y => star (f₁ y) * a k y * (ρ y : ℂ)) x * f₂ x := by
    ext x
    simp only [circleAdjoint, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsm : IsSmoothPeriodic (fun y => star (a k y) * ((ρ y : ℂ) * f₁ y)) :=
      isSmoothPeriodic_mul (isSmoothPeriodic_star (ha k)) (isSmoothPeriodic_mul hρc hf₁)
    rw [star_mul', star_pow, star_neg, star_one, ← iteratedDeriv_star k.1 hsm.1 x]
    have hfun : (fun y => star (star (a k y) * ((ρ y : ℂ) * f₁ y))) =
        fun y => star (f₁ y) * a k y * (ρ y : ℂ) := by
      ext y
      simp only [Complex.star_def, map_mul, Complex.conj_conj, Complex.conj_ofReal]
      ring
    rw [hfun]
  rw [hL, hR]
  rw [intervalIntegral.integral_finsetSum, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hu : IsSmoothPeriodic (fun y => star (f₁ y) * a k y * (ρ y : ℂ)) :=
      isSmoothPeriodic_mul (isSmoothPeriodic_mul (isSmoothPeriodic_star hf₁) (ha k)) hρc
    rw [ibp_periodic_iterated k.1 hu hf₂, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => by ring
  · intro k _
    have hu : IsSmoothPeriodic (fun y => star (f₁ y) * a k y * (ρ y : ℂ)) :=
      isSmoothPeriodic_mul (isSmoothPeriodic_mul (isSmoothPeriodic_star hf₁) (ha k)) hρc
    exact ((continuous_const.mul (isSmoothPeriodic_iteratedDeriv k.1 hu).1.continuous).mul
      hf₂.1.continuous).intervalIntegrable _ _
  · intro k _
    have hu : IsSmoothPeriodic (fun y => star (f₁ y) * a k y * (ρ y : ℂ)) :=
      isSmoothPeriodic_mul (isSmoothPeriodic_mul (isSmoothPeriodic_star hf₁) (ha k)) hρc
    exact (hu.1.continuous.mul
      (isSmoothPeriodic_iteratedDeriv k.1 hf₂).1.continuous).intervalIntegrable _ _

private lemma eq_zero_of_circle_integral_eq_zero {h : ℝ → ℂ} (hh : IsSmoothPeriodic h)
    (hint : ∀ f, IsSmoothPeriodic f → ∫ x in (0 : ℝ)..(2 * Real.pi), star (h x) * f x = 0) :
    h = 0 := by
  have h0 := hint h hh
  have hreal : ∫ x in (0 : ℝ)..(2 * Real.pi), ‖h x‖ ^ 2 = 0 := by
    have hpt : (fun x => star (h x) * h x) = fun x => ((‖h x‖ ^ 2 : ℝ) : ℂ) := by
      ext x
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hpt, intervalIntegral.integral_ofReal] at h0
    exact Complex.ofReal_eq_zero.mp h0
  ext x
  by_contra hx
  have hpos_x : 0 < ‖h x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  set k : ℤ := ⌊x / (2 * Real.pi)⌋
  set x₀ : ℝ := x - (k : ℝ) * (2 * Real.pi)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hx₀_ge : 0 ≤ x₀ := by
    have := Int.floor_le (x / (2 * Real.pi))
    have h1 := mul_le_mul_of_nonneg_right this (le_of_lt h2pi)
    rw [div_mul_cancel₀ _ h2pi.ne'] at h1
    linarith
  have hx₀_lt : x₀ < 2 * Real.pi := by
    have := Int.lt_floor_add_one (x / (2 * Real.pi))
    have h1 := mul_lt_mul_of_pos_right this h2pi
    rw [div_mul_cancel₀ _ h2pi.ne'] at h1
    linarith
  have hh_x₀ : h x₀ = h x := by
    have hper := hh.2.int_mul k x₀
    have hsum : x₀ + (k : ℝ) * (2 * Real.pi) = x := by ring
    rw [hsum] at hper
    exact hper.symm
  have hpos_x₀ : 0 < ‖h x₀‖ ^ 2 := by rw [hh_x₀]; exact hpos_x
  have hcont : Continuous (fun y => ‖h y‖ ^ 2) := (hh.1.continuous.norm).pow 2
  have hint_pos : 0 < ∫ y in (0 : ℝ)..(2 * Real.pi), ‖h y‖ ^ 2 :=
    intervalIntegral.integral_pos h2pi hcont.continuousOn
      (fun y _ => sq_nonneg _) ⟨x₀, ⟨hx₀_ge, le_of_lt hx₀_lt⟩, hpos_x₀⟩
  linarith

private lemma iteratedDeriv_exp_I_mul :
    ∀ (j : ℕ) (r : ℕ) (x : ℝ),
      iteratedDeriv j (fun y : ℝ => Complex.exp (Complex.I * (r : ℂ) * (y : ℂ))) x =
        (Complex.I * (r : ℂ)) ^ j * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ))
  | 0, _, _ => by simp [iteratedDeriv_zero]
  | j + 1, r, x => by
      have ih : iteratedDeriv j (fun y : ℝ => Complex.exp (Complex.I * (r : ℂ) * (y : ℂ))) =
          fun y : ℝ => (Complex.I * (r : ℂ)) ^ j *
            Complex.exp (Complex.I * (r : ℂ) * (y : ℂ)) :=
        funext fun y => iteratedDeriv_exp_I_mul j r y
      rw [iteratedDeriv_succ, ih]
      have hinner : HasDerivAt (fun y : ℝ => Complex.I * (r : ℂ) * (y : ℂ))
          (Complex.I * (r : ℂ)) x := by
        have h1 := (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (r : ℂ))
        simpa using h1
      have hexp : HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * (r : ℂ) * (y : ℂ)))
          (Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) * (Complex.I * (r : ℂ))) x :=
        (Complex.hasDerivAt_exp _).comp x hinner
      have hmul := hexp.const_mul ((Complex.I * (r : ℂ)) ^ j)
      rw [hmul.deriv, pow_succ]
      ring

private lemma circle_coeffs_eq_zero {m : ℕ} {c : Fin (m + 1) → ℝ → ℂ}
    (hvan : ∀ f, IsSmoothPeriodic f → ∀ x,
      ∑ j : Fin (m + 1), c j x * iteratedDeriv j.1 f x = 0) :
    ∀ j x, c j x = 0 := by
  intro j x
  set P : Polynomial ℂ :=
    ∑ i : Fin (m + 1), Polynomial.C (c i x) * Polynomial.X ^ i.1
  have hP_deg : P.natDegree < m + 1 ∨ P = 0 := by
    by_cases hP : P = 0
    · exact Or.inr hP
    · left
      have hle : P.natDegree ≤ m := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        refine Finset.sup_le fun i _ => ?_
        exact (Polynomial.natDegree_C_mul_X_pow_le (c i x) i.1).trans (Nat.lt_succ_iff.mp i.2)
      omega
  have hroots : ∀ r : ℕ, P.eval (Complex.I * (r : ℂ)) = 0 := by
    intro r
    set f : ℝ → ℂ := fun y => Complex.exp (Complex.I * (r : ℂ) * (y : ℂ))
    have hf : IsSmoothPeriodic f := by
      refine ⟨?_, ?_⟩
      · refine Complex.contDiff_exp.comp ?_
        exact contDiff_const.mul Complex.ofRealCLM.contDiff
      · intro y
        change Complex.exp (Complex.I * (r : ℂ) * ((y + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (r : ℂ) * (y : ℂ))
        push_cast
        have harg : Complex.I * (r : ℂ) * ((y : ℂ) + 2 * (Real.pi : ℂ)) =
            Complex.I * (r : ℂ) * (y : ℂ) + (r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          ring
        rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
    have hx := hvan f hf x
    dsimp only [f] at hx
    simp_rw [iteratedDeriv_exp_I_mul] at hx
    have hfac : ∑ i : Fin (m + 1), c i x * ((Complex.I * (r : ℂ)) ^ i.1 * f x) =
        P.eval (Complex.I * (r : ℂ)) * f x := by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfac] at hx
    exact (mul_eq_zero.mp hx).resolve_right (Complex.exp_ne_zero _)
  have hP0 : P = 0 := by
    rcases hP_deg with hlt | h0
    · set S : Finset ℂ := (Finset.range (m + 1)).image (fun r : ℕ => Complex.I * (r : ℂ))
      have hinj : Function.Injective (fun r : ℕ => Complex.I * (r : ℂ)) := by
        intro r₁ r₂ h
        exact Nat.cast_injective (mul_left_cancel₀ Complex.I_ne_zero h)
      have hcard : S.card = m + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P S (fun z hz => ?_) ?_
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
        exact hroots r
      · omega
    · exact h0
  have hcoeff : P.coeff j.1 = c j x := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
      simp [hne]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [← hcoeff, hP0, Polynomial.coeff_zero]

private lemma isCircleHermitian_iff_coeffs {m : ℕ} {a : Fin (m + 1) → ℝ → ℂ}
    (ha : ∀ k, IsSmoothPeriodic (a k)) {ρ : ℝ → ℝ} (hρ : IsSmoothPeriodicPos ρ) :
    IsCircleHermitian ρ (circleDiffOp m a) ↔
      ∀ (j : Fin (m + 1)) (x : ℝ), circleAdjointCoeff m a ρ j x = (ρ x : ℂ) * a j x := by
  have hρc : IsSmoothPeriodic (fun y => (ρ y : ℂ)) := isSmoothPeriodic_ofReal hρ.1 hρ.2.1
  constructor
  · intro hH
    have hconj : ∀ f, IsSmoothPeriodic f →
        circleAdjoint m a (fun y => (ρ y : ℂ) * f y) =
          fun y => (ρ y : ℂ) * circleDiffOp m a f y := by
      intro f₁ hf₁
      have hdiff : IsSmoothPeriodic
          (fun x => circleAdjoint m a (fun y => (ρ y : ℂ) * f₁ y) x -
            (ρ x : ℂ) * circleDiffOp m a f₁ x) :=
        ⟨(isSmoothPeriodic_circleAdjoint ha (isSmoothPeriodic_mul hρc hf₁)).1.sub
            (isSmoothPeriodic_mul hρc (isSmoothPeriodic_circleDiffOp ha hf₁)).1,
          fun x => by
            simp [(isSmoothPeriodic_circleAdjoint ha (isSmoothPeriodic_mul hρc hf₁)).2 x,
              hρ.2.1 x, (isSmoothPeriodic_circleDiffOp ha hf₁).2 x]⟩
      have hz := eq_zero_of_circle_integral_eq_zero hdiff fun f₂ hf₂ => ?_
      · ext x; exact sub_eq_zero.mp (congrFun hz x)
      · have h1 := hH f₁ f₂ hf₁ hf₂
        rw [circle_ibp_adjoint ha hρ hf₁ hf₂] at h1
        have hR : ∫ x in (0 : ℝ)..(2 * Real.pi), star (circleDiffOp m a f₁ x) * f₂ x * (ρ x : ℂ) =
            ∫ x in (0 : ℝ)..(2 * Real.pi),
              star ((ρ x : ℂ) * circleDiffOp m a f₁ x) * f₂ x := by
          refine intervalIntegral.integral_congr fun x _ => ?_
          simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
          ring
        rw [hR] at h1
        have hi1 : IntervalIntegrable
            (fun x => star (circleAdjoint m a (fun y => (ρ y : ℂ) * f₁ y) x) * f₂ x)
            volume 0 (2 * Real.pi) :=
          ((isSmoothPeriodic_star (isSmoothPeriodic_circleAdjoint ha
            (isSmoothPeriodic_mul hρc hf₁))).1.continuous.mul
            hf₂.1.continuous).intervalIntegrable _ _
        have hi2 : IntervalIntegrable
            (fun x => star ((ρ x : ℂ) * circleDiffOp m a f₁ x) * f₂ x)
            volume 0 (2 * Real.pi) :=
          ((isSmoothPeriodic_star (isSmoothPeriodic_mul hρc
            (isSmoothPeriodic_circleDiffOp ha hf₁))).1.continuous.mul
            hf₂.1.continuous).intervalIntegrable _ _
        have hfun : (fun x => star (circleAdjoint m a (fun y => (ρ y : ℂ) * f₁ y) x -
            (ρ x : ℂ) * circleDiffOp m a f₁ x) * f₂ x) =
            fun x => star (circleAdjoint m a (fun y => (ρ y : ℂ) * f₁ y) x) * f₂ x -
              star ((ρ x : ℂ) * circleDiffOp m a f₁ x) * f₂ x := by
          ext x; simp [star_sub, sub_mul]
        rw [hfun, intervalIntegral.integral_sub hi1 hi2, h1, sub_self]
    have hvan : ∀ f, IsSmoothPeriodic f → ∀ x,
        ∑ j : Fin (m + 1),
          (circleAdjointCoeff m a ρ j x - (ρ x : ℂ) * a j x) * iteratedDeriv j.1 f x = 0 := by
      intro f hf x
      have hx := congrFun (hconj f hf) x
      rw [circleAdjoint_expand a ha hρ hf x] at hx
      simp only [circleDiffOp, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib] at hx ⊢
      have hmul_eq : ∑ j : Fin (m + 1), (ρ x : ℂ) * (a j x * iteratedDeriv j.1 f x) =
          ∑ j : Fin (m + 1), (ρ x : ℂ) * a j x * iteratedDeriv j.1 f x :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hmul_eq] at hx
      exact sub_eq_zero.mpr hx
    intro j x
    exact sub_eq_zero.mp (circle_coeffs_eq_zero hvan j x)
  · intro hcoeff f₁ f₂ hf₁ hf₂
    rw [circle_ibp_adjoint ha hρ hf₁ hf₂]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [circleAdjoint_expand a ha hρ hf₁ x]
    have hsum : ∑ j : Fin (m + 1), circleAdjointCoeff m a ρ j x * iteratedDeriv j.1 f₁ x =
        (ρ x : ℂ) * circleDiffOp m a f₁ x := by
      simp only [circleDiffOp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcoeff j x]
      ring
    rw [hsum]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring

private lemma circleLogDeriv_ofReal {n : ℕ} {a : Fin (n + 2) → ℝ → ℂ} {x : ℝ}
    (htop : star (a (Fin.last (n + 1)) x) = (-1 : ℂ) ^ (n + 1) * a (Fin.last (n + 1)) x) :
    (circleLogDeriv n a x : ℂ) =
      (a ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ x +
        (-1 : ℂ) ^ (n + 1) * star (a ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ x)) /
      (((n + 1 : ℕ) : ℂ) * a (Fin.last (n + 1)) x) := by
  set z : ℂ :=
    (a ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ x +
      (-1 : ℂ) ^ (n + 1) * star (a ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ x)) /
    (((n + 1 : ℕ) : ℂ) * a (Fin.last (n + 1)) x)
  have hconj : star z = z := by
    change (starRingEnd ℂ) z = z
    simp only [z, map_div₀, map_add, map_mul, map_pow, map_neg, map_one,
      Complex.star_def, Complex.conj_conj, Complex.conj_natCast]
    have htop' : (starRingEnd ℂ) (a (Fin.last (n + 1)) x) =
        (-1 : ℂ) ^ (n + 1) * a (Fin.last (n + 1)) x := htop
    rw [htop']
    have hsq : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hnum : (starRingEnd ℂ) (a ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ x) +
        (-1 : ℂ) ^ (n + 1) * a ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ x =
        (-1 : ℂ) ^ (n + 1) * (a ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ x +
          (-1 : ℂ) ^ (n + 1) *
            (starRingEnd ℂ) (a ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ x)) := by
      calc
        _ = (-1 : ℂ) ^ (n + 1) * a ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ x +
            1 * (starRingEnd ℂ) (a ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ x) := by ring
        _ = (-1 : ℂ) ^ (n + 1) * a ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ x +
            ((-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1)) *
              (starRingEnd ℂ) (a ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ x) := by rw [hsq]
        _ = _ := by ring
    have hden : (((n + 1 : ℕ) : ℂ)) * ((-1 : ℂ) ^ (n + 1) * a (Fin.last (n + 1)) x) =
        (-1 : ℂ) ^ (n + 1) * ((((n + 1 : ℕ) : ℂ)) * a (Fin.last (n + 1)) x) := by ring
    have hne : (-1 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hnum, hden, mul_div_mul_left _ _ hne]
  have him : z.im = 0 := Complex.conj_eq_iff_im.mp hconj
  show (z.re : ℂ) = z
  exact Complex.ext rfl (by simp [him])

private lemma contDiff_norm_of_symm {k : ℕ} {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hne : ∀ x, f x ≠ 0)
    (hsym : ∀ x, star (f x) = (-1 : ℂ) ^ k * f x) :
    ContDiff ℝ ∞ (fun x => ‖f x‖) := by
  by_cases heven : Even k
  · have hreal : ∀ x, (f x).im = 0 := by
      intro x
      have hx := hsym x
      rw [heven.neg_one_pow, one_mul] at hx
      exact Complex.conj_eq_iff_im.mp hx
    have hre_ne : ∀ x, (f x).re ≠ 0 := by
      intro x h0
      exact hne x (Complex.ext h0 (hreal x))
    have hre_cd : ContDiff ℝ ∞ (fun x => (f x).re) := Complex.reCLM.contDiff.comp hf
    have hsign : (∀ x, 0 < (f x).re) ∨ (∀ x, (f x).re < 0) := by
      rcases lt_or_gt_of_ne (hre_ne 0) with hneg | hpos
      · right
        intro x
        by_contra hx
        push Not at hx
        have hmem : (0 : ℝ) ∈ Set.Icc ((f 0).re) ((f x).re) := ⟨le_of_lt hneg, hx⟩
        obtain ⟨y, _, hy⟩ := intermediate_value_uIcc hre_cd.continuous.continuousOn
          (Set.Icc_subset_uIcc hmem)
        exact hre_ne y hy
      · left
        intro x
        by_contra hx
        push Not at hx
        have hmem : (0 : ℝ) ∈ Set.Icc ((f x).re) ((f 0).re) := ⟨hx, le_of_lt hpos⟩
        obtain ⟨y, _, hy⟩ := intermediate_value_uIcc hre_cd.continuous.continuousOn
          (Set.Icc_subset_uIcc' hmem)
        exact hre_ne y hy
    rcases hsign with hpos | hneg
    · have heq : (fun x => ‖f x‖) = fun x => (f x).re := by
        ext x
        have hfx : f x = ((f x).re : ℂ) := Complex.ext (by simp) (by simp [hreal x])
        calc
          ‖f x‖ = ‖((f x).re : ℂ)‖ := congrArg norm hfx
          _ = |(f x).re| := by rw [Complex.norm_real, Real.norm_eq_abs]
          _ = (f x).re := abs_of_pos (hpos x)
      rw [heq]; exact hre_cd
    · have heq : (fun x => ‖f x‖) = fun x => -(f x).re := by
        ext x
        have hfx : f x = ((f x).re : ℂ) := Complex.ext (by simp) (by simp [hreal x])
        calc
          ‖f x‖ = ‖((f x).re : ℂ)‖ := congrArg norm hfx
          _ = |(f x).re| := by rw [Complex.norm_real, Real.norm_eq_abs]
          _ = -(f x).re := abs_of_neg (hneg x)
      rw [heq]; exact hre_cd.neg
  · have hodd : Odd k := Nat.not_even_iff_odd.mp heven
    have himag : ∀ x, (f x).re = 0 := by
      intro x
      have hx := hsym x
      rw [hodd.neg_one_pow, neg_one_mul] at hx
      have hre := congrArg Complex.re hx
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
      linarith
    have him_ne : ∀ x, (f x).im ≠ 0 := by
      intro x h0
      exact hne x (Complex.ext (himag x) h0)
    have him_cd : ContDiff ℝ ∞ (fun x => (f x).im) := Complex.imCLM.contDiff.comp hf
    have hsign : (∀ x, 0 < (f x).im) ∨ (∀ x, (f x).im < 0) := by
      rcases lt_or_gt_of_ne (him_ne 0) with hneg | hpos
      · right
        intro x
        by_contra hx
        push Not at hx
        have hmem : (0 : ℝ) ∈ Set.Icc ((f 0).im) ((f x).im) := ⟨le_of_lt hneg, hx⟩
        obtain ⟨y, _, hy⟩ := intermediate_value_uIcc him_cd.continuous.continuousOn
          (Set.Icc_subset_uIcc hmem)
        exact him_ne y hy
      · left
        intro x
        by_contra hx
        push Not at hx
        have hmem : (0 : ℝ) ∈ Set.Icc ((f x).im) ((f 0).im) := ⟨hx, le_of_lt hpos⟩
        obtain ⟨y, _, hy⟩ := intermediate_value_uIcc him_cd.continuous.continuousOn
          (Set.Icc_subset_uIcc' hmem)
        exact him_ne y hy
    rcases hsign with hpos | hneg
    · have heq : (fun x => ‖f x‖) = fun x => (f x).im := by
        ext x
        have hfx : f x = ((f x).im : ℂ) * Complex.I :=
          Complex.ext (by simp [himag x]) (by simp)
        calc
          ‖f x‖ = ‖((f x).im : ℂ) * Complex.I‖ := congrArg norm hfx
          _ = |(f x).im| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
                Real.norm_eq_abs]
          _ = (f x).im := abs_of_pos (hpos x)
      rw [heq]; exact him_cd
    · have heq : (fun x => ‖f x‖) = fun x => -(f x).im := by
        ext x
        have hfx : f x = ((f x).im : ℂ) * Complex.I :=
          Complex.ext (by simp [himag x]) (by simp)
        calc
          ‖f x‖ = ‖((f x).im : ℂ) * Complex.I‖ := congrArg norm hfx
          _ = |(f x).im| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
                Real.norm_eq_abs]
          _ = -(f x).im := abs_of_neg (hneg x)
      rw [heq]; exact him_cd.neg

private lemma contDiff_integral_zero {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun x => ∫ t in (0 : ℝ)..x, w t) := by
  rw [contDiff_infty]
  intro m
  cases m with
  | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact intervalIntegral.continuous_primitive
        (fun a b => hw.continuous.intervalIntegrable a b) 0
  | succ k =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun x => ?_, by simp, ?_⟩
      · exact (intervalIntegral.integral_hasDerivAt_right
          (hw.continuous.intervalIntegrable 0 x)
          (hw.continuous.stronglyMeasurableAtFilter _ _)
          hw.continuous.continuousAt).differentiableAt
      · have hderiv : deriv (fun x => ∫ t in (0 : ℝ)..x, w t) = w := by
          ext x
          exact (intervalIntegral.integral_hasDerivAt_right
            (hw.continuous.intervalIntegrable 0 x)
            (hw.continuous.stronglyMeasurableAtFilter _ _)
            hw.continuous.continuousAt).deriv
        rw [hderiv]
        have hle : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
        exact hw.of_le hle

private lemma circleCandidateDensity_isSmoothPeriodicPos
    {n : ℕ} {a : Fin (n + 2) → ℝ → ℂ}
    (ha : ∀ k, IsSmoothPeriodic (a k))
    (hne : ∀ x, a (Fin.last (n + 1)) x ≠ 0)
    (hsym : ∀ x, star (a (Fin.last (n + 1)) x) = (-1 : ℂ) ^ (n + 1) * a (Fin.last (n + 1)) x)
    (hper : ∫ t in (0 : ℝ)..(2 * Real.pi), circleLogDeriv n a t = 0) :
    IsSmoothPeriodicPos (circleCandidateDensity n a) := by
  set j₀ : Fin (n + 2) := ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
  have hw_cd : ContDiff ℝ ∞ (circleLogDeriv n a) := by
    unfold circleLogDeriv
    have hnum : ContDiff ℝ ∞ (fun x =>
        a j₀ x + (-1 : ℂ) ^ (n + 1) * star (a j₀ x)) :=
      (ha j₀).1.add (contDiff_const.mul (isSmoothPeriodic_star (ha j₀)).1)
    have hden : ContDiff ℝ ∞ (fun x => (((n + 1 : ℕ) : ℂ) * a (Fin.last (n + 1)) x)) :=
      contDiff_const.mul (ha (Fin.last (n + 1))).1
    have hden_ne : ∀ x, (((n + 1 : ℕ) : ℂ) * a (Fin.last (n + 1)) x) ≠ 0 := fun x =>
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (hne x)
    have hden_inv : ContDiff ℝ ∞ (fun x => ((((n + 1 : ℕ) : ℂ) * a (Fin.last (n + 1)) x))⁻¹) := by
      have hre : ContDiff ℝ ∞ (fun x => ((((n + 1 : ℕ) : ℂ) * a (Fin.last (n + 1)) x)).re) :=
        Complex.reCLM.contDiff.comp hden
      have him : ContDiff ℝ ∞ (fun x => ((((n + 1 : ℕ) : ℂ) * a (Fin.last (n + 1)) x)).im) :=
        Complex.imCLM.contDiff.comp hden
      have hnsq : ContDiff ℝ ∞ (fun x =>
          ((((n + 1 : ℕ) : ℂ) * a (Fin.last (n + 1)) x)).re ^ 2 +
          ((((n + 1 : ℕ) : ℂ) * a (Fin.last (n + 1)) x)).im ^ 2) :=
        (hre.pow 2).add (him.pow 2)
      have hnsq_ne : ∀ x, ((((n + 1 : ℕ) : ℂ) * a (Fin.last (n + 1)) x)).re ^ 2 +
          ((((n + 1 : ℕ) : ℂ) * a (Fin.last (n + 1)) x)).im ^ 2 ≠ 0 := by
        intro x h0
        have hpos := Complex.normSq_pos.mpr (hden_ne x)
        have heq : Complex.normSq (((n + 1 : ℕ) : ℂ) * a (Fin.last (n + 1)) x) =
            ((((n + 1 : ℕ) : ℂ) * a (Fin.last (n + 1)) x)).re ^ 2 +
            ((((n + 1 : ℕ) : ℂ) * a (Fin.last (n + 1)) x)).im ^ 2 := by
          simp [Complex.normSq_apply, sq]
        linarith
      have hinv_eq : (fun x => ((((n + 1 : ℕ) : ℂ) * a (Fin.last (n + 1)) x))⁻¹) =
          fun x => Complex.conjCLE (((n + 1 : ℕ) : ℂ) * a (Fin.last (n + 1)) x) *
            Complex.ofRealCLM ((((((n + 1 : ℕ) : ℂ) * a (Fin.last (n + 1)) x)).re ^ 2 +
              ((((n + 1 : ℕ) : ℂ) * a (Fin.last (n + 1)) x)).im ^ 2)⁻¹) := by
        ext x
        rw [Complex.inv_def, Complex.ofRealCLM_apply, Complex.conjCLE_apply]
        congr 2
        simp [Complex.normSq_apply, sq]
      rw [hinv_eq]
      exact (Complex.conjCLE.contDiff.comp hden).mul
        (Complex.ofRealCLM.contDiff.comp (hnsq.inv hnsq_ne))
    have hdiv : ContDiff ℝ ∞ (fun x =>
        (a j₀ x + (-1 : ℂ) ^ (n + 1) * star (a j₀ x)) /
          (((n + 1 : ℕ) : ℂ) * a (Fin.last (n + 1)) x)) := by
      simp_rw [div_eq_mul_inv]
      exact hnum.mul hden_inv
    exact Complex.reCLM.contDiff.comp hdiv
  have hw_per : Function.Periodic (circleLogDeriv n a) (2 * Real.pi) := by
    intro x
    unfold circleLogDeriv
    rw [(ha j₀).2 x, (ha (Fin.last (n + 1))).2 x]
  have hnorm_cd : ContDiff ℝ ∞ (fun x => ‖a (Fin.last (n + 1)) x‖) :=
    contDiff_norm_of_symm (ha (Fin.last (n + 1))).1 hne hsym
  have hint_cd : ContDiff ℝ ∞ (fun x => ∫ t in (0 : ℝ)..x, circleLogDeriv n a t) :=
    contDiff_integral_zero hw_cd
  have hint_per : Function.Periodic (fun x => ∫ t in (0 : ℝ)..x, circleLogDeriv n a t)
      (2 * Real.pi) := by
    intro x
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hw_cd.continuous.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (hw_cd.continuous.intervalIntegrable (μ := volume) (2 * Real.pi) (x + 2 * Real.pi))).symm
    dsimp only
    rw [h1, hper, zero_add]
    have hshift := intervalIntegral.integral_comp_add_right (circleLogDeriv n a) (2 * Real.pi)
      (a := 0) (b := x)
    simp only [zero_add] at hshift
    rw [← hshift]
    exact intervalIntegral.integral_congr fun t _ => hw_per t
  refine ⟨?_, ?_, ?_⟩
  · exact (hnorm_cd.inv fun x => norm_ne_zero_iff.mpr (hne x)).mul (Real.contDiff_exp.comp hint_cd)
  · intro x
    simp only [circleCandidateDensity, (ha (Fin.last (n + 1))).2 x, hint_per x]
  · intro x
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hne x))) (Real.exp_pos _)

private lemma circle_density_eq_mul_candidate
    {n : ℕ} {a : Fin (n + 2) → ℝ → ℂ}
    (ha : ∀ k, IsSmoothPeriodic (a k))
    (hne : ∀ x, a (Fin.last (n + 1)) x ≠ 0)
    {ρ : ℝ → ℝ} (hρ : IsSmoothPeriodicPos ρ)
    (hcoeff : ∀ (j : Fin (n + 2)) (x : ℝ),
      circleAdjointCoeff (n + 1) a ρ j x = (ρ x : ℂ) * a j x) :
    (∀ x, star (a (Fin.last (n + 1)) x) = (-1 : ℂ) ^ (n + 1) * a (Fin.last (n + 1)) x) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), circleLogDeriv n a t = 0) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ x, ρ x = c * circleCandidateDensity n a x) := by
  have hρc : IsSmoothPeriodic (fun y => (ρ y : ℂ)) := isSmoothPeriodic_ofReal hρ.1 hρ.2.1
  have hsym : ∀ x, star (a (Fin.last (n + 1)) x) = (-1 : ℂ) ^ (n + 1) * a (Fin.last (n + 1)) x := by
    intro x
    have hc := hcoeff (Fin.last (n + 1)) x
    simp only [circleAdjointCoeff, Fin.val_last] at hc
    rw [Finset.sum_eq_single (Fin.last (n + 1))] at hc
    · simp only [Fin.val_last, le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, mul_one,
        Nat.sub_self, iteratedDeriv_zero] at hc
      have h1 : (-1 : ℂ) ^ (n + 1) * star (a (Fin.last (n + 1)) x) = a (Fin.last (n + 1)) x := by
        apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (hρ.2.2 x).ne')
        simpa [mul_assoc, mul_comm, mul_left_comm] using hc
      have h2 := congrArg (fun z => (-1 : ℂ) ^ (n + 1) * z) h1
      have hsq : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      simpa [← mul_assoc, hsq] using h2
    · intro k _ hk
      have hlt : ¬ (n + 1 ≤ k.1) := by
        have := k.2
        have hne' : k.1 ≠ n + 1 := fun h => hk (Fin.ext h)
        omega
      simp [hlt]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hode : ∀ x, deriv (fun y => a (Fin.last (n + 1)) y * (ρ y : ℂ)) x =
      a (Fin.last (n + 1)) x * (ρ x : ℂ) * (circleLogDeriv n a x : ℂ) := by
    intro x
    set j₀ : Fin (n + 2) := ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
    have hc := hcoeff j₀ x
    simp only [circleAdjointCoeff, j₀] at hc
    have hsum2 : ∑ k : Fin (n + 2),
          (if n ≤ k.1 then
            (-1 : ℂ) ^ k.1 * (Nat.choose k.1 n : ℂ) *
              iteratedDeriv (k.1 - n) (fun y => star (a k y) * (ρ y : ℂ)) x
          else 0) =
        (-1 : ℂ) ^ n * (star (a j₀ x) * (ρ x : ℂ)) +
          (-1 : ℂ) ^ (n + 1) * ((n + 1 : ℕ) : ℂ) *
            deriv (fun y => star (a (Fin.last (n + 1)) y) * (ρ y : ℂ)) x := by
      have hsplit : (Finset.univ : Finset (Fin (n + 2))).filter (fun k => n ≤ k.1) =
          {j₀, Fin.last (n + 1)} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, j₀, Fin.val_last]
        omega
      rw [← Finset.sum_filter, hsplit, Finset.sum_pair]
      · simp only [j₀, Fin.val_last, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self,
          iteratedDeriv_zero, Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
          iteratedDeriv_one]
      · intro h
        have := congrArg Fin.val h
        simp [j₀] at this
    rw [hsum2] at hc
    have hfun : (fun y => star (a (Fin.last (n + 1)) y) * (ρ y : ℂ)) =
        fun y => (-1 : ℂ) ^ (n + 1) * (a (Fin.last (n + 1)) y * (ρ y : ℂ)) := by
      ext y; rw [hsym y]; ring
    rw [hfun, deriv_const_mul] at hc
    · have hsq : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hneg : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by
        rw [pow_succ]; ring
      have hlin : ((n + 1 : ℕ) : ℂ) * deriv (fun y => a (Fin.last (n + 1)) y * (ρ y : ℂ)) x =
          (ρ x : ℂ) * (a j₀ x + (-1 : ℂ) ^ (n + 1) * star (a j₀ x)) := by
        have hstep : (-1 : ℂ) ^ (n + 1) * ((n + 1 : ℕ) : ℂ) *
            ((-1 : ℂ) ^ (n + 1) * deriv (fun y => a (Fin.last (n + 1)) y * (ρ y : ℂ)) x) =
            ((n + 1 : ℕ) : ℂ) * deriv (fun y => a (Fin.last (n + 1)) y * (ρ y : ℂ)) x := by
          calc
            _ = ((-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1)) *
                (((n + 1 : ℕ) : ℂ) * deriv (fun y => a (Fin.last (n + 1)) y * (ρ y : ℂ)) x) := by
                  ring
            _ = _ := by rw [hsq, one_mul]
        rw [hstep] at hc
        rw [hneg]
        linear_combination hc
      rw [circleLogDeriv_ofReal (hsym x)]
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      apply mul_left_cancel₀ hn1
      rw [hlin]
      field_simp [hne x, hn1]
      ring
    · exact ((ha (Fin.last (n + 1))).1.mul hρc.1).differentiable (by simp) x
  set j₀ : Fin (n + 2) := ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
  have hw_cont : Continuous (circleLogDeriv n a) := by
    unfold circleLogDeriv
    refine Complex.continuous_re.comp ?_
    refine ((ha j₀).1.continuous.add (continuous_const.mul
      (isSmoothPeriodic_star (ha j₀)).1.continuous)).div
      (continuous_const.mul (ha (Fin.last (n + 1))).1.continuous) fun x => ?_
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (hne x)
  set I : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, circleLogDeriv n a t
  have hI_deriv : ∀ x, HasDerivAt I (circleLogDeriv n a x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 x)
      (hw_cont.stronglyMeasurableAtFilter _ _) hw_cont.continuousAt
  set g : ℝ → ℂ := fun x => a (Fin.last (n + 1)) x * (ρ x : ℂ) * ((Real.exp (-I x) : ℝ) : ℂ)
  have hg_deriv : ∀ x, HasDerivAt g 0 x := by
    intro x
    have h1 : HasDerivAt (fun y => a (Fin.last (n + 1)) y * (ρ y : ℂ))
        (a (Fin.last (n + 1)) x * (ρ x : ℂ) * (circleLogDeriv n a x : ℂ)) x := by
      rw [← hode x]
      exact (((ha (Fin.last (n + 1))).1.mul hρc.1).differentiable (by simp) x).hasDerivAt
    have hnegI : HasDerivAt (fun y => -I y) (-circleLogDeriv n a x) x := (hI_deriv x).neg
    have h2r : HasDerivAt (fun y => Real.exp (-I y))
        (Real.exp (-I x) * (-circleLogDeriv n a x)) x :=
      hnegI.exp
    have h2 : HasDerivAt (fun y => ((Real.exp (-I y) : ℝ) : ℂ))
        (((Real.exp (-I x) * (-circleLogDeriv n a x) : ℝ) : ℂ)) x := by
      have h0 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h2r
      simpa [Function.comp_def, Complex.ofRealCLM_apply] using h0
    have hmul : HasDerivAt g
        (a (Fin.last (n + 1)) x * (ρ x : ℂ) * (circleLogDeriv n a x : ℂ) *
            ((Real.exp (-I x) : ℝ) : ℂ) +
          a (Fin.last (n + 1)) x * (ρ x : ℂ) *
            (((Real.exp (-I x) * (-circleLogDeriv n a x) : ℝ) : ℂ))) x :=
      h1.mul h2
    have hzero :
        a (Fin.last (n + 1)) x * (ρ x : ℂ) * (circleLogDeriv n a x : ℂ) *
            ((Real.exp (-I x) : ℝ) : ℂ) +
          a (Fin.last (n + 1)) x * (ρ x : ℂ) *
            (((Real.exp (-I x) * (-circleLogDeriv n a x) : ℝ) : ℂ)) = 0 := by
      push_cast
      ring
    rw [hzero] at hmul
    exact hmul
  have hg_const : ∀ x, g x = g 0 := fun x =>
    is_const_of_deriv_eq_zero (fun y => (hg_deriv y).differentiableAt)
      (fun y => (hg_deriv y).deriv) x 0
  have hg0 : g 0 = a (Fin.last (n + 1)) 0 * (ρ 0 : ℂ) := by
    simp [g, I]
  have hρ_eq : ∀ x, ρ x = (‖a (Fin.last (n + 1)) 0‖ * ρ 0) * circleCandidateDensity n a x := by
    intro x
    have hgx := congrArg (fun z : ℂ => ‖z‖) (hg_const x)
    rw [hg0] at hgx
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ.2.2 _),
      abs_of_pos (Real.exp_pos _)] at hgx
    have hmul : ‖a (Fin.last (n + 1)) x‖ * ρ x =
        ‖a (Fin.last (n + 1)) 0‖ * ρ 0 * Real.exp (I x) := by
      have h1 := congrArg (fun t => t * Real.exp (I x)) hgx
      simp only [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1
      linarith
    have hna : ‖a (Fin.last (n + 1)) x‖ ≠ 0 := norm_ne_zero_iff.mpr (hne x)
    unfold circleCandidateDensity
    change ρ x = ‖a (Fin.last (n + 1)) 0‖ * ρ 0 * (‖a (Fin.last (n + 1)) x‖⁻¹ * Real.exp (I x))
    apply mul_left_cancel₀ hna
    calc
      ‖a (Fin.last (n + 1)) x‖ * ρ x = ‖a (Fin.last (n + 1)) 0‖ * ρ 0 * Real.exp (I x) := hmul
      _ = ‖a (Fin.last (n + 1)) x‖ *
          (‖a (Fin.last (n + 1)) 0‖ * ρ 0 * (‖a (Fin.last (n + 1)) x‖⁻¹ * Real.exp (I x))) := by
            field_simp [hna]
  have hper0 : ∫ t in (0 : ℝ)..(2 * Real.pi), circleLogDeriv n a t = 0 := by
    have h2pi := hρ_eq (2 * Real.pi)
    have h0 := hρ_eq 0
    have hρp : ρ (2 * Real.pi) = ρ 0 := by simpa using hρ.2.1 0
    have hap : a (Fin.last (n + 1)) (2 * Real.pi) = a (Fin.last (n + 1)) 0 := by
      simpa using (ha (Fin.last (n + 1))).2 0
    rw [hρp] at h2pi
    have hcand : circleCandidateDensity n a (2 * Real.pi) = circleCandidateDensity n a 0 :=
      mul_left_cancel₀ (mul_pos (norm_pos_iff.mpr (hne 0)) (hρ.2.2 0)).ne' (h2pi.symm.trans h0)
    simp only [circleCandidateDensity, hap, intervalIntegral.integral_same, Real.exp_zero] at hcand
    have hexp : Real.exp (∫ t in (0 : ℝ)..(2 * Real.pi), circleLogDeriv n a t) = 1 :=
      mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr (hne 0))) hcand
    exact Real.exp_injective (hexp.trans Real.exp_zero.symm)
  exact ⟨hsym, hper0, ‖a (Fin.last (n + 1)) 0‖ * ρ 0,
    mul_pos (norm_pos_iff.mpr (hne 0)) (hρ.2.2 0), hρ_eq⟩

private lemma circleAdjointCoeff_const_mul {m : ℕ} (a : Fin (m + 1) → ℝ → ℂ)
    (ρ : ℝ → ℝ) (c : ℝ) (j : Fin (m + 1)) (x : ℝ) :
    circleAdjointCoeff m a (fun y => c * ρ y) j x =
      (c : ℂ) * circleAdjointCoeff m a ρ j x := by
  simp only [circleAdjointCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · have hfun : (fun y => star (a k y) * ((c * ρ y : ℝ) : ℂ)) =
        fun y => (c : ℂ) * (star (a k y) * (ρ y : ℂ)) := by
      ext y; push_cast; ring
    rw [hfun, iteratedDeriv_const_mul_field]
    ring
  · ring

private theorem part2_circle_criterion
    (n : ℕ) (a : Fin (n + 2) → ℝ → ℂ)
    (ha : ∀ k, IsSmoothPeriodic (a k))
    (hne : ∀ x, a (Fin.last (n + 1)) x ≠ 0) :
    ((∃ ρ, IsSmoothPeriodicPos ρ ∧ IsCircleHermitian ρ (circleDiffOp (n + 1) a)) ↔
      (∀ x, star (a (Fin.last (n + 1)) x) = (-1 : ℂ) ^ (n + 1) * a (Fin.last (n + 1)) x) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), circleLogDeriv n a t = 0) ∧
      (∀ (j : Fin (n + 2)) (x : ℝ),
        circleAdjointCoeff (n + 1) a (circleCandidateDensity n a) j x =
          (circleCandidateDensity n a x : ℂ) * a j x)) ∧
    (∀ ρ, IsSmoothPeriodicPos ρ → IsCircleHermitian ρ (circleDiffOp (n + 1) a) →
      ∃ c : ℝ, 0 < c ∧ ∀ x, ρ x = c * circleCandidateDensity n a x) := by
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨ρ, hρ, hH⟩
      have hcoeff := (isCircleHermitian_iff_coeffs ha hρ).mp hH
      obtain ⟨hsym, hper, c, hc, hρ_eq⟩ := circle_density_eq_mul_candidate ha hne hρ hcoeff
      refine ⟨hsym, hper, fun j x => ?_⟩
      have hj := hcoeff j x
      have hρ_fun : ρ = fun y => c * circleCandidateDensity n a y := funext hρ_eq
      rw [hρ_fun, circleAdjointCoeff_const_mul] at hj
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      apply mul_left_cancel₀ hc0
      simpa [mul_assoc] using hj
    · rintro ⟨hsym, hper, hcoeff⟩
      have hρStar := circleCandidateDensity_isSmoothPeriodicPos ha hne hsym hper
      exact ⟨circleCandidateDensity n a, hρStar,
        (isCircleHermitian_iff_coeffs ha hρStar).mpr hcoeff⟩
  · intro ρ hρ hH
    have hcoeff := (isCircleHermitian_iff_coeffs ha hρ).mp hH
    exact (circle_density_eq_mul_candidate ha hne hρ hcoeff).2.2

end CircleCriterion

/-! #### Section C: Concrete Third-Order Circle and First-Order 2-Torus Examples -/

section ConcreteExamples

private lemma thirdOrderBadCoeff_smooth : ∀ k : Fin 4, IsSmoothPeriodic (thirdOrderBadCoeff k) := by
  intro k
  fin_cases k <;> exact ⟨contDiff_const, fun _ => rfl⟩

private lemma thirdOrderPeriodCoeff_smooth :
    ∀ k : Fin 4, IsSmoothPeriodic (thirdOrderPeriodCoeff k) := by
  intro k
  fin_cases k <;> exact ⟨contDiff_const, fun _ => rfl⟩

private theorem part3_thirdOrderBad :
    ¬ ∃ ρ, IsSmoothPeriodicPos ρ ∧ IsCircleHermitian ρ (circleDiffOp 3 thirdOrderBadCoeff) := by
  intro hex
  have hcrit := (part2_circle_criterion 2 thirdOrderBadCoeff thirdOrderBadCoeff_smooth
    (fun _ => Complex.I_ne_zero)).1.mp hex
  have hlog : ∀ x, circleLogDeriv 2 thirdOrderBadCoeff x = 0 := by
    intro x
    change ((thirdOrderBadCoeff ⟨2, by omega⟩ x +
      (-1 : ℂ) ^ 3 * star (thirdOrderBadCoeff ⟨2, by omega⟩ x)) /
      (((3 : ℕ) : ℂ) * thirdOrderBadCoeff ⟨3, by omega⟩ x)).re = 0
    simp [thirdOrderBadCoeff]
  have hcand : circleCandidateDensity 2 thirdOrderBadCoeff = fun _ => 1 := by
    ext x
    unfold circleCandidateDensity
    simp_rw [hlog]
    change ‖thirdOrderBadCoeff ⟨3, by omega⟩ x‖⁻¹ * Real.exp (∫ _ in (0 : ℝ)..x, (0 : ℝ)) = 1
    simp [thirdOrderBadCoeff]
  have h1 := hcrit.2.2 ⟨1, by omega⟩ 0
  rw [hcand] at h1
  unfold circleAdjointCoeff at h1
  rw [Fin.sum_univ_four] at h1
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    thirdOrderBadCoeff] at h1
  norm_num [iteratedDeriv_zero, iteratedDeriv_one, iteratedDeriv_succ] at h1

private theorem part3_thirdOrderPeriod :
    ¬ ∃ ρ, IsSmoothPeriodicPos ρ ∧
      IsCircleHermitian ρ (circleDiffOp 3 thirdOrderPeriodCoeff) := by
  intro hex
  have hcrit := (part2_circle_criterion 2 thirdOrderPeriodCoeff thirdOrderPeriodCoeff_smooth
    (fun _ => Complex.I_ne_zero)).1.mp hex
  have hlog : ∀ x, circleLogDeriv 2 thirdOrderPeriodCoeff x = (2 : ℝ) / 3 := by
    intro x
    change ((thirdOrderPeriodCoeff ⟨2, by omega⟩ x +
      (-1 : ℂ) ^ 3 * star (thirdOrderPeriodCoeff ⟨2, by omega⟩ x)) /
      (((3 : ℕ) : ℂ) * thirdOrderPeriodCoeff ⟨3, by omega⟩ x)).re = 2 / 3
    simp only [thirdOrderPeriodCoeff]
    have hval : (Complex.I + (-1 : ℂ) ^ 3 * star Complex.I) /
        (((3 : ℕ) : ℂ) * Complex.I) = ((2 / 3 : ℝ) : ℂ) := by
      have hstar : star Complex.I = -Complex.I := by simp
      rw [hstar]
      field_simp [Complex.I_ne_zero]
      push_cast
      ring
    rw [hval, Complex.ofReal_re]
  have hper := hcrit.2.1
  simp_rw [hlog] at hper
  rw [intervalIntegral.integral_const, smul_eq_mul] at hper
  linarith [Real.pi_pos]

private noncomputable def sWeight (x : ℝ) : ℂ := ((2 + Real.cos x : ℝ) : ℂ)

private lemma sWeight_smooth : IsSmoothPeriodic sWeight := by
  refine ⟨Complex.ofRealCLM.contDiff.comp (contDiff_const.add Real.contDiff_cos), fun x => ?_⟩
  show ((2 + Real.cos (x + 2 * Real.pi) : ℝ) : ℂ) = ((2 + Real.cos x : ℝ) : ℂ)
  rw [Real.cos_add_two_pi]

private lemma sWeight_ne_zero (x : ℝ) : sWeight x ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  have := Real.neg_one_le_cos x
  linarith

private lemma star_sWeight (x : ℝ) : star (sWeight x) = sWeight x :=
  Complex.conj_ofReal (2 + Real.cos x)

private noncomputable def thirdOrderNonconstCoeff : Fin 4 → ℝ → ℂ
  | ⟨0, _⟩ => fun x => Complex.I * (sWeight x)⁻¹ * iteratedDeriv 3 sWeight x
  | ⟨1, _⟩ => fun x => 3 * Complex.I * (sWeight x)⁻¹ * iteratedDeriv 2 sWeight x
  | ⟨2, _⟩ => fun x => 3 * Complex.I * (sWeight x)⁻¹ * iteratedDeriv 1 sWeight x
  | ⟨3, _⟩ => fun _ => Complex.I

private lemma thirdOrderNonconstCoeff_smooth :
    ∀ k : Fin 4, IsSmoothPeriodic (thirdOrderNonconstCoeff k) := by
  intro k
  have hinv : IsSmoothPeriodic (fun x => (sWeight x)⁻¹) :=
    ⟨sWeight_smooth.1.inv sWeight_ne_zero, fun x => by simp [sWeight_smooth.2 x]⟩
  fin_cases k
  · exact isSmoothPeriodic_mul
      (isSmoothPeriodic_mul ⟨contDiff_const, fun _ => rfl⟩ hinv)
      (isSmoothPeriodic_iteratedDeriv 3 sWeight_smooth)
  · exact isSmoothPeriodic_mul
      (isSmoothPeriodic_mul ⟨contDiff_const, fun _ => rfl⟩ hinv)
      (isSmoothPeriodic_iteratedDeriv 2 sWeight_smooth)
  · exact isSmoothPeriodic_mul
      (isSmoothPeriodic_mul ⟨contDiff_const, fun _ => rfl⟩ hinv)
      (isSmoothPeriodic_iteratedDeriv 1 sWeight_smooth)
  · exact ⟨contDiff_const, fun _ => rfl⟩

private lemma thirdOrderNonconst_eq_conj {f : ℝ → ℂ} (hf : IsSmoothPeriodic f) (x : ℝ) :
    circleDiffOp 3 thirdOrderNonconstCoeff f x =
      Complex.I * (sWeight x)⁻¹ * iteratedDeriv 3 (fun y => sWeight y * f y) x := by
  rw [iteratedDeriv_mul_eq_sum 3 sWeight_smooth.1 hf.1 x]
  unfold circleDiffOp
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    thirdOrderNonconstCoeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, iteratedDeriv_zero]
  have hs := sWeight_ne_zero x
  norm_num
  field_simp [hs]

private lemma thirdOrderNonconst_hermitian :
    IsCircleHermitian (fun x => (2 + Real.cos x) ^ 2) (circleDiffOp 3 thirdOrderNonconstCoeff) := by
  intro f₁ f₂ hf₁ hf₂
  have hL : (fun x => star (f₁ x) * circleDiffOp 3 thirdOrderNonconstCoeff f₂ x *
      (((2 + Real.cos x) ^ 2 : ℝ) : ℂ)) =
      fun x => Complex.I * (star (sWeight x * f₁ x) *
        iteratedDeriv 3 (fun y => sWeight y * f₂ y) x) := by
    ext x
    rw [thirdOrderNonconst_eq_conj hf₂ x]
    have hs := sWeight_ne_zero x
    have hsq : (((2 + Real.cos x) ^ 2 : ℝ) : ℂ) = sWeight x * sWeight x := by
      simp [sWeight, sq]
    rw [hsq, star_mul', star_sWeight x]
    field_simp [hs]
  have hR : (fun x => star (circleDiffOp 3 thirdOrderNonconstCoeff f₁ x) * f₂ x *
      (((2 + Real.cos x) ^ 2 : ℝ) : ℂ)) =
      fun x => (-Complex.I) * (iteratedDeriv 3 (fun y => star (sWeight y * f₁ y)) x *
        (sWeight x * f₂ x)) := by
    ext x
    rw [thirdOrderNonconst_eq_conj hf₁ x]
    have hs := sWeight_ne_zero x
    have hsq : (((2 + Real.cos x) ^ 2 : ℝ) : ℂ) = sWeight x * sWeight x := by
      simp [sWeight, sq]
    have hsm : ContDiff ℝ ∞ (fun y => sWeight y * f₁ y) :=
      (isSmoothPeriodic_mul sWeight_smooth hf₁).1
    rw [hsq, star_mul', star_mul', star_inv₀, star_sWeight x, ← iteratedDeriv_star 3 hsm x]
    have hI : star Complex.I = -Complex.I := by simp
    rw [hI]
    field_simp [hs]
  rw [hL, hR, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [ibp_periodic_iterated 3
    (isSmoothPeriodic_star (isSmoothPeriodic_mul sWeight_smooth hf₁))
    (isSmoothPeriodic_mul sWeight_smooth hf₂)]
  norm_num

private theorem part3_thirdOrderNonconst :
    ∃ a : Fin 4 → ℝ → ℂ, (∀ k, IsSmoothPeriodic (a k)) ∧ (∀ x, a (Fin.last 3) x = Complex.I) ∧
      IsCircleHermitian (fun x => (2 + Real.cos x) ^ 2) (circleDiffOp 3 a) ∧
      ¬ IsCircleHermitian (fun _ => 1) (circleDiffOp 3 a) := by
  refine ⟨thirdOrderNonconstCoeff, thirdOrderNonconstCoeff_smooth, fun _ => rfl,
    thirdOrderNonconst_hermitian, ?_⟩
  intro hH1
  have hρ₀ : IsSmoothPeriodicPos (fun x => (2 + Real.cos x) ^ 2) := by
    refine ⟨(contDiff_const.add Real.contDiff_cos).pow 2,
      fun x => by simp [Real.cos_add_two_pi], fun x => ?_⟩
    have h1 : 0 < 2 + Real.cos x := by linarith [Real.neg_one_le_cos x]
    exact sq_pos_of_pos h1
  have hρ₁ : IsSmoothPeriodicPos (fun _ => 1) :=
    ⟨contDiff_const, fun _ => rfl, fun _ => zero_lt_one⟩
  have hu := (part2_circle_criterion 2 thirdOrderNonconstCoeff thirdOrderNonconstCoeff_smooth
    (fun _ => Complex.I_ne_zero)).2
  obtain ⟨c₀, hc₀, h0eq⟩ := hu _ hρ₀ thirdOrderNonconst_hermitian
  obtain ⟨c₁, hc₁, h1eq⟩ := hu _ hρ₁ hH1
  have hconst : ∀ x, (2 + Real.cos x) ^ 2 = c₀ / c₁ := by
    intro x
    have hx0 := h0eq x
    have hx1 := h1eq x
    have hcand : circleCandidateDensity 2 thirdOrderNonconstCoeff x = 1 / c₁ := by
      rw [eq_div_iff hc₁.ne']; linarith
    rw [hx0, hcand]; ring
  have h0v := hconst 0
  have hpiv := hconst Real.pi
  simp [Real.cos_zero, Real.cos_pi] at h0v hpiv
  linarith

private theorem part3_torusAttractor :
    ¬ ∃ ρ, IsSmoothBiperiodicPos ρ ∧ IsTorusHermitian ρ torusAttractorOp := by
  rintro ⟨ρ, hρ, hH⟩
  set f₁ : ℝ × ℝ → ℂ := fun _ => 1
  set f₂ : ℝ × ℝ → ℂ := fun p => (Real.cos p.2 : ℂ)
  have hf₁ : IsSmoothBiperiodic f₁ := ⟨contDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩
  have hf₂ : IsSmoothBiperiodic f₂ :=
    ⟨Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp contDiff_snd),
      fun _ _ => rfl, fun _ ψ => by
        show ((Real.cos (ψ + 2 * Real.pi) : ℝ) : ℂ) = ((Real.cos ψ : ℝ) : ℂ)
        rw [Real.cos_add_two_pi]⟩
  have hD₁ : ∀ p, torusAttractorOp f₁ p = 0 := by
    intro p
    simp [torusAttractorOp, f₁]
  have hD₂ : ∀ p, torusAttractorOp f₂ p = -Complex.I * (((Real.sin p.2) ^ 2 : ℝ) : ℂ) := by
    intro p
    simp only [torusAttractorOp, f₂]
    have hd1 : deriv (fun _ : ℝ => (Real.cos p.2 : ℂ)) p.1 = 0 := deriv_const _ _
    have hd2 : deriv (fun s : ℝ => (Real.cos s : ℂ)) p.2 = (-Real.sin p.2 : ℂ) := by
      have h : HasDerivAt (fun s : ℝ => (Real.cos s : ℂ)) (-(Real.sin p.2 : ℂ)) p.2 := by
        have h0 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 (Real.hasDerivAt_cos p.2)
        simpa [Function.comp_def, Complex.ofRealCLM_apply] using h0
      exact h.deriv
    rw [hd1, hd2, zero_add]
    push_cast
    ring
  have heq := hH f₁ f₂ hf₁ hf₂
  simp only [hD₁, star_zero, zero_mul, intervalIntegral.integral_zero] at heq
  have hLHS :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        star (f₁ (θ, ψ)) * torusAttractorOp f₂ (θ, ψ) * (ρ (θ, ψ) : ℂ)) =
      (-Complex.I) * ((∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (Real.sin ψ) ^ 2 * ρ (θ, ψ) : ℝ) : ℂ) := by
    have hinner : ∀ θ, (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        star (f₁ (θ, ψ)) * torusAttractorOp f₂ (θ, ψ) * (ρ (θ, ψ) : ℂ)) =
        (-Complex.I) * ((∫ ψ in (0 : ℝ)..(2 * Real.pi), (Real.sin ψ) ^ 2 * ρ (θ, ψ) : ℝ) : ℂ) := by
      intro θ
      have hfun : (fun ψ => star (f₁ (θ, ψ)) * torusAttractorOp f₂ (θ, ψ) * (ρ (θ, ψ) : ℂ)) =
          fun ψ => (-Complex.I) * (((Real.sin ψ) ^ 2 * ρ (θ, ψ) : ℝ) : ℂ) := by
        ext ψ
        rw [hD₂]
        simp only [f₁, star_one, one_mul]
        push_cast
        ring
      rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [hLHS] at heq
  have hreal0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      (Real.sin ψ) ^ 2 * ρ (θ, ψ) = 0 := by
    have h0 := (mul_eq_zero.mp heq).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    exact Complex.ofReal_eq_zero.mp h0
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hinner_pos : ∀ θ : ℝ,
      0 < ∫ ψ in (0 : ℝ)..(2 * Real.pi), (Real.sin ψ) ^ 2 * ρ (θ, ψ) := by
    intro θ
    have hcont : Continuous (fun ψ => (Real.sin ψ) ^ 2 * ρ (θ, ψ)) :=
      (Real.continuous_sin.pow 2).mul (hρ.1.continuous.comp (continuous_const.prodMk continuous_id))
    refine intervalIntegral.integral_pos h2pi hcont.continuousOn
      (fun ψ _ => mul_nonneg (sq_nonneg _) (le_of_lt (hρ.2.2.2 _))) ?_
    refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    rw [Real.sin_pi_div_two, one_pow, one_mul]
    exact hρ.2.2.2 (θ, Real.pi / 2)
  have houter_cont : Continuous (fun θ => ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      (Real.sin ψ) ^ 2 * ρ (θ, ψ)) := by
    have hjoint : Continuous (fun p : ℝ × ℝ => (Real.sin p.2) ^ 2 * ρ p) :=
      ((Real.continuous_sin.comp continuous_snd).pow 2).mul hρ.1.continuous
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hjoint 0 (2 * Real.pi)
  have houter_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), (Real.sin ψ) ^ 2 * ρ (θ, ψ) :=
    intervalIntegral.integral_pos h2pi houter_cont.continuousOn
      (fun θ _ => le_of_lt (hinner_pos θ))
      ⟨0, ⟨le_refl _, le_of_lt h2pi⟩, hinner_pos 0⟩
  linarith

private lemma intervalIntegral_swap_continuous {F : ℝ × ℝ → ℂ} (hF : Continuous F)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ θ in a..b, ∫ ψ in a..b, F (θ, ψ)) = (∫ ψ in a..b, ∫ θ in a..b, F (θ, ψ)) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  have hint : Integrable (Function.uncurry fun θ ψ => F (θ, ψ))
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b))) := by
    rw [Measure.prod_restrict]
    have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
    exact (hF.continuousOn.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma torusShiftOp_hermitian_of_eta {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) :
    IsTorusHermitian (fun p => η p.2) torusShiftOp := by
  intro f₁ f₂ hf₁ hf₂
  have hcont_L : Continuous (fun p : ℝ × ℝ =>
      star (f₁ p) * torusShiftOp f₂ p * (η p.2 : ℂ)) := by
    have hd : Continuous (fun p : ℝ × ℝ => deriv (fun t => f₂ (t, p.2)) p.1) := by
      have hfderiv : Continuous (fun p : ℝ × ℝ => fderiv ℝ f₂ p (1, 0)) :=
        ((hf₂.1.continuous_fderiv (by simp)).clm_apply continuous_const)
      have heq : (fun p : ℝ × ℝ => deriv (fun t => f₂ (t, p.2)) p.1) =
          fun p : ℝ × ℝ => fderiv ℝ f₂ p (1, 0) := by
        ext p
        have hcomp : HasDerivAt (fun t => f₂ (t, p.2)) (fderiv ℝ f₂ p (1, 0)) p.1 := by
          have h1 : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 :=
            (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
          exact ((hf₂.1.differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt p.1 h1
        exact hcomp.deriv
      rw [heq]; exact hfderiv
    exact (((Complex.conjCLE.continuous.comp hf₁.1.continuous).mul
      (continuous_const.mul hd)).mul
      (Complex.continuous_ofReal.comp (hη.continuous.comp continuous_snd)))
  have hcont_R : Continuous (fun p : ℝ × ℝ =>
      star (torusShiftOp f₁ p) * f₂ p * (η p.2 : ℂ)) := by
    have hd : Continuous (fun p : ℝ × ℝ => deriv (fun t => f₁ (t, p.2)) p.1) := by
      have hfderiv : Continuous (fun p : ℝ × ℝ => fderiv ℝ f₁ p (1, 0)) :=
        ((hf₁.1.continuous_fderiv (by simp)).clm_apply continuous_const)
      have heq : (fun p : ℝ × ℝ => deriv (fun t => f₁ (t, p.2)) p.1) =
          fun p : ℝ × ℝ => fderiv ℝ f₁ p (1, 0) := by
        ext p
        have hcomp : HasDerivAt (fun t => f₁ (t, p.2)) (fderiv ℝ f₁ p (1, 0)) p.1 := by
          have h1 : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 :=
            (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
          exact ((hf₁.1.differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt p.1 h1
        exact hcomp.deriv
      rw [heq]; exact hfderiv
    exact (((Complex.conjCLE.continuous.comp (continuous_const.mul hd)).mul
      hf₂.1.continuous).mul
      (Complex.continuous_ofReal.comp (hη.continuous.comp continuous_snd)))
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [intervalIntegral_swap_continuous hcont_L hle, intervalIntegral_swap_continuous hcont_R hle]
  refine intervalIntegral.integral_congr fun ψ _ => ?_
  have hg₁ : IsSmoothPeriodic (fun θ => f₁ (θ, ψ)) :=
    ⟨hf₁.1.comp (contDiff_id.prodMk contDiff_const), fun θ => hf₁.2.1 θ ψ⟩
  have hg₂ : IsSmoothPeriodic (fun θ => f₂ (θ, ψ)) :=
    ⟨hf₂.1.comp (contDiff_id.prodMk contDiff_const), fun θ => hf₂.2.1 θ ψ⟩
  have h1 : (fun θ => star (f₁ (θ, ψ)) * torusShiftOp f₂ (θ, ψ) * (η ψ : ℂ)) =
      fun θ => (Complex.I * (η ψ : ℂ)) * (star (f₁ (θ, ψ)) * deriv (fun t => f₂ (t, ψ)) θ) := by
    ext θ; simp only [torusShiftOp]; ring
  have h2 : (fun θ => star (torusShiftOp f₁ (θ, ψ)) * f₂ (θ, ψ) * (η ψ : ℂ)) =
      fun θ => (-Complex.I * (η ψ : ℂ)) * (deriv (fun t => star (f₁ (t, ψ))) θ * f₂ (θ, ψ)) := by
    ext θ
    simp only [torusShiftOp, star_mul']
    have hI : star Complex.I = -Complex.I := by simp
    rw [hI, deriv_star_eq (hg₁.1.differentiable (by simp) θ)]
    ring
  rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [ibp_periodic_one (isSmoothPeriodic_star hg₁) hg₂]
  ring

private theorem part3_torusShift :
    IsTorusHermitian (fun _ => 1) torusShiftOp ∧
      IsTorusHermitian (fun p => 2 + Real.cos p.2) torusShiftOp :=
  ⟨torusShiftOp_hermitian_of_eta contDiff_const,
    torusShiftOp_hermitian_of_eta (contDiff_const.add Real.contDiff_cos)⟩

end ConcreteExamples

end MO14331Proof

theorem OMA.solution : type_of% @OMA.S_mo_14331.main :=
  ⟨MO14331Proof.part1_general_manifold,
   MO14331Proof.part1_elliptic_uniqueness,
   MO14331Proof.part2_circle_criterion,
   MO14331Proof.part3_thirdOrderBad,
   MO14331Proof.part3_thirdOrderPeriod,
   MO14331Proof.part3_thirdOrderNonconst,
   MO14331Proof.part3_torusAttractor,
   MO14331Proof.part3_torusShift⟩
