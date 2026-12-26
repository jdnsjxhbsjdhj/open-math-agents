import OMAStatements.S_mo_495219

open scoped ContDiff Topology
open OMA.S_mo_495219 MeasureTheory

namespace P495219

lemma int_diff {l r : ℝ} {ρ σ : ℝ → ℝ} (hρ : Continuous ρ) (hσ : Continuous σ)
    (h : AgreeOff l r ρ σ) : Integrable (fun x => ρ x - σ x) := by
  apply (hρ.sub hσ).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc (a := l) (b := r))
  intro x hx
  simp [h x hx]

lemma int_eq_interval {l r L R : ℝ} {f : ℝ → ℝ} (h : ∀ x, x ∉ Set.Icc l r → f x = 0)
    (hL : L < l) (hR : r ≤ R) (hLR : L ≤ R) : ∫ x, f x = ∫ x in L..R, f x := by
  rw [intervalIntegral.integral_of_le hLR, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  apply h
  intro hc
  exact hx ⟨lt_of_lt_of_le hL hc.1, le_trans hc.2 hR⟩

lemma exists_diffeo {ρ σ : ℝ → ℝ} {l r : ℝ} (hρ : Metric ρ) (hσ : Metric σ)
    (h : AgreeOff l r ρ σ) (h0 : ∫ x, (ρ x - σ x) = 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, 0 < deriv φ x) ∧
      AgreeOff (min l r - 1) (max l r) φ id ∧ pull φ ρ = σ := by
  set L := min l r - 1 with hL
  set R := max l r with hR
  have hLl : L < l := by have := min_le_left l r; linarith
  have hrR : r ≤ R := le_max_right _ _
  have hLR : L ≤ R := by have := min_le_max (a := l) (b := r); linarith
  have hcρ := hρ.1.continuous
  have hcσ := hσ.1.continuous
  set F : ℝ → ℝ := fun x => ∫ t in L..x, ρ t with hF
  set G : ℝ → ℝ := fun x => ∫ t in L..x, σ t with hG
  have dF : ∀ x, HasDerivAt F (ρ x) x := fun x => (hcρ.integral_hasStrictDerivAt L x).hasDerivAt
  have dG : ∀ x, HasDerivAt G (σ x) x := fun x => (hcσ.integral_hasStrictDerivAt L x).hasDerivAt
  have sF : ContDiff ℝ ∞ F := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (dF x).differentiableAt, ?_⟩
    rw [show deriv F = ρ from funext fun x => (dF x).deriv]; exact hρ.1
  have sG : ContDiff ℝ ∞ G := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (dG x).differentiableAt, ?_⟩
    rw [show deriv G = σ from funext fun x => (dG x).deriv]; exact hσ.1
  have mF : StrictMono F := strictMono_of_deriv_pos fun x => by rw [(dF x).deriv]; exact hρ.2 x
  have sub : ∀ x, F x - G x = ∫ t in L..x, (ρ t - σ t) := fun x =>
    (intervalIntegral.integral_sub (hcρ.intervalIntegrable _ _) (hcσ.intervalIntegrable _ _)).symm
  have low : ∀ x, x ≤ L → F x = G x := by
    intro x hx
    have : F x - G x = 0 := by
      rw [sub]
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
      · simp
      intro t ht
      rw [Set.uIcc_of_ge hx] at ht
      have : ρ t = σ t := h t (fun hc => by have := hc.1; linarith [ht.2])
      simp [this]
    linarith
  have high : ∀ x, R ≤ x → F x = G x := by
    intro x hx
    have : F x - G x = 0 := by
      rw [sub, ← int_eq_interval (l := l) (r := r) (fun t ht => by simp [h t ht]) hLl
        (hrR.trans hx) (hLR.trans hx), h0]
    linarith
  have ex : ∀ x, ∃ y, F y = G x := by
    intro x
    rcases le_total x L with hx | hx
    · exact ⟨x, low x hx⟩
    rcases le_total R x with hx' | hx'
    · exact ⟨x, high x hx'⟩
    have mG : Monotone G := (strictMono_of_deriv_pos fun x => by
      rw [(dG x).deriv]; exact hσ.2 x).monotone
    have : G x ∈ Set.Icc (F L) (F R) := by
      rw [low L le_rfl, high R le_rfl]; exact ⟨mG hx, mG hx'⟩
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc hLR sF.continuous.continuousOn this
    exact ⟨y, hy⟩
  choose φ hφ using ex
  have sm : ContDiff ℝ ∞ φ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hne : ρ (φ x) ≠ 0 := (hρ.2 _).ne'
    have hf' : HasFDerivAt F
        ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne) : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ)
        (φ x) := (dF (φ x)).hasFDerivAt_equiv hne
    have cd : ContDiffAt ℝ ∞ F (φ x) := sF.contDiffAt
    have n0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    set g := cd.localInverse hf' n0 with hg
    have sg : ContDiffAt ℝ ∞ g (F (φ x)) := cd.to_localInverse hf' n0
    have ri : ∀ᶠ y in 𝓝 (F (φ x)), F (g y) = y :=
      (cd.hasStrictFDerivAt' hf' n0).eventually_right_inverse
    rw [hφ x] at sg ri
    have e : φ =ᶠ[𝓝 x] (g ∘ G) := by
      filter_upwards [sG.continuous.continuousAt.eventually ri] with z hz
      exact mF.injective (by rw [hφ z]; exact hz.symm)
    exact (sg.comp x sG.contDiffAt).congr_of_eventuallyEq e
  have der : ∀ x, ρ (φ x) * deriv φ x = σ x := by
    intro x
    have h1 : HasDerivAt (F ∘ φ) (ρ (φ x) * deriv φ x) x :=
      (dF (φ x)).comp x ((sm.differentiable (by simp)) x).hasDerivAt
    have e : F ∘ φ = G := funext hφ
    rw [e] at h1
    exact h1.unique (dG x)
  refine ⟨φ, sm, fun x => ?_, fun x hx => ?_, funext der⟩
  · have : 0 < ρ (φ x) * deriv φ x := by rw [der]; exact hσ.2 x
    exact pos_of_mul_pos_right this (hρ.2 _).le
  · apply mF.injective
    rw [hφ x]
    rcases le_total x L with h1 | h1
    · exact (low x h1).symm
    rcases le_total R x with h2 | h2
    · exact (high x h2).symm
    exact absurd ⟨h1, h2⟩ hx

variable {a : (ℝ → ℝ) → (ℝ → ℝ) → ℝ}

lemma zero_of_vol (ha : IsAnomaly a) {ρ σ : ℝ → ℝ} {l r : ℝ} (hρ : Metric ρ) (hσ : Metric σ)
    (h : AgreeOff l r ρ σ) (h0 : ∫ x, (ρ x - σ x) = 0) : a ρ σ = 0 := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_diffeo hρ hσ h h0
  have := ha.diffeo ρ φ _ _ hρ h1 h2 h3
  rwa [h4] at this

noncomputable def bump : ContDiffBump (1/2 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩

noncomputable def β (M : ℝ) : ℝ → ℝ := fun x => bump.normed volume (x - M)

lemma β_smooth (M : ℝ) : ContDiff ℝ ∞ (β M) :=
  (bump.contDiff_normed (n := ⊤)).comp (contDiff_id.sub contDiff_const)

lemma β_nonneg (M x : ℝ) : 0 ≤ β M x := bump.nonneg_normed _

lemma β_off (M : ℝ) : AgreeOff M (M + 1) (β M) 0 := by
  intro x hx
  have : x - M ∉ Function.support (bump.normed volume) := by
    rw [bump.support_normed_eq]
    intro hc
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hc
    have e : bump.rOut = 1/2 := rfl
    rw [e] at hc
    exact hx ⟨by linarith [hc.1], by linarith [hc.2]⟩
  simpa [β] using this

lemma β_int (M : ℝ) : ∫ x, β M x = 1 := by
  unfold β
  rw [integral_sub_right_eq_self (fun x => bump.normed volume x) M, bump.integral_normed]

lemma β_integrable (M : ℝ) : Integrable (β M) := by
  have := int_diff (β_smooth M).continuous continuous_zero (β_off M)
  simpa using this

lemma metric_add {ρ τ : ℝ → ℝ} (hρ : Metric ρ) (hτ : ContDiff ℝ ∞ τ) (h0 : ∀ x, 0 ≤ τ x)
    {s : ℝ} (hs : 0 ≤ s) : Metric (fun x => ρ x + s * τ x) :=
  ⟨hρ.1.add (contDiff_const.mul hτ), fun x => by
    have := mul_nonneg hs (h0 x); have := hρ.2 x; linarith⟩

lemma one_metric : Metric (fun _ => (1:ℝ)) := ⟨contDiff_const, fun _ => one_pos⟩

noncomputable def pert (ρ : ℝ → ℝ) (s M : ℝ) : ℝ → ℝ := fun x => ρ x + s * β M x

lemma pert_metric {ρ : ℝ → ℝ} (hρ : Metric ρ) {s : ℝ} (hs : 0 ≤ s) (M : ℝ) :
    Metric (pert ρ s M) := metric_add hρ (β_smooth M) (β_nonneg M) hs

lemma pert_off {ρ : ℝ → ℝ} {s M l r : ℝ} (hl : l ≤ M) (hr : M + 1 ≤ r) :
    AgreeOff l r (pert ρ s M) ρ := by
  intro x hx
  have : β M x = 0 := β_off M x (fun hc => hx ⟨hl.trans hc.1, hc.2.trans hr⟩)
  simp [pert, this]

lemma ag_symm {l r : ℝ} {ρ σ : ℝ → ℝ} (h : AgreeOff l r ρ σ) : AgreeOff l r σ ρ :=
  fun x hx => (h x hx).symm

lemma ag_trans {l r : ℝ} {ρ σ τ : ℝ → ℝ} (h : AgreeOff l r ρ σ) (h' : AgreeOff l r σ τ) :
    AgreeOff l r ρ τ := fun x hx => (h x hx).trans (h' x hx)

lemma ag_mono {l r L R : ℝ} {ρ σ : ℝ → ℝ} (h : AgreeOff l r ρ σ) (hl : L ≤ l)
    (hr : r ≤ R) : AgreeOff L R ρ σ :=
  fun x hx => h x (fun hc => hx ⟨hl.trans hc.1, hc.2.trans hr⟩)

lemma self_zero (ha : IsAnomaly a) {ρ : ℝ → ℝ} (hρ : Metric ρ) : a ρ ρ = 0 := by
  have := ha.cocycle ρ ρ ρ 0 0 hρ hρ hρ (fun _ _ => rfl) (fun _ _ => rfl)
  linarith

lemma anti (ha : IsAnomaly a) {ρ σ : ℝ → ℝ} {l r : ℝ} (hρ : Metric ρ) (hσ : Metric σ)
    (h : AgreeOff l r ρ σ) : a σ ρ = - a ρ σ := by
  have := ha.cocycle ρ σ ρ l r hρ hσ hρ h (ag_symm h)
  rw [self_zero ha hρ] at this; linarith

lemma eq_of_vol (ha : IsAnomaly a) {ρ σ τ : ℝ → ℝ} {l r : ℝ} (hρ : Metric ρ) (hσ : Metric σ)
    (hτ : Metric τ) (h1 : AgreeOff l r ρ τ) (h2 : AgreeOff l r σ τ)
    (h0 : ∫ x, (ρ x - τ x) = ∫ x, (σ x - τ x)) : a ρ τ = a σ τ := by
  have h12 : AgreeOff l r ρ σ := ag_trans h1 (ag_symm h2)
  have z : ∫ x, (ρ x - σ x) = 0 := by
    have e : (fun x => ρ x - σ x) = fun x => (ρ x - τ x) - (σ x - τ x) := by
      funext x; ring
    rw [e, integral_sub (int_diff hρ.1.continuous hτ.1.continuous h1)
      (int_diff hσ.1.continuous hτ.1.continuous h2), h0, sub_self]
  have := ha.cocycle ρ σ τ l r hρ hσ hτ h12 h2
  rw [zero_of_vol ha hρ hσ h12 z] at this
  linarith

lemma vol_pert (ρ : ℝ → ℝ) (s M : ℝ) : ∫ x, (pert ρ s M x - ρ x) = s := by
  have e : (fun x => pert ρ s M x - ρ x) = fun x => s * β M x := by
    funext x; simp [pert]
  rw [e, integral_const_mul, β_int, mul_one]

/-- anomaly of adding a bump of volume s to the flat metric -/
noncomputable def h (a : (ℝ → ℝ) → (ℝ → ℝ) → ℝ) (s : ℝ) : ℝ :=
  a (pert (fun _ => 1) s 0) (fun _ => 1)

/-- locality: a bump placed where ρ is flat has the flat anomaly -/
lemma local_flat (ha : IsAnomaly a) {ρ : ℝ → ℝ} (hρ : Metric ρ) {s M : ℝ} (hs : 0 ≤ s)
    (flat : ∀ x ∈ Set.Ioo (M - 1) (M + 2), ρ x = 1) :
    a (pert ρ s M) ρ = a (pert (fun _ => 1) s M) (fun _ => 1) := by
  apply ha.locality _ _ _ _ M (M+1) (pert_metric hρ hs M) hρ (pert_metric one_metric hs M)
    one_metric (pert_off le_rfl le_rfl) (pert_off le_rfl le_rfl)
  intro x hx
  have e := flat x ⟨hx.1, by have := hx.2; linarith⟩
  exact ⟨by simp [pert, e], e⟩

lemma shift (ha : IsAnomaly a) {s : ℝ} (hs : 0 ≤ s) (M : ℝ) :
    a (pert (fun _ => 1) s M) (fun _ => 1) = h a s := by
  have o1 : AgreeOff (min M 0) (max M 0 + 1) (pert (fun _ => 1) s M) (fun _ => (1:ℝ)) :=
    pert_off (min_le_left _ _) (by have := le_max_left M 0; linarith)
  have o2 : AgreeOff (min M 0) (max M 0 + 1) (pert (fun _ => 1) s 0) (fun _ => (1:ℝ)) :=
    pert_off (min_le_right _ _) (by have := le_max_right M 0; linarith)
  exact eq_of_vol ha (pert_metric one_metric hs M) (pert_metric one_metric hs 0) one_metric
    o1 o2 (by rw [vol_pert (fun _ => (1:ℝ)) s M, vol_pert (fun _ => (1:ℝ)) s 0])

lemma h_add (ha : IsAnomaly a) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    h a (s + t) = h a s + h a t := by
  set ρ := pert (fun _ => (1:ℝ)) s 0 with hρd
  have hρ : Metric ρ := pert_metric one_metric hs 0
  set σ := pert ρ t 3 with hσd
  have hσ : Metric σ := pert_metric hρ ht 3
  have o1 : AgreeOff 0 4 ρ (fun _ => (1:ℝ)) := pert_off le_rfl (by norm_num)
  have o2 : AgreeOff 0 4 σ ρ := pert_off (by norm_num) (by norm_num)
  have o3 : AgreeOff 0 4 (pert (fun _ => 1) (s+t) 0) (fun _ => (1:ℝ)) :=
    pert_off le_rfl (by norm_num)
  have c := ha.cocycle σ ρ (fun _ => 1) 0 4 hσ hρ one_metric o2 o1
  have flat : ∀ x ∈ Set.Ioo ((3:ℝ) - 1) (3 + 2), ρ x = 1 := by
    intro x hx
    have : β 0 x = 0 := β_off 0 x (fun hc => by
      have := hc.2; have := hx.1; linarith)
    simp [hρd, pert, this]
  rw [local_flat ha hρ ht flat, shift ha ht 3] at c
  have v : ∫ x, (σ x - 1) = s + t := by
    have e : (fun x => σ x - 1) = fun x => s * β 0 x + t * β 3 x := by
      funext x; simp only [hσd, hρd, pert]; ring
    rw [e, integral_add ((β_integrable 0).const_mul s) ((β_integrable 3).const_mul t),
      integral_const_mul, integral_const_mul, β_int, β_int]; ring
  have e : a σ (fun _ => 1) = h a (s+t) :=
    eq_of_vol ha hσ (pert_metric one_metric (add_nonneg hs ht) 0) one_metric
      (ag_trans o2 o1) o3 (by rw [v, vol_pert (fun _ => (1:ℝ)) (s+t) 0])
  rw [e] at c
  have e2 : a ρ (fun _ => 1) = h a s := rfl
  rw [e2] at c; linarith

lemma h_linear (ha : IsAnomaly a) : ∀ s, 0 ≤ s → h a s = s * h a 1 := by
  have hc : ContinuousOn (h a) (Set.Ici 0) :=
    ha.continuity (fun _ => 1) (β 0) 0 (0+1) one_metric (β_smooth 0) (β_nonneg 0) (β_off 0)
  have h0 : h a 0 = 0 := by
    have := h_add ha le_rfl le_rfl
    rw [add_zero] at this; linarith
  let g : ℝ → ℝ := fun t => h a (max t 0) - h a (max (-t) 0)
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x - y) = h a x - h a y := by
    intro x y hx hy
    rcases le_total y x with c | c
    · have e1 : max (x - y) 0 = x - y := max_eq_left (by linarith)
      have e2 : max (-(x - y)) 0 = 0 := max_eq_right (by linarith)
      have := h_add ha (sub_nonneg.2 c) hy
      rw [sub_add_cancel] at this
      simp only [g, e1, e2, h0]; linarith
    · have e1 : max (x - y) 0 = 0 := max_eq_right (by linarith)
      have e2 : max (-(x - y)) 0 = y - x := by rw [neg_sub]; exact max_eq_left (by linarith)
      have := h_add ha (sub_nonneg.2 c) hx
      rw [sub_add_cancel] at this
      simp only [g, e1, e2, h0]; linarith
  have decomp : ∀ t : ℝ, max t 0 - max (-t) 0 = t := by
    intro t
    rcases le_total 0 t with c | c
    · rw [max_eq_left c, max_eq_right (by linarith)]; ring
    · rw [max_eq_right c, max_eq_left (by linarith)]; ring
  have gadd : ∀ x y, g (x + y) = g x + g y := by
    intro x y
    have p : ∀ t : ℝ, 0 ≤ max t 0 := fun t => le_max_right _ _
    have e : x + y = (max x 0 + max y 0) - (max (-x) 0 + max (-y) 0) := by
      linarith [decomp x, decomp y]
    rw [e, key _ _ (add_nonneg (p _) (p _)) (add_nonneg (p _) (p _)),
      h_add ha (p _) (p _), h_add ha (p _) (p _)]
    simp only [g]; ring
  have gc : Continuous g := by
    apply Continuous.sub
    · exact hc.comp_continuous (continuous_id.max continuous_const) (fun _ => Set.mem_Ici.2 (le_max_right _ _))
    · exact hc.comp_continuous (continuous_neg.max continuous_const) (fun _ => Set.mem_Ici.2 (le_max_right _ _))
  intro s hs
  let G : ℝ →+ ℝ := AddMonoidHom.mk' g gadd
  have := (G.toRealLinearMap gc).map_smul s 1
  have e1 : ∀ t, 0 ≤ t → g t = h a t := by
    intro t ht
    simp only [g, max_eq_left ht, max_eq_right (neg_nonpos.2 ht), h0, sub_zero]
  have this : g (s • 1) = s • g 1 := this
  simpa [e1 s hs, e1 1 zero_le_one] using this

lemma flat_formula (ha : IsAnomaly a) {ρ : ℝ → ℝ} {l r : ℝ} (hρ : Metric ρ)
    (o : AgreeOff l r ρ (fun _ => 1)) :
    a ρ (fun _ => 1) = h a 1 * ∫ x, (ρ x - 1) := by
  set V := ∫ x, (ρ x - 1) with hV
  rcases le_total 0 V with c | c
  · have o1 : AgreeOff (min l 0) (max r 1) ρ (fun _ => (1:ℝ)) :=
      ag_mono o (min_le_left _ _) (le_max_left _ _)
    have o2 : AgreeOff (min l 0) (max r 1) (pert (fun _ => 1) V 0) (fun _ => (1:ℝ)) :=
      pert_off (min_le_right _ _) (by rw [zero_add]; exact le_max_right _ _)
    have : a ρ (fun _ => 1) = h a V :=
      eq_of_vol ha hρ (pert_metric one_metric c 0) one_metric o1 o2
        (by rw [vol_pert (fun _ => (1:ℝ)) V 0])
    rw [this, h_linear ha V c, mul_comm]
  · set M := max l r + 2 with hM
    set W := -V with hW
    have hW0 : 0 ≤ W := by linarith
    have flat : ∀ x ∈ Set.Ioo (M - 1) (M + 2), ρ x = 1 := by
      intro x hx
      apply o
      intro hc
      have := hc.2; have := hx.1; have := le_max_right l r; linarith
    set σ := pert ρ W M with hσd
    have hσ : Metric σ := pert_metric hρ hW0 M
    have o1 : AgreeOff (min l M) (max r (M+1)) ρ (fun _ => (1:ℝ)) :=
      ag_mono o (min_le_left _ _) (le_max_left _ _)
    have o2 : AgreeOff (min l M) (max r (M+1)) σ ρ :=
      pert_off (min_le_right _ _) (le_max_right _ _)
    have z : a σ (fun _ => 1) = 0 := by
      apply zero_of_vol ha hσ one_metric (ag_trans o2 o1)
      have e : (fun x => σ x - 1) = fun x => (ρ x - 1) + W * β M x := by
        funext x; simp only [hσd, pert]; ring
      rw [e, integral_add (int_diff hρ.1.continuous continuous_const o)
        ((β_integrable M).const_mul W), integral_const_mul, β_int, ← hV, hW]; ring
    have cc := ha.cocycle σ ρ (fun _ => 1) _ _ hσ hρ one_metric o2 o1
    rw [z, local_flat ha hρ hW0 flat, shift ha hW0, h_linear ha W hW0] at cc
    have : a ρ (fun _ => 1) = -(W * h a 1) := by linarith
    rw [this, hW]; ring

lemma classify (ha : IsAnomaly a) {ρ σ : ℝ → ℝ} {l r : ℝ} (hρ : Metric ρ) (hσ : Metric σ)
    (o : AgreeOff l r ρ σ) : a ρ σ = h a 1 * ∫ x, (ρ x - σ x) := by
  set L := min l r with hL
  set R := max l r with hR
  have o' : AgreeOff L R ρ σ := ag_mono o (min_le_left _ _) (le_max_right _ _)
  have hLR : L ≤ R := min_le_max
  let χ : ContDiffBump ((L+R)/2) :=
    ⟨(R-L)/2 + 2, (R-L)/2 + 3, by linarith, by linarith⟩
  let cut : (ℝ → ℝ) → ℝ → ℝ := fun τ x => χ x * τ x + (1 - χ x)
  have m : ∀ τ, Metric τ → Metric (cut τ) := by
    intro τ hτ
    refine ⟨(χ.contDiff.mul hτ.1).add (contDiff_const.sub χ.contDiff), fun x => ?_⟩
    have h0 : 0 ≤ χ x := χ.nonneg
    have h1 : χ x ≤ 1 := χ.le_one
    have h2 := hτ.2 x
    rcases eq_or_lt_of_le h1 with e | e
    · simp only [cut, e]; linarith
    · have := mul_nonneg h0 h2.le
      simp only [cut]; linarith
  have inner : ∀ x ∈ Set.Icc (L-2) (R+2), χ x = 1 := by
    intro x hx
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -((R-L)/2+2) ≤ _ ∧ _ ≤ (R-L)/2+2
    constructor <;> linarith [hx.1, hx.2]
  have outer : ∀ τ, AgreeOff (L-3) (R+3) (cut τ) (fun _ => 1) := by
    intro τ x hx
    have : χ x = 0 := by
      apply χ.zero_of_le_dist
      change (R-L)/2+3 ≤ _
      rw [Real.dist_eq]
      rcases not_and_or.1 hx with c | c
      · rw [abs_sub_comm]
        exact le_trans (by linarith [not_le.1 c]) (le_abs_self _)
      · exact le_trans (by linarith [not_le.1 c]) (le_abs_self _)
    simp [cut, this]
  have oc : AgreeOff L R (cut ρ) (cut σ) := fun x hx => by simp only [cut, o' x hx]
  have loc : a ρ σ = a (cut ρ) (cut σ) := by
    apply ha.locality _ _ _ _ L R hρ hσ (m ρ hρ) (m σ hσ) o' oc
    intro x hx
    have := inner x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp [cut, this]
  have oρ := outer ρ
  have oσ := outer σ
  have cc := ha.cocycle (cut ρ) (cut σ) (fun _ => 1) (L-3) (R+3) (m ρ hρ) (m σ hσ) one_metric
    (ag_trans oρ (ag_symm oσ)) oσ
  rw [flat_formula ha (m ρ hρ) oρ, flat_formula ha (m σ hσ) oσ] at cc
  have v : ∫ x, (ρ x - σ x) = (∫ x, (cut ρ x - 1)) - ∫ x, (cut σ x - 1) := by
    rw [← integral_sub (int_diff (m ρ hρ).1.continuous continuous_const oρ)
      (int_diff (m σ hσ).1.continuous continuous_const oσ)]
    congr 1
    funext x
    by_cases hx : x ∈ Set.Icc L R
    · have := inner x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp [cut, this]
    · rw [o' x hx, oc x hx]; ring
  rw [loc, v, mul_sub]; linarith

lemma vol_pull {ρ φ : ℝ → ℝ} {l r : ℝ} (hρ : Metric ρ) (hφ : ContDiff ℝ ∞ φ)
    (o : AgreeOff l r φ id) : ∫ x, (ρ x - pull φ ρ x) = 0 := by
  set L := min l r - 1 with hL
  set R := max l r + 1 with hR
  have hLl : L < l := by have := min_le_left l r; linarith
  have hrR : r < R := by have := le_max_right l r; linarith
  have hLR : L ≤ R := by have := min_le_max (a := l) (b := r); linarith
  have hcφ : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hcp : Continuous (pull φ ρ) := (hρ.1.continuous.comp hφ.continuous).mul hcφ
  have off : ∀ x, x ∉ Set.Icc l r → ρ x - pull φ ρ x = 0 := by
    intro x hx
    have ev : φ =ᶠ[𝓝 x] id := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy using o y hy
    have d : deriv φ x = 1 := by rw [ev.deriv_eq, deriv_id]
    simp [pull, d, o x hx]
  rw [int_eq_interval off hLl hrR.le hLR, intervalIntegral.integral_sub
    (hρ.1.continuous.intervalIntegrable _ _) (hcp.intervalIntegrable _ _)]
  have cv : ∫ x in L..R, pull φ ρ x = ∫ x in φ L..φ R, ρ x :=
    intervalIntegral.integral_comp_mul_deriv (g := ρ)
      (fun x _ => ((hφ.differentiable (by simp)) x).hasDerivAt) hcφ.continuousOn hρ.1.continuous
  have e1 : φ L = L := o L (fun c => by have := c.1; linarith)
  have e2 : φ R = R := o R (fun c => by have := c.2; linarith)
  rw [cv, e1, e2, sub_self]

lemma model (c : ℝ) : IsAnomaly (fun ρ σ => c * ∫ x, (ρ x - σ x)) := by
  constructor
  · intro ρ₁ ρ₂ ρ₃ l r h1 h2 h3 o1 o2
    have e : (fun x => ρ₁ x - ρ₃ x) = fun x => (ρ₁ x - ρ₂ x) + (ρ₂ x - ρ₃ x) := by
      funext x; ring
    rw [e, integral_add (int_diff h1.1.continuous h2.1.continuous o1)
      (int_diff h2.1.continuous h3.1.continuous o2)]; ring
  · intro ρ φ l r hρ hφ _ o
    rw [vol_pull hρ hφ o, mul_zero]
  · intro ρ₁ ρ₂ σ₁ σ₂ l r _ _ _ _ o1 o2 eq
    congr 2
    funext x
    by_cases hx : x ∈ Set.Icc l r
    · have := eq x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [this.1, this.2]
    · rw [o1 x hx, o2 x hx, sub_self, sub_self]
  · intro ρ τ l r _ _ _ _
    have e : (fun s : ℝ => c * ∫ x, (ρ x + s * τ x - ρ x)) = fun s => c * (s * ∫ x, τ x) := by
      funext s
      rw [← integral_const_mul s]
      congr 2; funext x; ring
    rw [e]
    exact (continuous_const.mul (continuous_id.mul continuous_const)).continuousOn

end P495219

theorem OMA.solution : type_of% @OMA.S_mo_495219.main := by
  refine ⟨fun a ha => ⟨P495219.h a 1, fun ρ σ l r hρ hσ o => ?_⟩, P495219.model⟩
  exact P495219.classify ha hρ hσ o
