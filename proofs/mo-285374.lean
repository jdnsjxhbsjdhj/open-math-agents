import OMAStatements.S_mo_285374

open OMA.S_mo_285374 Set TopologicalSpace MeasureTheory Filter
open scoped Distributions Manifold ContDiff Topology
noncomputable section
namespace Counter

def d (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

lemma dec : StrictAnti d := by
  intro i j h
  unfold d
  rw [← one_div, ← one_div]
  exact one_div_lt_one_div_of_lt (by positivity) (by gcongr)

def I (n : ℕ) := Ioo (d (n+1)) (d n)
def U : Opens ℝ := ⟨⋃ n, I n, isOpen_iUnion fun _ => isOpen_Ioo⟩
def K : Compacts ℝ := ⟨Icc 0 1, isCompact_Icc⟩
abbrev D := ContDiffMapSupportedIn ℝ ℝ ⊤ K

lemma small (n : ℕ) (s : Set D) (hs : s ∈ 𝓝 0) :
    ∃ f : D, f ∈ s ∧ tsupport f ⊆ I n ∧ (∫ x, f x) ≠ 0 := by
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr (dec (Nat.lt_succ_self n))
  obtain ⟨g,hg,hc,hd,hr,he⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (isOpen_Ioo.mem_nhds hx)
  have hi : 0 < ∫ y, g y :=
    hd.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc
      (fun y => (hr (mem_range_self y)).1) (by rw [he]; norm_num)
  let f : D := ⟨g, hd, by
    intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have H := hg h
    exact hy ⟨le_trans (by unfold d; positivity) H.1.le,
      H.2.le.trans ((dec.antitone (Nat.zero_le n)).trans (by simp [d]))⟩⟩
  have ht : Tendsto (fun r : ℝ => r • f) (𝓝[>] 0) (𝓝 0) := by
    have H : Continuous (fun r : ℝ => r • f) := by fun_prop
    simpa using (H.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨r,h1,h2⟩ := ((ht.eventually hs).and self_mem_nhdsWithin).exists
  refine ⟨r • f, h1, ?_, ?_⟩
  · apply Subset.trans _ hg
    apply closure_mono
    intro y hy
    change r * g y ≠ 0 at hy
    exact right_ne_zero_of_mul hy
  · change (∫ y, r * g y) ≠ 0
    rw [integral_const_mul]
    exact mul_ne_zero (ne_of_gt h2) hi.ne'

lemma seqSmall : ∃ f : ℕ → D, Tendsto f atTop (𝓝 0) ∧
    ∀ n, tsupport (f n) ⊆ I n ∧ (∫ x, f n x) ≠ 0 := by
  letI : FirstCountableTopology D :=
    (ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ K).firstCountableTopology
  obtain ⟨s,hs⟩ := (𝓝 (0 : D)).exists_antitone_basis
  choose f hf hg using fun n => small n (s n) (hs.mem n)
  exact ⟨f,hs.tendsto hf,hg⟩

lemma weights (a : ℕ → ℝ) : ∃ w : ℝ → ℝ, ∀ n, ∀ x ∈ I n, w x = a n := by
  classical
  refine ⟨fun x => if h : ∃ n, x ∈ I n then a h.choose else 0, ?_⟩
  intro n x hx
  have h : ∃ m, x ∈ I m := ⟨n,hx⟩
  dsimp only
  rw [dif_pos h]
  congr 1
  have H := h.choose_spec
  rcases lt_trichotomy h.choose n with hl|hl|hl
  · exact False.elim ((not_lt_of_ge (dec.antitone hl)) (H.1.trans hx.2))
  · exact hl
  · exact False.elim ((not_lt_of_ge (dec.antitone hl)) (hx.1.trans H.2))

lemma chart (x : ℝ) (V : Opens ℝ) : chartOpen (E := ℝ) x V = V := by
  ext
  simp [chartOpen, chartAt_self_eq]

variable {w : ℝ → ℝ}

def Local (w : ℝ → ℝ) := ∀ x ∈ U, ∀ᶠ y in 𝓝 x, w y = w x

def B (w : ℝ → ℝ) (V : Opens ℝ) : OMA.S_mo_285374.Dist V :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℝ ℝ) volume w

lemma pair (hw : Local w) {V : Opens ℝ} (hV : V = U) (f : Test V) :
    B w V f = ∫ x, f x * w x := by
  subst V
  have hc : ContinuousOn w U := by
    intro x hx
    exact (continuousAt_const.congr (EventuallyEq.symm
      (show w =ᶠ[𝓝 x] fun _ => w x from hw x hx))).continuousWithinAt
  exact TestFunction.integralAgainstBilinCLM_eq_integral
    (hc.locallyIntegrableOn U.isOpen.measurableSet)

lemma near (hw : Local w) (f : Test U) (x : ℝ) :
    (fun y => f y * w y) =ᶠ[𝓝 x] fun y => f y * w x := by
  by_cases hx : x ∈ U
  · filter_upwards [hw x hx] with y hy using congrArg (f y * ·) hy
  · filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds
      (show x ∈ (tsupport f)ᶜ from fun h => hx (f.tsupport_subset h))] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

lemma vanish (hw : Local w) (f : Test U) (v : ℝ) :
    B w U (TestFunction.lineDerivCLM ℝ v f : Test U) = 0 := by
  let g : Test U := TestFunction.lineDerivCLM ℝ v f
  rw [pair hw rfl]
  have hi : Integrable (fun x => g x * w x) := by
    have hc : Continuous (fun x => g x * w x) := by
      rw [continuous_iff_continuousAt]
      intro x
      exact (g.contDiff.continuous.continuousAt.mul continuousAt_const).congr (near hw g x).symm
    exact hc.integrable_of_hasCompactSupport (g.hasCompactSupport.mul_right (f' := w))
  have hd : ∀ x, HasDerivAt (fun y => v * (f y * w y)) (g x * w x) x := by
    intro x
    have H := (f.contDiff.differentiable (by simp) x)
    have h := (H.hasDerivAt.mul_const (w x)).const_mul v
    have he : g x * w x = v * (deriv f x * w x) := by
      simp [g, TestFunction.lineDerivCLM_apply, H.lineDeriv_eq_fderiv,
        fderiv_eq_smul_deriv, mul_assoc]
    rw [he]
    exact h.congr_of_eventuallyEq ((near hw f x).fun_comp (v * ·))
  have ht : Tendsto (fun y => v * (f y * w y)) (cocompact ℝ) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [f.hasCompactSupport.compl_mem_cocompact] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]
  exact (integral_of_hasDerivAt_of_tendsto hd hi (ht.mono_left atBot_le_cocompact)
    (ht.mono_left atTop_le_cocompact)).trans (sub_zero _)

def form (w : ℝ → ℝ) : Forms (E := ℝ) U 0 :=
  fun _ => AlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (B w _)

lemma compat (w : ℝ → ℝ) : Compatible (form w) := by
  intro x y v f _ ψ h
  have he (J) : ψ J = f := by
    ext t
    rw [h]
    simp [changeChart, chartAt_self_eq]
    rfl
  simp [form, he]
  rfl

lemma diff (hw : Local w) (x : ℝ) (v : Fin 1 → ℝ)
    (f : Test (chartOpen (E := ℝ) x U)) : differential (form w) x v f = 0 := by
  simp [differential, form, Distribution.lineDerivCLM_apply]
  revert f
  rw [chart]
  exact fun f => vanish hw f _

lemma extension (H : Comparison (E := ℝ) U 0) (hw : Local w) :
    ∃ c : Forms (E := ℝ) (⊤ : Opens ℝ) 0, Restricts c (form w) := by
  obtain ⟨z,c,r,_,_,_,_,_,_,hc,hr⟩ :=
    H.1 0 (form w) (by intro x y v f _ ψ _; simp) (compat w)
      (by intro x v; simp [differential]) (by
        intro x v f g _
        rw [diff hw]
        simp)
  change r - form w = 0 at hr
  rw [sub_eq_zero.mp hr] at hc
  exact ⟨c,hc⟩

end Counter
open Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_285374.main) := by
  intro H
  obtain ⟨f,hf,hg⟩ := seqSmall
  obtain ⟨w,hw⟩ := weights (fun n => (∫ x, f n x)⁻¹)
  have hl : Local w := by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, I n from hx)
    filter_upwards [isOpen_Ioo.mem_nhds hn] with y hy
    exact (hw n y hy).trans (hw n x hn).symm
  obtain ⟨c,hc⟩ := extension (H ℝ ℝ U 0) hl
  let V := chartOpen (E := ℝ) (0 : ℝ) (⊤ : Opens ℝ)
  have hK : (K : Set ℝ) ⊆ V := by simp [V, chart]
  let L : D →L[ℝ] Test V := TestFunction.ofSupportedInCLM ℝ hK
  let v : Fin 0 → ℝ := 0
  have ht : Tendsto (fun n => c 0 v (L (f n))) atTop (𝓝 0) := by
    let T : D →L[ℝ] ℝ := (c 0 v).comp L
    have h := (T.continuous.tendsto 0).comp hf
    rw [map_zero T] at h
    exact h
  have he (n : ℕ) : c 0 v (L (f n)) = 1 := by
    let g : Test (chartOpen (E := ℝ) (0 : ℝ) U) :=
      ⟨L (f n), (L (f n)).contDiff, (L (f n)).hasCompactSupport, by
        rw [chart]
        exact (hg n).1.trans (subset_iUnion I n)⟩
    rw [hc 0 v g _ rfl]
    change B w _ g = 1
    rw [pair hl (chart _ _)]
    calc
      _ = ∫ x, f n x * (∫ y, f n y)⁻¹ := by
        apply integral_congr_ae
        filter_upwards with x
        change f n x * w x = _
        by_cases hx : x ∈ tsupport (f n)
        · rw [hw n x ((hg n).1 hx)]
        · simp [image_eq_zero_of_notMem_tsupport hx]
      _ = 1 := by rw [integral_mul_const, mul_inv_cancel₀ (hg n).2]
  simp_rw [he] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
