import OMAStatements.S_mo_426628

open OMA.S_mo_426628
open scoped Manifold ENNReal Topology
open MeasureTheory Metric Filter Set

namespace OMA.P426628

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 1 X] (m : Met E X)

/-! ### Lengths in a chart -/

theorem len_zero (x : X) : m.len ⟨x, (0 : TangentSpace 𝓘(ℂ, E) x)⟩ = 0 := by
  have h := m.smul x 0 0
  rwa [zero_smul, norm_zero, zero_mul] at h

theorem len_nonneg (x : X) (v : TangentSpace 𝓘(ℂ, E) x) : 0 ≤ m.len ⟨x, v⟩ := by
  by_cases h : v = 0
  · rw [h, len_zero]
  · exact (m.pos x v h).le

/-- The derivative of the chart at `p`. -/
noncomputable def dc (p x : X) : TangentSpace 𝓘(ℂ, E) x →L[ℂ] E := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) p) x

theorem tri (p x : X) (hx : x ∈ (chartAt E p).source) (v : TangentSpace 𝓘(ℂ, E) x) :
    trivializationAt E (TangentSpace 𝓘(ℂ, E) : X → Type _) p ⟨x, v⟩ = (x, dc p x v) := by
  refine Prod.ext rfl ?_
  unfold dc
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hx]
  exact (congrFun (Bundle.Trivialization.coe_linearMapAt_of_mem (R := ℂ)
    (trivializationAt E (TangentSpace 𝓘(ℂ, E) : X → Type _) p) hx) v).symm

/-- The length in the coordinates of the chart at `p`. -/
noncomputable def Psi (p : X) (q : E × E) : ℝ :=
  m.len ((trivializationAt E (TangentSpace 𝓘(ℂ, E) : X → Type _) p).toOpenPartialHomeomorph.symm
    ((extChartAt 𝓘(ℂ, E) p).symm q.1, q.2))

theorem Psi_cont (p : X) : ContinuousOn (Psi m p) ((extChartAt 𝓘(ℂ, E) p).target ×ˢ univ) := by
  refine m.cont.comp_continuousOn ?_
  refine (trivializationAt E (TangentSpace 𝓘(ℂ, E) : X → Type _) p).toOpenPartialHomeomorph.continuousOn_symm.comp
    (((continuousOn_extChartAt_symm p).comp continuousOn_fst fun q hq => hq.1).prodMk continuousOn_snd) ?_
  intro q hq
  show _ ∈ (trivializationAt E (TangentSpace 𝓘(ℂ, E) : X → Type _) p).target
  rw [Bundle.Trivialization.target_eq]
  refine ⟨?_, trivial⟩
  have := (extChartAt 𝓘(ℂ, E) p).map_target hq.1
  rwa [extChartAt_source] at this

theorem len_eq (p x : X) (hx : x ∈ (chartAt E p).source) (v : TangentSpace 𝓘(ℂ, E) x) :
    m.len ⟨x, v⟩ = Psi m p (extChartAt 𝓘(ℂ, E) p x, dc p x v) := by
  unfold Psi
  have h1 : (extChartAt 𝓘(ℂ, E) p).symm (extChartAt 𝓘(ℂ, E) p x) = x :=
    (extChartAt 𝓘(ℂ, E) p).left_inv (by rwa [extChartAt_source])
  simp only [h1]
  rw [← tri p x hx v]
  congr 1
  refine ((trivializationAt E (TangentSpace 𝓘(ℂ, E) : X → Type _) p).toOpenPartialHomeomorph.left_inv ?_).symm
  exact (Bundle.Trivialization.mem_source _).2 hx

theorem Psi_pos (p : X) (y w : E) (hy : y ∈ (extChartAt 𝓘(ℂ, E) p).target) (hw : w ≠ 0) : 0 < Psi m p (y, w) := by
  have hx : (extChartAt 𝓘(ℂ, E) p).symm y ∈ (chartAt E p).source := by
    have := (extChartAt 𝓘(ℂ, E) p).map_target hy
    rwa [extChartAt_source] at this
  unfold Psi
  have ht : ((extChartAt 𝓘(ℂ, E) p).symm y, w) ∈
      (trivializationAt E (TangentSpace 𝓘(ℂ, E) : X → Type _) p).toOpenPartialHomeomorph.target := by
    show _ ∈ (trivializationAt E (TangentSpace 𝓘(ℂ, E) : X → Type _) p).target
    rw [Bundle.Trivialization.target_eq]
    exact ⟨hx, trivial⟩
  have hr := (trivializationAt E (TangentSpace 𝓘(ℂ, E) : X → Type _) p).toOpenPartialHomeomorph.right_inv ht
  have hs := (trivializationAt E (TangentSpace 𝓘(ℂ, E) : X → Type _) p).toOpenPartialHomeomorph.map_target ht
  generalize (trivializationAt E (TangentSpace 𝓘(ℂ, E) : X → Type _) p).toOpenPartialHomeomorph.symm
    ((extChartAt 𝓘(ℂ, E) p).symm y, w) = z at hr hs ⊢
  obtain ⟨x, v⟩ := z
  have hx' : x ∈ (chartAt E p).source := (Bundle.Trivialization.mem_source _).1 hs
  apply m.pos
  rintro rfl
  have h2 := (tri p x hx' 0).symm.trans hr
  have h3 := congrArg Prod.snd h2
  simp only [map_zero] at h3
  exact hw h3.symm

theorem lower [FiniteDimensional ℂ E] (p : X) (ρ : ℝ)
    (hρ : closedBall (extChartAt 𝓘(ℂ, E) p p) ρ ⊆ (extChartAt 𝓘(ℂ, E) p).target) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ (chartAt E p).source, extChartAt 𝓘(ℂ, E) p x ∈ closedBall (extChartAt 𝓘(ℂ, E) p p) ρ →
      ∀ v : TangentSpace 𝓘(ℂ, E) x, ‖dc p x v‖ ≤ K * m.len ⟨x, v⟩ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have unit : ∀ w : E, w ≠ 0 → ‖((‖w‖ : ℂ)⁻¹) • w‖ = 1 := by
    intro w hw
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  let S : Set (E × E) := closedBall (extChartAt 𝓘(ℂ, E) p p) ρ ×ˢ sphere 0 1
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  rcases S.eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, one_pos, fun x _ hx v => ?_⟩
    by_cases hw : dc p x v = 0
    · rw [hw, norm_zero, one_mul]; exact len_nonneg m x v
    · exfalso
      have : (extChartAt 𝓘(ℂ, E) p x, ((‖dc p x v‖ : ℂ)⁻¹) • dc p x v) ∈ S :=
        ⟨hx, by rw [mem_sphere_zero_iff_norm]; exact unit _ hw⟩
      rw [h0] at this
      exact this
  · obtain ⟨q, hq, hmin⟩ := hS.exists_isMinOn hne ((Psi_cont m p).mono fun q hq => ⟨hρ hq.1, trivial⟩)
    have hpos : 0 < Psi m p q := by
      refine Psi_pos m p q.1 q.2 (hρ hq.1) ?_
      intro h
      have h2 := hq.2
      rw [h, mem_sphere_zero_iff_norm, norm_zero] at h2
      exact zero_ne_one h2
    refine ⟨(Psi m p q)⁻¹, inv_pos.2 hpos, fun x hxs hx v => ?_⟩
    by_cases hw : dc p x v = 0
    · rw [hw, norm_zero]; exact mul_nonneg (inv_pos.2 hpos).le (len_nonneg m x v)
    · have h1 : Psi m p q ≤ Psi m p (extChartAt 𝓘(ℂ, E) p x, ((‖dc p x v‖ : ℂ)⁻¹) • dc p x v) :=
        hmin ⟨hx, by rw [mem_sphere_zero_iff_norm]; exact unit _ hw⟩
      rw [← map_smul, ← len_eq m p x hxs, m.smul, norm_inv, Complex.norm_real, norm_norm] at h1
      have h2 : 0 < ‖dc p x v‖ := norm_pos_iff.2 hw
      rw [inv_mul_eq_div, le_div_iff₀ hpos]
      rw [inv_mul_eq_div, le_div_iff₀ h2] at h1
      linarith

/-! ### Holomorphic maps in a chart -/

theorem chain (p : X) (f : ℂ → X) (z : ℂ) (hf : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f z)
    (hz : f z ∈ (chartAt E p).source) :
    HasDerivAt (extChartAt 𝓘(ℂ, E) p ∘ f) (dc p (f z) (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f z (1 : ℂ))) z := by
  have h1 := (mdifferentiableAt_extChartAt (I := 𝓘(ℂ, E)) hz).hasMFDerivAt.comp z hf.hasMFDerivAt
  let T : ℂ →L[ℂ] E := (dc p (f z)).comp (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f z)
  have h2 : HasFDerivAt (extChartAt 𝓘(ℂ, E) p ∘ f) T z := hasMFDerivAt_iff_hasFDerivAt.1 h1
  exact h2.hasDerivAt

theorem speed_eq (p : X) (f : ℂ → X) (z : ℂ) (hf : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f z)
    (hz : f z ∈ (chartAt E p).source) :
    speed m f z = Psi m p (extChartAt 𝓘(ℂ, E) p (f z), deriv (extChartAt 𝓘(ℂ, E) p ∘ f) z) := by
  rw [(chain p f z hf hz).deriv]
  exact len_eq m p _ hz _

theorem speed_nonneg (f : ℂ → X) (z : ℂ) : 0 ≤ speed m f z := len_nonneg m _ _

theorem at_of_on {f : ℂ → X} {O : Set ℂ} (hO : IsOpen O) (hf : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f O) {z : ℂ}
    (hz : z ∈ O) : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f z :=
  (hf z hz).mdifferentiableAt (hO.mem_nhds hz)

theorem speed_cont [CompleteSpace E] {f : ℂ → X} {O : Set ℂ} (hO : IsOpen O)
    (hf : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f O) : ContinuousOn (speed m f) O := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  set p := f z with hp
  let O' : Set ℂ := O ∩ f ⁻¹' (chartAt E p).source
  have hO' : IsOpen O' := hf.continuousOn.isOpen_inter_preimage hO (chartAt E p).open_source
  have hz' : z ∈ O' := ⟨hz, mem_chart_source E p⟩
  have hd : DifferentiableOn ℂ (extChartAt 𝓘(ℂ, E) p ∘ f) O' := fun w hw =>
    (chain p f w (at_of_on hO hf hw.1) hw.2).differentiableAt.differentiableWithinAt
  have c1 : ContinuousAt (extChartAt 𝓘(ℂ, E) p ∘ f) z := (hd.differentiableAt (hO'.mem_nhds hz')).continuousAt
  have c2 : ContinuousAt (deriv (extChartAt 𝓘(ℂ, E) p ∘ f)) z :=
    ((hd.deriv hO').differentiableAt (hO'.mem_nhds hz')).continuousAt
  have ht : (extChartAt 𝓘(ℂ, E) p).target ×ˢ (univ : Set E) ∈
      𝓝 ((extChartAt 𝓘(ℂ, E) p ∘ f) z, deriv (extChartAt 𝓘(ℂ, E) p ∘ f) z) :=
    prod_mem_nhds (extChartAt_target_mem_nhds p) univ_mem
  have c3 : ContinuousAt (Psi m p) ((extChartAt 𝓘(ℂ, E) p ∘ f) z, deriv (extChartAt 𝓘(ℂ, E) p ∘ f) z) :=
    (Psi_cont m p).continuousAt ht
  have c4 : ContinuousAt (fun w => Psi m p ((extChartAt 𝓘(ℂ, E) p ∘ f) w, deriv (extChartAt 𝓘(ℂ, E) p ∘ f) w)) z :=
    ContinuousAt.comp (f := fun w => ((extChartAt 𝓘(ℂ, E) p ∘ f) w, deriv (extChartAt 𝓘(ℂ, E) p ∘ f) w)) c3 (c1.prodMk c2)
  refine c4.congr ?_
  filter_upwards [hO'.mem_nhds hz'] with w hw
  exact (speed_eq m p f w (at_of_on hO hf hw.1) hw.2).symm

/-- The part of the chart at `p` over a ball. -/
def U (p : X) (ρ : ℝ) : Set X := (chartAt E p).source ∩ extChartAt 𝓘(ℂ, E) p ⁻¹' ball (extChartAt 𝓘(ℂ, E) p p) ρ

omit [IsManifold 𝓘(ℂ, E) 1 X] in
theorem U_open (p : X) (ρ : ℝ) : IsOpen (U (E := E) p ρ) := by
  have := (continuousOn_extChartAt (I := 𝓘(ℂ, E)) p).isOpen_inter_preimage (isOpen_extChartAt_source p)
    (isOpen_ball (x := extChartAt 𝓘(ℂ, E) p p) (ε := ρ))
  rwa [extChartAt_source] at this

omit [IsManifold 𝓘(ℂ, E) 1 X] in
theorem C_closed [FiniteDimensional ℂ E] [T2Space X] (p : X) (r : ℝ)
    (hr : closedBall (extChartAt 𝓘(ℂ, E) p p) r ⊆ (extChartAt 𝓘(ℂ, E) p).target) :
    IsClosed ((chartAt E p).source ∩ extChartAt 𝓘(ℂ, E) p ⁻¹' closedBall (extChartAt 𝓘(ℂ, E) p p) r) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have h : (chartAt E p).source ∩ extChartAt 𝓘(ℂ, E) p ⁻¹' closedBall (extChartAt 𝓘(ℂ, E) p p) r =
      (extChartAt 𝓘(ℂ, E) p).symm '' closedBall (extChartAt 𝓘(ℂ, E) p p) r := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨_, h2, (extChartAt 𝓘(ℂ, E) p).left_inv (by rwa [extChartAt_source])⟩
    · rintro ⟨y, hy, rfl⟩
      have h1 := (extChartAt 𝓘(ℂ, E) p).map_target (hr hy)
      rw [extChartAt_source] at h1
      refine ⟨h1, ?_⟩
      show extChartAt 𝓘(ℂ, E) p ((extChartAt 𝓘(ℂ, E) p).symm y) ∈ closedBall (extChartAt 𝓘(ℂ, E) p p) r
      rwa [(extChartAt 𝓘(ℂ, E) p).right_inv (hr hy)]
  rw [h]
  exact ((isCompact_closedBall _ _).image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hr)).isClosed

section est
variable {p : X} {ρ K : ℝ}
  (hK : ∀ x ∈ (chartAt E p).source, extChartAt 𝓘(ℂ, E) p x ∈ closedBall (extChartAt 𝓘(ℂ, E) p p) ρ →
      ∀ v : TangentSpace 𝓘(ℂ, E) x, ‖dc p x v‖ ≤ K * m.len ⟨x, v⟩) (hK0 : 0 < K)
include hK hK0

theorem lip {g : ℂ → X} {z0 : ℂ} {r : ℝ}
    (hg : ∀ z ∈ ball z0 r, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) g z) (hs : ∀ z ∈ ball z0 r, speed m g z ≤ 2)
    (hU : MapsTo g (ball z0 r) (U (E := E) p ρ)) (z w : ℂ) (hz : z ∈ ball z0 r) (hw : w ∈ ball z0 r) :
    ‖extChartAt 𝓘(ℂ, E) p (g w) - extChartAt 𝓘(ℂ, E) p (g z)‖ ≤ K * 2 * ‖w - z‖ := by
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := extChartAt 𝓘(ℂ, E) p ∘ g)
    (fun x hx => (chain p g x (hg x hx) (hU hx).1).hasDerivWithinAt) (fun x hx => ?_) (convex_ball z0 r) hz hw
  exact (hK _ (hU hx).1 (ball_subset_closedBall (hU hx).2) _).trans (mul_le_mul_of_nonneg_left (hs x hx) hK0.le)

/-- A map of bounded speed does not leave the chart at once. -/
theorem stay [FiniteDimensional ℂ E] [T2Space X] (hρ0 : 0 < ρ)
    (hρ : closedBall (extChartAt 𝓘(ℂ, E) p p) ρ ⊆ (extChartAt 𝓘(ℂ, E) p).target)
    {g : ℂ → X} {z0 : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ2 : K * 2 * δ ≤ ρ / 4)
    (hg : ∀ z ∈ ball z0 (2 * δ), MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) g z) (hs : ∀ z ∈ ball z0 (2 * δ), speed m g z ≤ 2)
    (h0 : g z0 ∈ U (E := E) p (ρ / 4)) :
    MapsTo g (ball z0 δ) ((chartAt E p).source ∩ extChartAt 𝓘(ℂ, E) p ⁻¹' closedBall (extChartAt 𝓘(ℂ, E) p p) (ρ / 2)) := by
  have sub : ∀ r ≤ δ, ball z0 r ⊆ ball z0 (2 * δ) := fun r hr => ball_subset_ball (by linarith)
  have step : ∀ r ≤ δ, MapsTo g (ball z0 r) (U (E := E) p ρ) → MapsTo g (ball z0 r)
      ((chartAt E p).source ∩ extChartAt 𝓘(ℂ, E) p ⁻¹' closedBall (extChartAt 𝓘(ℂ, E) p p) (ρ / 2)) := by
    intro r hr hU z hz
    refine ⟨(hU hz).1, ?_⟩
    have hrpos : 0 < r := pos_of_mem_ball hz
    have h1 := lip m hK hK0 (fun z hz => hg z (sub r hr hz)) (fun z hz => hs z (sub r hr hz)) hU z0 z
      (mem_ball_self hrpos) hz
    have h2 : ‖z - z0‖ < r := by rwa [mem_ball, dist_eq_norm] at hz
    have h3 : ‖extChartAt 𝓘(ℂ, E) p (g z0) - extChartAt 𝓘(ℂ, E) p p‖ < ρ / 4 := by
      have := h0.2
      rwa [mem_preimage, mem_ball, dist_eq_norm] at this
    rw [mem_preimage, mem_closedBall, dist_eq_norm]
    have h4 : K * 2 * ‖z - z0‖ ≤ K * 2 * δ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc _ = ‖(extChartAt 𝓘(ℂ, E) p (g z) - extChartAt 𝓘(ℂ, E) p (g z0)) +
          (extChartAt 𝓘(ℂ, E) p (g z0) - extChartAt 𝓘(ℂ, E) p p)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith
  have gc : ContinuousOn g (ball z0 (2 * δ)) := fun z hz => (hg z hz).continuousAt.continuousWithinAt
  let O : Set ℂ := ball z0 (2 * δ) ∩ g ⁻¹' U (E := E) p ρ
  have hO : IsOpen O := gc.isOpen_inter_preimage isOpen_ball (U_open p ρ)
  let T : Set ℝ := {r | r ≤ δ ∧ MapsTo g (ball z0 r) (U (E := E) p ρ)}
  have hTb : BddAbove T := ⟨δ, fun r hr => hr.1⟩
  have h0O : z0 ∈ O := ⟨mem_ball_self (by linarith), h0.1, ball_subset_ball (by linarith) h0.2⟩
  obtain ⟨r0, hr0, hr0O⟩ := Metric.isOpen_iff.1 hO z0 h0O
  have hT0 : min r0 δ ∈ T := ⟨min_le_right _ _, fun z hz => (hr0O (ball_subset_ball (min_le_left _ _) hz)).2⟩
  have hpos : 0 < sSup T := (lt_min hr0 hδ).trans_le (le_csSup hTb hT0)
  have hle : sSup T ≤ δ := csSup_le ⟨_, hT0⟩ fun r hr => hr.1
  have hmax : MapsTo g (ball z0 (sSup T)) (U (E := E) p ρ) := by
    intro z hz
    obtain ⟨r, hr, hzr⟩ := exists_lt_of_lt_csSup ⟨_, hT0⟩ (mem_ball.1 hz)
    exact hr.2 (mem_ball.2 hzr)
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq] at hmax
    exact step δ le_rfl hmax
  · exfalso
    have hcl : MapsTo g (closedBall z0 (sSup T))
        ((chartAt E p).source ∩ extChartAt 𝓘(ℂ, E) p ⁻¹' closedBall (extChartAt 𝓘(ℂ, E) p p) (ρ / 2)) := by
      have h1 := step _ hle hmax
      have hC := C_closed p (ρ / 2) ((closedBall_subset_closedBall (by linarith)).trans hρ)
      have h2 : ContinuousOn g (closure (ball z0 (sSup T))) := by
        rw [closure_ball z0 hpos.ne']
        exact gc.mono (closedBall_subset_ball (by linarith))
      have h3 := h1.closure_of_continuousOn h2
      rwa [hC.closure_eq, closure_ball z0 hpos.ne'] at h3
    have hsub : closedBall z0 (sSup T) ⊆ O := fun z hz =>
      ⟨closedBall_subset_ball (by linarith) hz, (hcl hz).1, closedBall_subset_ball (by linarith) (hcl hz).2⟩
    obtain ⟨ε, hε, hεO⟩ := (isCompact_closedBall z0 (sSup T)).exists_thickening_subset_open hO hsub
    rw [thickening_closedBall hε hpos.le] at hεO
    have h4 : min (ε + sSup T) δ ∈ T := ⟨min_le_right _ _, fun z hz => (hεO (ball_subset_ball (min_le_left _ _) hz)).2⟩
    have h5 := le_csSup hTb h4
    have h6 : sSup T < min (ε + sSup T) δ := lt_min (by linarith) hlt
    linarith

end est

/-! ### The limit -/

theorem loc_unif {l : Filter ℕ} [l.NeBot] {h : ℕ → ℂ → E} {H : ℂ → E} {z0 : ℂ} {δ L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ᶠ n in l, ∀ z ∈ ball z0 δ, ∀ w ∈ ball z0 δ, ‖h n w - h n z‖ ≤ L * ‖w - z‖)
    (ht : ∀ z ∈ ball z0 δ, Tendsto (fun n => h n z) l (𝓝 (H z))) : TendstoLocallyUniformlyOn h H l (ball z0 δ) := by
  have hH : ∀ z ∈ ball z0 δ, ∀ w ∈ ball z0 δ, ‖H w - H z‖ ≤ L * ‖w - z‖ := fun z hz w hw =>
    le_of_tendsto ((ht w hw).sub (ht z hz)).norm (hl.mono fun n hn => hn z hz w hw)
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  refine ⟨ball z (ε / (3 * (L + 1))) ∩ ball z0 δ, ?_, ?_⟩
  · exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z (by positivity))) self_mem_nhdsWithin
  · have h1 := (Metric.tendsto_nhds.1 (ht z hz)) (ε / 3) (by positivity)
    filter_upwards [hl, h1] with n hn hnz w hw
    have hwz : ‖w - z‖ < ε / (3 * (L + 1)) := by have := hw.1; rwa [mem_ball, dist_eq_norm] at this
    have hb : L * ‖w - z‖ ≤ ε / 3 := by
      have : L * ‖w - z‖ ≤ (L + 1) * (ε / (3 * (L + 1))) := by
        apply mul_le_mul (by linarith) hwz.le (norm_nonneg _) (by linarith)
      have e : (L + 1) * (ε / (3 * (L + 1))) = ε / 3 := by field_simp
      linarith
    have a1 := hH z hz w hw.2
    have a2 := hn w hw.2 z hz
    rw [norm_sub_rev z w] at a2
    rw [dist_eq_norm] at hnz ⊢
    calc ‖H w - h n w‖ = ‖(H w - H z) + (H z - h n z) + (h n z - h n w)‖ := by congr 1; abel
      _ ≤ ‖H w - H z‖ + ‖H z - h n z‖ + ‖h n z - h n w‖ := norm_add₃_le
      _ < ε := by rw [norm_sub_rev (H z)]; linarith

section limit
variable [FiniteDimensional ℂ E] [T2Space X] {l : Filter ℕ} [l.NeBot] {g : ℕ → ℂ → X} {R : ℕ → ℝ} {G : ℂ → X}
  (hR : ∀ A : ℝ, ∀ᶠ n in l, A < R n)
  (hg : ∀ n, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (g n) (ball 0 (R n)))
  (hs : ∀ n, ∀ z ∈ ball 0 (R n), speed m (g n) z ≤ 2)
  (hG : ∀ z, Tendsto (fun n => g n z) l (𝓝 (G z)))
include hR hg hs hG

theorem limit_local (z0 : ℂ) : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) G z0 ∧
    Tendsto (fun n => speed m (g n) z0) l (𝓝 (speed m G z0)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  set p := G z0 with hp
  obtain ⟨ρ', hρ', hρt⟩ := Metric.mem_nhds_iff.1 (extChartAt_target_mem_nhds (I := 𝓘(ℂ, E)) p)
  set ρ := ρ' / 2 with hρd
  have hρ0 : 0 < ρ := by positivity
  have hρ : closedBall (extChartAt 𝓘(ℂ, E) p p) ρ ⊆ (extChartAt 𝓘(ℂ, E) p).target :=
    (closedBall_subset_ball (by linarith)).trans hρt
  obtain ⟨K, hK0, hK⟩ := lower m p ρ hρ
  set δ := ρ / (8 * K) with hδd
  have hδ : 0 < δ := by positivity
  have hδ2 : K * 2 * δ ≤ ρ / 4 := by
    apply le_of_eq; rw [hδd]; field_simp; norm_num
  have hz0 : z0 ∈ ball z0 δ := mem_ball_self hδ
  have hUp : U (E := E) p (ρ / 4) ∈ 𝓝 (G z0) :=
    (U_open p _).mem_nhds ⟨mem_chart_source E p, mem_ball_self (by positivity)⟩
  have big : ∀ᶠ n in l, ball z0 (2 * δ) ⊆ ball 0 (R n) := by
    filter_upwards [hR (‖z0‖ + 2 * δ)] with n hn
    exact ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have ev : ∀ᶠ n in l, (∀ z ∈ ball z0 (2 * δ), MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (g n) z) ∧
      (∀ z ∈ ball z0 (2 * δ), speed m (g n) z ≤ 2) ∧ MapsTo (g n) (ball z0 δ)
        ((chartAt E p).source ∩ extChartAt 𝓘(ℂ, E) p ⁻¹' closedBall (extChartAt 𝓘(ℂ, E) p p) (ρ / 2)) := by
    filter_upwards [big, (hG z0).eventually hUp] with n hn hn0
    have h1 : ∀ z ∈ ball z0 (2 * δ), MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (g n) z := fun z hz =>
      at_of_on isOpen_ball (hg n) (hn hz)
    have h2 : ∀ z ∈ ball z0 (2 * δ), speed m (g n) z ≤ 2 := fun z hz => hs n z (hn hz)
    exact ⟨h1, h2, stay m hK hK0 hρ0 hρ hδ hδ2 h1 h2 hn0⟩
  have hsub : ball z0 δ ⊆ ball z0 (2 * δ) := ball_subset_ball (by linarith)
  have hC := C_closed p (ρ / 2) ((closedBall_subset_closedBall (by linarith)).trans hρ)
  have hGC : ∀ z ∈ ball z0 δ, G z ∈ (chartAt E p).source := fun z hz =>
    (hC.mem_of_tendsto (hG z) (ev.mono fun n hn => hn.2.2 hz)).1
  have ht : ∀ z ∈ ball z0 δ, Tendsto (fun n => (extChartAt 𝓘(ℂ, E) p ∘ g n) z) l (𝓝 ((extChartAt 𝓘(ℂ, E) p ∘ G) z)) :=
    fun z hz => ((continuousAt_extChartAt' (by rw [extChartAt_source]; exact hGC z hz)).tendsto).comp (hG z)
  have hl : ∀ᶠ n in l, ∀ z ∈ ball z0 δ, ∀ w ∈ ball z0 δ,
      ‖(extChartAt 𝓘(ℂ, E) p ∘ g n) w - (extChartAt 𝓘(ℂ, E) p ∘ g n) z‖ ≤ K * 2 * ‖w - z‖ := by
    filter_upwards [ev] with n hn z hz w hw
    refine lip m hK hK0 (fun z hz => hn.1 z (hsub hz)) (fun z hz => hn.2.1 z (hsub hz)) (fun z hz => ?_) z w hz hw
    exact ⟨(hn.2.2 hz).1, closedBall_subset_ball (by linarith) (hn.2.2 hz).2⟩
  have hu := loc_unif (by positivity) hl ht
  have hdn : ∀ᶠ n in l, DifferentiableOn ℂ (extChartAt 𝓘(ℂ, E) p ∘ g n) (ball z0 δ) := by
    filter_upwards [ev] with n hn z hz
    exact (chain p (g n) z (hn.1 z (hsub hz)) (hn.2.2 hz).1).differentiableAt.differentiableWithinAt
  have hdG : DifferentiableAt ℂ (extChartAt 𝓘(ℂ, E) p ∘ G) z0 :=
    (hu.differentiableOn hdn isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz0)
  have hder : Tendsto (fun n => deriv (extChartAt 𝓘(ℂ, E) p ∘ g n) z0) l (𝓝 (deriv (extChartAt 𝓘(ℂ, E) p ∘ G) z0)) :=
    (hu.deriv hdn isOpen_ball).tendsto_at hz0
  have hmd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) G z0 := by
    have h1 : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) p).symm ((extChartAt 𝓘(ℂ, E) p ∘ G) z0) :=
      (mdifferentiableOn_extChartAt_symm _ (mem_extChartAt_target p)).mdifferentiableAt (extChartAt_target_mem_nhds p)
    have h2 := h1.comp z0 hdG.mdifferentiableAt
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz0] with z hz
    exact ((extChartAt 𝓘(ℂ, E) p).left_inv (by rw [extChartAt_source]; exact hGC z hz)).symm
  refine ⟨hmd, ?_⟩
  rw [speed_eq m p G z0 hmd (hGC z0 hz0)]
  have ht2 : (extChartAt 𝓘(ℂ, E) p).target ×ˢ (univ : Set E) ∈
      𝓝 (extChartAt 𝓘(ℂ, E) p (G z0), deriv (extChartAt 𝓘(ℂ, E) p ∘ G) z0) :=
    prod_mem_nhds (extChartAt_target_mem_nhds p) univ_mem
  have c3 := ((Psi_cont m p).continuousAt ht2).tendsto.comp ((ht z0 hz0).prodMk_nhds hder)
  refine c3.congr' ?_
  filter_upwards [ev] with n hn
  exact (speed_eq m p (g n) z0 (hn.1 z0 (hsub hz0)) (hn.2.2 hz0).1).symm

end limit

/-! ### Rescaling -/

theorem speed_affine (f : ℂ → X) (a b z : ℂ) (hf : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f (a + z * b)) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (fun z => f (a + z * b)) z ∧
    speed m (fun z => f (a + z * b)) z = ‖b‖ * speed m f (a + z * b) := by
  have h1 : HasDerivAt (fun z : ℂ => a + z * b) b z := by
    simpa using ((hasDerivAt_id z).mul_const b).const_add a
  have h2 := HasMFDerivAt.comp z hf.hasMFDerivAt h1.hasFDerivAt.hasMFDerivAt
  refine ⟨h2.mdifferentiableAt, ?_⟩
  unfold speed
  have h3 : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (fun z => f (a + z * b)) z (1 : ℂ) =
      b • mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f (a + z * b) (1 : ℂ) := by
    have h4 := congrArg (fun T => T (1 : ℂ)) h2.mfderiv
    refine h4.trans ?_
    let L : ℂ →L[ℂ] E := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f (a + z * b)
    have h5 : (1 : ℂ) • b = b • (1 : ℂ) := by rw [smul_eq_mul, smul_eq_mul, mul_comm]
    exact (congrArg L h5).trans (L.map_smul b 1)
  rw [h3, m.smul]

theorem rescale [CompleteSpace E] (f : ℂ → X) (hf : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f (ball 0 1)) (z : ℂ)
    (hz : z ∈ ball (0 : ℂ) 1) (c : ℝ) (hc : 0 < c) (h : 6 * c < speed m f z * (1 - ‖z‖ ^ 2)) :
    ∃ (g : ℂ → X) (R : ℝ), c < R ∧ MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) g (ball 0 R) ∧
      (∀ w ∈ ball (0 : ℂ) R, speed m g w ≤ 2) ∧ speed m g 0 = 1 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  obtain ⟨r, hr1, hrz, hrc⟩ : ∃ r : ℝ, r < 1 ∧ ‖z‖ < r ∧ 6 * c < speed m f z * (r ^ 2 - ‖z‖ ^ 2) := by
    have h1 : ContinuousAt (fun r : ℝ => speed m f z * (r ^ 2 - ‖z‖ ^ 2)) 1 := by fun_prop
    have h2 : ∀ᶠ r in 𝓝 (1 : ℝ), 6 * c < speed m f z * (r ^ 2 - ‖z‖ ^ 2) :=
      h1.eventually (lt_mem_nhds (by simpa using h))
    have h3 : ∀ᶠ r in 𝓝 (1 : ℝ), ‖z‖ < r := lt_mem_nhds hz1
    obtain ⟨r, ⟨a1, a2⟩, a3⟩ := (((h2.and h3).filter_mono (nhdsWithin_le_nhds (s := Iio 1))).and self_mem_nhdsWithin).exists
    exact ⟨r, a3, a2, a1⟩
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hrz
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hcont : ContinuousOn (fun w => speed m f w * (r ^ 2 - ‖w‖ ^ 2)) (closedBall 0 r) :=
    ((speed_cont m isOpen_ball hf).mono hsub).mul (by fun_prop)
  obtain ⟨w0, hw0, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn ⟨z, by
    rw [mem_closedBall_zero_iff]; exact hrz.le⟩ hcont
  have hmax' : ∀ w, ‖w‖ ≤ r → speed m f w * (r ^ 2 - ‖w‖ ^ 2) ≤ speed m f w0 * (r ^ 2 - ‖w0‖ ^ 2) := fun w hw =>
    hmax (mem_closedBall_zero_iff.2 hw)
  set M := speed m f w0 * (r ^ 2 - ‖w0‖ ^ 2) with hM
  have hMc : 6 * c < M := hrc.trans_le (hmax' z hrz.le)
  have hM0 : 0 < M := by linarith
  have hw0r : ‖w0‖ ≤ r := mem_closedBall_zero_iff.1 hw0
  set a := r ^ 2 - ‖w0‖ ^ 2 with ha
  have hσ := speed_nonneg m f w0
  have ha0 : 0 < a := by
    by_contra h0
    push Not at h0
    have := mul_nonpos_of_nonneg_of_nonpos hσ h0
    linarith
  have ha1 : a ≤ 1 := by nlinarith [norm_nonneg w0]
  have hsp : speed m f w0 = M / a := by rw [hM]; field_simp
  have key : ∀ w ∈ ball (0 : ℂ) (M / 6), ‖w0 + w * ((a / M : ℝ) : ℂ)‖ < r ∧
      a / 2 ≤ r ^ 2 - ‖w0 + w * ((a / M : ℝ) : ℂ)‖ ^ 2 := by
    intro w hw
    have hw' : ‖w‖ < M / 6 := mem_ball_zero_iff.1 hw
    have h1 : ‖w * ((a / M : ℝ) : ℂ)‖ ≤ a / 6 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ‖w‖ * (a / M) ≤ M / 6 * (a / M) := mul_le_mul_of_nonneg_right hw'.le (by positivity)
        _ = a / 6 := by field_simp
    have h2 : ‖w0 + w * ((a / M : ℝ) : ℂ)‖ ≤ ‖w0‖ + a / 6 := (norm_add_le _ _).trans (by linarith)
    have h3 := norm_nonneg (w0 + w * ((a / M : ℝ) : ℂ))
    have h4 : a / 2 ≤ r ^ 2 - ‖w0 + w * ((a / M : ℝ) : ℂ)‖ ^ 2 := by
      have h5 : ‖w0 + w * ((a / M : ℝ) : ℂ)‖ ^ 2 ≤ (‖w0‖ + a / 6) ^ 2 := pow_le_pow_left₀ h3 h2 2
      have h6 : ‖w0‖ * a ≤ 1 * a := mul_le_mul_of_nonneg_right (by linarith) ha0.le
      have h7 : a * a ≤ 1 * a := mul_le_mul_of_nonneg_right ha1 ha0.le
      nlinarith
    exact ⟨lt_of_pow_lt_pow_left₀ 2 hr0.le (by linarith), h4⟩
  have hin : ∀ w ∈ ball (0 : ℂ) (M / 6), MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f (w0 + w * ((a / M : ℝ) : ℂ)) := fun w hw =>
    at_of_on isOpen_ball hf (hsub (mem_closedBall_zero_iff.2 (key w hw).1.le))
  have hn : ‖((a / M : ℝ) : ℂ)‖ = a / M := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨fun w => f (w0 + w * ((a / M : ℝ) : ℂ)), M / 6, by linarith, fun w hw =>
    (speed_affine m f _ _ w (hin w hw)).1.mdifferentiableWithinAt, fun w hw => ?_, ?_⟩
  · rw [(speed_affine m f _ _ w (hin w hw)).2, hn]
    obtain ⟨k1, k2⟩ := key w hw
    have h1 := hmax' _ k1.le
    have h2 := speed_nonneg m f (w0 + w * ((a / M : ℝ) : ℂ))
    have h3 : speed m f (w0 + w * ((a / M : ℝ) : ℂ)) * (a / 2) ≤ M := (mul_le_mul_of_nonneg_left k2 h2).trans h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hM0]
    linarith
  · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (M / 6) := mem_ball_self (by positivity)
    rw [(speed_affine m f _ _ 0 (hin 0 h0)).2, hn, zero_mul, add_zero, hsp]
    field_simp

/-! ### The bound -/

theorem bound [FiniteDimensional ℂ E] [CompactSpace X] [T2Space X] (hB : Brody E X) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : ℂ → X, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f (ball 0 1) →
      ∀ z ∈ ball (0 : ℂ) 1, speed m f z * (1 - ‖z‖ ^ 2) ≤ c := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  by_contra hcon
  push Not at hcon
  have hseq : ∀ n : ℕ, ∃ (g : ℂ → X) (R : ℝ), (n + 1 : ℝ) < R ∧ MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) g (ball 0 R) ∧
      (∀ w ∈ ball (0 : ℂ) R, speed m g w ≤ 2) ∧ speed m g 0 = 1 := by
    intro n
    obtain ⟨f, hf, z, hz, h⟩ := hcon (6 * (n + 1)) (by positivity)
    exact rescale m f hf z hz (n + 1) (by positivity) h
  choose g R hR hg hs h1 using hseq
  let W : Ultrafilter ℕ := hyperfilter ℕ
  have hW : (W : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hR' : ∀ A : ℝ, ∀ᶠ n in (W : Filter ℕ), A < R n := by
    intro A
    obtain ⟨N, hN⟩ := exists_nat_gt A
    refine hW ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith [hR n]
  have hlim : ∀ z, ∃ x, Tendsto (fun n => g n z) (W : Filter ℕ) (𝓝 x) := fun z =>
    ⟨_, (W.map fun n => g n z).le_nhds_lim⟩
  choose G hG using hlim
  have hloc := limit_local m hR' hg hs hG
  have hconst := hB G fun z => (hloc z).1
  have h2 : speed m G 0 = 1 := by
    refine tendsto_nhds_unique (hloc 0).2 ?_
    simp_rw [h1]
    exact tendsto_const_nhds
  have hGc : G = fun _ => G 0 := funext fun z => hconst z 0
  have h3 : speed m G 0 = 0 := by
    unfold speed
    have h4 : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E) G 0 = 0 := by
      have h5 : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) G 0 (0 : TangentSpace 𝓘(ℂ, ℂ) (0 : ℂ) →L[ℂ] TangentSpace 𝓘(ℂ, E) (G 0)) := by
        have h6 := hasMFDerivAt_const (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, E)) (G 0) (0 : ℂ)
        exact h6.congr_of_eventuallyEq (Eventually.of_forall fun z => hconst z 0)
      exact h5.mfderiv
    rw [h4]
    exact len_zero m _
  rw [h2] at h3
  exact one_ne_zero h3

end OMA.P426628

open OMA.P426628 in
theorem OMA.solution : type_of% @OMA.S_mo_426628.main := by
  intro E _ _ _ X _ _ _ _ _ m hB
  obtain ⟨c, hc, h⟩ := bound m hB
  refine ⟨c, hc, fun f hf => ?_⟩
  have pt : ∀ z ∈ ball (0 : ℂ) 1, 0 < 1 - ‖z‖ ^ 2 := by
    intro z hz
    have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    nlinarith [norm_nonneg z]
  have b1 : ∀ z ∈ ball (0 : ℂ) 1, speed m f z ≤ c / (1 - ‖z‖ ^ 2) := fun z hz =>
    (le_div_iff₀ (pt z hz)).2 (h f hf z hz)
  have b2 : ∀ D : Set ℂ, MeasurableSet D → D ⊆ ball 0 1 → area m f D ≤ ENNReal.ofReal (c ^ 2 / 4) * hypArea D := by
    intro D hD hD1
    unfold area hypArea
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hD fun z hz => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h0 := pt z (hD1 hz)
    calc speed m f z ^ 2 ≤ (c / (1 - ‖z‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (speed_nonneg m f z) (b1 z (hD1 hz)) 2
      _ = _ := by field_simp
  refine ⟨b1, b2, fun D g hD hD1 hg => (b2 D hD hD1).trans ?_⟩
  rw [hg, ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  ring
