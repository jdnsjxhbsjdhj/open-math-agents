import OMAStatements.S_mo_134939
import Mathlib

namespace OMA_Helpers
open Filter Topology OMA.S_mo_134939

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

lemma part1 (B : V →L[ℂ] V →L[ℂ] V) (L : V →L[ℂ] V) (c : V) (x : ℂ → V) (t₀ lam s : ℂ)
    (h : SolvesAt B L c x (t₀ + lam * s)) :
    SolvesAt B (lam • L) (lam ^ 2 • c) (rescale lam t₀ x) s := by
  unfold SolvesAt at *
  have h1 : HasDerivAt (fun s : ℂ => t₀ + lam * s) lam s := by
    simpa using ((hasDerivAt_id s).const_mul lam).const_add t₀
  have h2 := (HasDerivAt.scomp s h h1).const_smul lam
  refine h2.congr_deriv ?_
  simp only [rescale, map_smul, ContinuousLinearMap.smul_apply, smul_add, smul_smul, pow_two]

lemma hasDerivAt_inv_smul (a : V) (s : ℂ) (hs : s ≠ 0) :
    HasDerivAt (fun s : ℂ => s⁻¹ • a) (-(s ^ 2)⁻¹ • a) s :=
  (hasDerivAt_inv hs).smul_const a

lemma part2 (B : V →L[ℂ] V →L[ℂ] V) (x : ℂ → V) :
    ((∀ s, s ≠ 0 → SolvesAt B 0 0 x s) ∧ ∀ lam s, lam ≠ 0 → s ≠ 0 → rescale lam 0 x s = x s) ↔
        ∃ a : V, a + B a a = 0 ∧ ∀ s, s ≠ 0 → x s = s⁻¹ • a := by
  have key : ∀ a : V, (∀ s, s ≠ 0 → x s = s⁻¹ • a) → ∀ s, s ≠ 0 →
      HasDerivAt x (-(s ^ 2)⁻¹ • a) s := by
    intro a h s hs
    refine (hasDerivAt_inv_smul a s hs).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using h t ht
  constructor
  · rintro ⟨h1, h2⟩
    have hx : ∀ s, s ≠ 0 → x s = s⁻¹ • x 1 := by
      intro s hs
      have := h2 s 1 hs one_ne_zero
      simp only [rescale, zero_add, mul_one] at this
      rw [← this, smul_smul, inv_mul_cancel₀ hs, one_smul]
    refine ⟨x 1, ?_, hx⟩
    have := (h1 1 one_ne_zero).unique (key _ hx 1 one_ne_zero)
    simp at this
    rw [this]; simp
  · rintro ⟨a, ha, hx⟩
    have hB : B a a = -a := (neg_eq_of_add_eq_zero_right ha).symm
    constructor
    · intro s hs
      refine (key a hx s hs).congr_deriv ?_
      rw [hx s hs]
      simp [hB, smul_smul, pow_two]
    · intro lam s hl hs
      simp only [rescale, zero_add]
      rw [hx _ (mul_ne_zero hl hs), hx s hs, smul_smul]
      congr 1; field_simp

lemma ext [CompleteSpace V] (x : ℂ → V) (t₀ : ℂ)
    (h : ∀ᶠ t in 𝓝[≠] t₀, DifferentiableAt ℂ x t)
    (hM : ∃ M : ℝ, ∀ᶠ t in 𝓝[≠] t₀, ‖x t‖ ≤ M / ‖t - t₀‖) :
    ∃ G : ℂ → V, AnalyticAt ℂ G t₀ ∧ ∀ᶠ t in 𝓝[≠] t₀, G t = (t - t₀) • x t := by
  obtain ⟨M, hM⟩ := hM
  have h3 := eventually_nhdsWithin_iff.1 (h.and hM)
  set s := {t | t ∈ ({t₀}ᶜ : Set ℂ) → DifferentiableAt ℂ x t ∧ ‖x t‖ ≤ M / ‖t - t₀‖} with hs
  have hsn : s ∈ 𝓝 t₀ := h3
  have hd := Complex.differentiableOn_update_limUnder_of_bddAbove
    (f := fun t => (t - t₀) • x t) hsn
    (fun t ht => (((differentiableAt_id.sub_const t₀).smul
      (ht.1 ht.2).1)).differentiableWithinAt)
    ⟨M, by
      rintro _ ⟨t, ht, rfl⟩
      have h4 := (ht.1 ht.2).2
      have h5 : 0 < ‖t - t₀‖ := norm_pos_iff.2 (sub_ne_zero.2 ht.2)
      rw [le_div_iff₀ h5] at h4
      simp only [Function.comp, norm_smul]
      linarith⟩
  refine ⟨_, hd.analyticAt hsn, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact Function.update_of_ne ht _ _

lemma part3 [CompleteSpace V] (B : V →L[ℂ] V →L[ℂ] V) (L : V →L[ℂ] V) (c : V)
    (x : ℂ → V) (t₀ : ℂ) (h : ∀ᶠ t in 𝓝[≠] t₀, SolvesAt B L c x t)
    (hM : ∃ M : ℝ, ∀ᶠ t in 𝓝[≠] t₀, ‖x t‖ ≤ M / ‖t - t₀‖) :
    ∃ a : V, a + B a a = 0 ∧
      (∀ s, s ≠ 0 → Tendsto (fun lam => rescale lam t₀ x s) (𝓝[≠] 0) (𝓝 (s⁻¹ • a))) ∧
      (RegularTime x t₀ ↔ a = 0) := by
  obtain ⟨G, hG, hGx⟩ := ext x t₀ (h.mono fun t ht => ht.differentiableAt) hM
  have hGt : Tendsto G (𝓝[≠] t₀) (𝓝 (G t₀)) := hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun t : ℂ => t - t₀) (𝓝[≠] t₀) (𝓝 0) := by
    have : ContinuousAt (fun t : ℂ => t - t₀) t₀ := by fun_prop
    simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := {t₀}ᶜ))
  refine ⟨G t₀, ?_, ?_, ?_, ?_⟩
  · have hdG : Tendsto (deriv G) (𝓝[≠] t₀) (𝓝 (deriv G t₀)) :=
      hG.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have e : ∀ᶠ t in 𝓝[≠] t₀, (t - t₀) • deriv G t =
        G t + B (G t) (G t) + (t - t₀) • L (G t) + (t - t₀) ^ 2 • c := by
      filter_upwards [h, hGx, eventually_eventually_nhdsWithin.2 hGx, self_mem_nhdsWithin]
        with t h1 h2 h3 h4
      rw [isOpen_compl_singleton.nhdsWithin_eq h4] at h3
      have h5 : HasDerivAt G _ t :=
        (((hasDerivAt_id t).sub_const t₀).smul h1).congr_of_eventuallyEq h3
      rw [h5.deriv, h2]
      simp only [id, map_smul, ContinuousLinearMap.smul_apply]
      module
    have l1 := hid.smul hdG
    have hB : Tendsto (fun t => B (G t) (G t)) (𝓝[≠] t₀) (𝓝 (B (G t₀) (G t₀))) :=
      (B.continuous₂.tendsto (G t₀, G t₀)).comp (hGt.prodMk_nhds hGt)
    have l2 := ((hGt.add hB).add (hid.smul ((L.continuous.tendsto _).comp hGt))).add
      ((hid.pow 2).smul_const c)
    have := tendsto_nhds_unique (l1.congr' e) l2
    simpa using this.symm
  · intro s hs
    have hm : Tendsto (fun lam : ℂ => t₀ + lam * s) (𝓝[≠] 0) (𝓝[≠] t₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun lam : ℂ => t₀ + lam * s) 0 := by fun_prop
        simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      · filter_upwards [self_mem_nhdsWithin] with l hl
        simpa using ⟨hl, hs⟩
    refine ((hGt.comp hm).const_smul s⁻¹).congr' ?_
    filter_upwards [hm.eventually hGx] with l hl
    simp only [Function.comp, hl, rescale, smul_smul]
    congr 1; field_simp; ring
  · rintro ⟨y, hy, hxy⟩
    have l := hid.smul (hy.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {t₀}ᶜ)))
    rw [zero_smul] at l
    refine tendsto_nhds_unique hGt (l.congr' ?_)
    filter_upwards [hGx, hxy] with t h1 h2
    rw [h1, h2]
  · intro h0
    have hs : {t | DifferentiableAt ℂ G t} ∈ 𝓝 t₀ :=
      hG.eventually_analyticAt.mono fun t ht => ht.differentiableAt
    refine ⟨dslope G t₀, ((Complex.differentiableOn_dslope hs).2
      fun t ht => DifferentiableAt.differentiableWithinAt ht).analyticAt hs, ?_⟩
    filter_upwards [hGx, self_mem_nhdsWithin] with t h1 h2
    rw [dslope_of_ne _ h2, slope_def_module, h0, h1, sub_zero, smul_smul,
      inv_mul_cancel₀ (sub_ne_zero.2 h2), one_smul]

lemma part4 (B : V →L[ℂ] V →L[ℂ] V) (a v : V) (n : ℤ) :
    ((∀ s : ℂ, s ≠ 0 → HasDerivAt (fun s : ℂ => s ^ (n - 1) • v)
      (B (s⁻¹ • a) (s ^ (n - 1) • v) + B (s ^ (n - 1) • v) (s⁻¹ • a)) s) ↔
        B a v + B v a = ((n : ℂ) - 1) • v) ∧
    ∀ lam s : ℂ, lam ≠ 0 → s ≠ 0 →
      rescale lam 0 (fun s : ℂ => s ^ (n - 1) • v) s = lam ^ n • (s ^ (n - 1) • v) := by
  have hd : ∀ s : ℂ, s ≠ 0 → HasDerivAt (fun s : ℂ => s ^ (n - 1) • v)
      ((((n - 1 : ℤ) : ℂ) * s ^ (n - 1 - 1)) • v) s := fun s hs =>
    (hasDerivAt_zpow (n - 1) s (Or.inl hs)).smul_const v
  refine ⟨⟨fun h => ?_, fun h s hs => ?_⟩, fun lam s hl hs => ?_⟩
  · have := (h 1 one_ne_zero).unique (hd 1 one_ne_zero)
    simpa using this
  · refine (hd s hs).congr_deriv ?_
    have : B (s⁻¹ • a) (s ^ (n - 1) • v) + B (s ^ (n - 1) • v) (s⁻¹ • a)
        = (s⁻¹ * s ^ (n - 1)) • (B a v + B v a) := by
      simp only [map_smul, ContinuousLinearMap.smul_apply]
      module
    rw [this, h, smul_smul, zpow_sub_one₀ hs (n - 1)]
    push_cast
    congr 1; ring
  · simp only [rescale, zero_add, smul_smul]
    congr 1
    rw [mul_zpow, ← mul_assoc, zpow_sub_one₀ hl]
    field_simp

lemma hasDerivAt_neg_inv (p t : ℂ) (h : t ≠ p) :
    HasDerivAt (fun t : ℂ => -(t - p)⁻¹) ((t - p)⁻¹ * (t - p)⁻¹) t := by
  refine (((hasDerivAt_id t).sub_const p).inv (sub_ne_zero.2 h)).neg.congr_deriv ?_
  simp only [id]
  have := sub_ne_zero.2 h
  field_simp

lemma lim_pole (p s : ℂ) (hs : s ≠ 0) :
    Tendsto (fun lam : ℂ => lam * -(p + lam * s - p)⁻¹) (𝓝[≠] 0) (𝓝 (-s⁻¹)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  have : l ≠ 0 := hl
  rw [add_sub_cancel_left]; field_simp

lemma lim_reg (p q s : ℂ) (h : p ≠ q) :
    Tendsto (fun lam : ℂ => lam * -(p + lam * s - q)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  have : ContinuousAt (fun lam : ℂ => lam * -(p + lam * s - q)⁻¹) 0 := by
    have : p + 0 * s - q ≠ 0 := by simpa using sub_ne_zero.2 h
    fun_prop (disch := assumption)
  simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))

lemma part5 : ∃ (B : ℂ × ℂ →L[ℂ] ℂ × ℂ →L[ℂ] ℂ × ℂ) (x : ℂ → ℂ × ℂ) (t₁ t₂ : ℂ) (a₁ a₂ : ℂ × ℂ),
      (∀ t, t ≠ t₁ → t ≠ t₂ → SolvesAt B 0 0 x t) ∧ a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₁ ≠ a₂ ∧
      (∀ s, s ≠ 0 → Tendsto (fun lam => rescale lam t₁ x s) (𝓝[≠] 0) (𝓝 (s⁻¹ • a₁))) ∧
      (∀ s, s ≠ 0 → Tendsto (fun lam => rescale lam t₂ x s) (𝓝[≠] 0) (𝓝 (s⁻¹ • a₂))) := by
  refine ⟨ContinuousLinearMap.mul ℂ (ℂ × ℂ), fun t => (-(t - 0)⁻¹, -(t - 1)⁻¹), 0, 1,
    (-1, 0), (0, -1), ?_, by simp, by simp, by simp, ?_, ?_⟩
  · intro t h0 h1
    refine ((hasDerivAt_neg_inv 0 t h0).prodMk (hasDerivAt_neg_inv 1 t h1)).congr_deriv ?_
    simp
  · intro s hs
    have := (lim_pole 0 s hs).prodMk_nhds (lim_reg 0 1 s zero_ne_one)
    simpa [rescale] using this
  · intro s hs
    have := (lim_reg 1 0 s one_ne_zero).prodMk_nhds (lim_pole 1 s hs)
    simpa [rescale] using this

lemma part6 : ∃ (B : ℂ × ℂ →L[ℂ] ℂ × ℂ →L[ℂ] ℂ × ℂ) (x : ℂ → ℂ × ℂ),
      (∀ t, t ≠ 0 → SolvesAt B 0 0 x t) ∧
      ∀ s, s ≠ 0 → ¬ ∃ b, Tendsto (fun lam => rescale lam 0 x s) (𝓝[≠] 0) (𝓝 b) := by
  refine ⟨(ContinuousLinearMap.mul ℂ (ℂ × ℂ)).comp
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod ((2 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ)),
    fun t => (-(t - 0)⁻¹, (t ^ 2)⁻¹), ?_, ?_⟩
  · intro t h0
    refine ((hasDerivAt_neg_inv 0 t h0).prodMk
      ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 h0))).congr_deriv ?_
    simp
    field_simp
  · rintro s hs ⟨b, hb⟩
    have h2 := (continuous_snd.tendsto b).comp hb
    have hl : Tendsto (fun l : ℂ => l * s ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have : ContinuousAt (fun l : ℂ => l * s ^ 2) 0 := by fun_prop
      simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have h3 := hl.mul h2
    rw [zero_mul] at h3
    refine one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h3 : (1 : ℂ) = 0)
    filter_upwards [self_mem_nhdsWithin] with l hl
    have : l ≠ 0 := hl
    simp [rescale]
    field_simp

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_134939.main := by
  refine ⟨?_, OMA_Helpers.part5, OMA_Helpers.part6⟩
  intro V _ _ _ B L c
  exact ⟨OMA_Helpers.part1 B L c, OMA_Helpers.part2 B, OMA_Helpers.part3 B L c,
    fun a _ v n => OMA_Helpers.part4 B a v n⟩
