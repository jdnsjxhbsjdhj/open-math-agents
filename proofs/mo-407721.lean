import OMAStatements.S_mo_407721
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407721.main := by
  intro T E _ _ _ W d hfd hrank hcl hK t₀ ε hε
  haveI := hfd
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional (W t₀)
  obtain ⟨U, hU, K, hKc, hKU⟩ := hK t₀
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ η ≤ ε / 4 :=
    ⟨min (1 / 2) (ε / 4), by positivity, min_le_left _ _, min_le_right _ _⟩
  have key : ∀ᶠ t in nhds t₀, ∀ w ∈ K, w ∈ W t → ‖w - (P w : E)‖ < η := by
    apply hKc.eventually_forall_of_forall_eventually
    intro x _
    by_cases hx : x ∈ W t₀
    · have hc : Continuous (fun z : T × E => ‖z.2 - (P z.2 : E)‖) := by fun_prop
      have h0 : ‖x - (P x : E)‖ < η := by
        have := hP ⟨x, hx⟩
        simp only at this
        rw [this]
        simpa using hη
      have h1 : ∀ᶠ z in nhds (t₀, x), z ∈ {z : T × E | ‖z.2 - (P z.2 : E)‖ < η} :=
        (isOpen_lt hc continuous_const).mem_nhds h0
      exact h1.mono fun z hz _ => hz
    · have h1 : ∀ᶠ z in nhds (t₀, x), z ∈ {p : T × E | p.2 ∈ W p.1}ᶜ :=
        hcl.isOpen_compl.mem_nhds hx
      exact h1.mono fun z hz h => absurd h hz
  filter_upwards [key, hU] with t ht htU
  have h1 : ∀ w ∈ W t, ‖w‖ ≤ 1 → ‖w - (P w : E)‖ < η :=
    fun w hw hn => ht w (hKU t htU w hw hn) hw
  have h2 : ∀ w ∈ W t, ‖w - (P w : E)‖ ≤ η * ‖w‖ := by
    intro w hw
    by_cases h0 : w = 0
    · simp [h0]
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr h0
    have hn : ‖((‖w‖⁻¹ : ℝ) : ℂ)‖ = ‖w‖⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h := h1 (((‖w‖⁻¹ : ℝ) : ℂ) • w) ((W t).smul_mem _ hw)
      (by rw [norm_smul, hn, inv_mul_cancel₀ hpos.ne'])
    rw [map_smul, Submodule.coe_smul, ← smul_sub, norm_smul, hn,
      inv_mul_lt_iff₀ hpos] at h
    linarith
  refine ⟨fun w hw hn => ⟨P w, (P w).2, by linarith [h1 w hw hn]⟩, ?_⟩
  intro v hv hvn
  let f : W t →ₗ[ℂ] W t₀ := P.toLinearMap.comp (W t).subtype
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h := h2 w w.2
    have hw' : P (w : E) = 0 := hw
    rw [hw'] at h
    simp only [Submodule.coe_zero, sub_zero] at h
    have : ‖(w : E)‖ = 0 := by nlinarith [norm_nonneg (w : E)]
    exact Subtype.ext (norm_eq_zero.mp this)
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((hrank t).trans (hrank t₀).symm)).mp hinj
  obtain ⟨w, hw⟩ := hsurj ⟨v, hv⟩
  have hw' : (P (w : E) : E) = v := congrArg Subtype.val hw
  have h := h2 w w.2
  rw [hw'] at h
  refine ⟨w, w.2, ?_⟩
  rw [norm_sub_rev]
  have h3 : ‖(w : E)‖ ≤ ‖(w : E) - v‖ + ‖v‖ := by
    simpa using norm_add_le ((w : E) - v) v
  have h4 : ‖(w : E)‖ ≤ 2 := by nlinarith [norm_nonneg (w : E)]
  nlinarith [norm_nonneg (w : E)]
