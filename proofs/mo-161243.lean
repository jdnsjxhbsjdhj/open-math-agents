import OMAStatements.S_mo_161243
import Mathlib

namespace OMA_Helpers
open Filter Topology OMA.S_mo_161243
open scoped RealInnerProductSpace

lemma exists_variation {ξ : Type} [NormedAddCommGroup ξ] [InnerProductSpace ℝ ξ]
    (J : ξ →L[ℝ] ξ) (hJ : IsCompatible J) (x u : ξ) (hx : x ≠ 0) :
    ∃ Y, IsVariation J Y ∧ Y x = u := by
  obtain ⟨h1, h2⟩ := hJ
  have sk : ∀ a b, ⟪J a, b⟫ = -⟪a, J b⟫ := by
    intro a b
    have h := h2 (J a) b
    rw [h1, inner_neg_left] at h
    linarith
  have hxJ : ⟪x, J x⟫ = 0 := by
    have h := sk x x
    rw [real_inner_comm] at h
    linarith
  have hn : ⟪x, x⟫ ≠ 0 := inner_self_ne_zero.mpr hx
  have key : ∀ w : ξ, ∃ Y, IsVariation J Y ∧
      Y x = ⟪x, x⟫ • w + ⟪w, x⟫ • x + ⟪w, J x⟫ • J x := by
    intro w
    let A : ξ →L[ℝ] ξ := (innerSL ℝ x).smulRight w + (innerSL ℝ w).smulRight x
    have hA : ∀ z, A z = ⟪x, z⟫ • w + ⟪w, z⟫ • x := by
      intro z; simp [A]
    have hs : ∀ a b, ⟪A a, b⟫ = ⟪a, A b⟫ := by
      intro a b
      rw [hA, hA, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_comm x a, real_inner_comm w a]
      ring
    refine ⟨A + J.comp (A.comp J), ⟨?_, ?_⟩, ?_⟩
    · intro z
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, h1, map_neg,
        map_add]
      abel
    · intro a b
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, inner_add_left,
        inner_add_right]
      rw [hs, sk, hs, sk]
      ring
    · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
      rw [hA, hA, hxJ]
      simp
  obtain ⟨Y, ⟨hY1, hY2⟩, hY⟩ := key (u - (⟪u, x⟫ / (2 * ⟪x, x⟫)) • x
    - (⟪u, J x⟫ / (2 * ⟪x, x⟫)) • J x)
  refine ⟨(⟪x, x⟫)⁻¹ • Y, ⟨?_, ?_⟩, ?_⟩
  · intro z
    simp [hY1]
  · intro a b
    simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, hY2]
  · have hJx : ⟪J x, x⟫ = 0 := by rw [real_inner_comm]; exact hxJ
    rw [ContinuousLinearMap.smul_apply, hY]
    simp only [inner_sub_left, real_inner_smul_left, hxJ, hJx, h2]
    match_scalars <;> field_simp <;> ring

lemma far {Q : Type} [MetricSpace Q] (f : ℝ × UnitAddCircle → Q) (γ : UnitAddCircle → Q)
    (l : Filter ℝ) (t₀ : UnitAddCircle) (q : Q) (hγ : Continuous γ)
    (h : TendstoUniformly (fun s t => f (s, t)) γ l) (hne : γ t₀ ≠ q) :
    ∃ S ∈ l, ∀ᶠ p : UnitAddCircle × Q in 𝓝 (t₀, q), ∀ s ∈ S, f (s, p.1) ≠ p.2 := by
  have hd : 0 < dist (γ t₀) q := dist_pos.mpr hne
  refine ⟨_, Metric.tendstoUniformly_iff.mp h (dist (γ t₀) q / 2) (by linarith), ?_⟩
  have hc : Continuous fun p : UnitAddCircle × Q => dist (γ p.1) p.2 := by fun_prop
  have : ∀ᶠ p : UnitAddCircle × Q in 𝓝 (t₀, q), dist (γ t₀) q / 2 < dist (γ p.1) p.2 :=
    hc.continuousAt.eventually_const_lt (by simpa using hd)
  filter_upwards [this] with p hp s hs he
  have := hs p.1
  simp only [he] at this
  linarith

lemma localize {Q : Type} [MetricSpace Q] (f : ℝ × UnitAddCircle → Q)
    (γp γm : UnitAddCircle → Q) (s₀ : ℝ) (t₀ : UnitAddCircle)
    (hf : Continuous f) (hγp : Continuous γp) (hγm : Continuous γm)
    (hp : TendstoUniformly (fun s t => f (s, t)) γp atTop)
    (hm : TendstoUniformly (fun s t => f (s, t)) γm atBot)
    (hi : ∀ s, s ≠ s₀ → f (s, t₀) ≠ f (s₀, t₀)) (hp' : γp t₀ ≠ f (s₀, t₀))
    (hm' : γm t₀ ≠ f (s₀, t₀)) (U : Set (ℝ × UnitAddCircle)) (hU : U ∈ 𝓝 (s₀, t₀)) :
    ∀ᶠ p : UnitAddCircle × Q in 𝓝 (t₀, f (s₀, t₀)), ∀ s, f (s, p.1) = p.2 → (s, p.1) ∈ U := by
  obtain ⟨S, hS, h1⟩ := far f γp _ t₀ _ hγp hp hp'
  obtain ⟨T, hT, h2⟩ := far f γm _ t₀ _ hγm hm hm'
  obtain ⟨b, hb⟩ := mem_atTop_sets.mp hS
  obtain ⟨a, ha⟩ := mem_atBot_sets.mp hT
  have h3 : ∀ᶠ p : UnitAddCircle × Q in 𝓝 (t₀, f (s₀, t₀)), ∀ s ∈ Set.Icc a b,
      (f (s, p.1) = p.2 → (s, p.1) ∈ U) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro s _
    by_cases hs : s = s₀
    · subst hs
      have hc : Continuous fun z : (UnitAddCircle × Q) × ℝ => (z.2, z.1.1) := by fun_prop
      have := hc.continuousAt (x := ((t₀, f (s, t₀)), s)) hU
      filter_upwards [this] with z hz _ using hz
    · have ho : IsOpen {z : (UnitAddCircle × Q) × ℝ | f (z.2, z.1.1) ≠ z.1.2} :=
        isOpen_ne_fun (by fun_prop) (by fun_prop)
      filter_upwards [ho.mem_nhds (show ((t₀, f (s₀, t₀)), s) ∈ _ from hi s hs)] with z hz h
      exact absurd h hz
  filter_upwards [h1, h2, h3] with p h1 h2 h3 s hs
  by_cases hsb : b ≤ s
  · exact absurd hs (h1 s (hb s hsb))
  by_cases hsa : s ≤ a
  · exact absurd hs (h2 s (ha s hsa))
  exact h3 s ⟨by linarith, by linarith⟩ hs

end OMA_Helpers

open Filter Topology OMA.S_mo_161243 OMA_Helpers in
open scoped RealInnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_161243.main := by
  refine ⟨?_, ?_⟩
  · intro ξ _ _ J hJ w
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · ext ⟨a, b, c⟩
      constructor
      · rintro ⟨Y, _, h⟩
        simp only [extend, Prod.mk.injEq] at h
        exact ⟨h.1.symm, h.2.1.symm⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨Y, hY, h⟩ := exists_variation J hJ w.2.2 c hw
        refine ⟨Y, hY, ?_⟩
        simp only at h1 h2
        simp [extend, h, h1, h2]
    · ext u
      constructor
      · rintro ⟨Y, _, h⟩
        rw [← h]
        simp [extend, hw]
      · intro h
        rw [Set.mem_singleton_iff] at h
        exact ⟨0, ⟨by simp, by simp⟩, by simp [extend, h]⟩
  · intro ξ Q _ _ _ J f γp γm v η s₀ t₀ hJ hf hv hη hγp hγm hp hm hv0 hη0 hi hp' hm'
    obtain ⟨Y, hY, hYv⟩ := exists_variation J hJ (v (s₀, t₀)) (η (s₀, t₀)) hv0
    have hgc : Continuous fun z => ⟪η z, Y (v z)⟫ := by fun_prop
    have hg0 : 0 < ⟪η (s₀, t₀), Y (v (s₀, t₀))⟫ := by
      rw [hYv]; exact real_inner_self_pos.mpr hη0
    have hU : {z | 0 < ⟪η z, Y (v z)⟫} ∩ {z : ℝ × UnitAddCircle | z.1 ∈ Set.Ioo (s₀ - 1) (s₀ + 1)}
        ∈ 𝓝 (s₀, t₀) := by
      refine inter_mem ((isOpen_lt continuous_const hgc).mem_nhds hg0) ?_
      exact (isOpen_Ioo.preimage continuous_fst).mem_nhds (by simp)
    have hN := localize f γp γm s₀ t₀ hf hγp hγm hp hm hi hp' hm' _ hU
    refine ⟨Y, _, hY, hN, ?_, ?_⟩
    · obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hN
      refine ⟨fun p => max 0 (ε - dist p (t₀, f (s₀, t₀))), by fun_prop,
        fun _ => le_max_left _ _, ?_, by simpa using hε⟩
      refine Set.Subset.trans ?_ hb
      intro p hp
      rw [Metric.mem_ball]
      by_contra hcon
      exact hp (max_eq_left (by linarith))
    · intro χ hχ hχ0 hχN hχp
      have hsup : ∀ z : ℝ × UnitAddCircle, χ (z.2, f z) ≠ 0 →
          0 < ⟪η z, Y (v z)⟫ ∧ z.1 ∈ Set.Ioo (s₀ - 1) (s₀ + 1) := by
        intro z hz
        exact hχN hz z.1 rfl
      have hc : Continuous fun z : ℝ × UnitAddCircle => ⟪η z, (χ (z.2, f z) • Y) (v z)⟫ := by
        simp only [ContinuousLinearMap.smul_apply, real_inner_smul_right]
        fun_prop
      refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (s₀, t₀)) ?_ ?_ ?_
      · refine HasCompactSupport.intro
          ((isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)).prod (isCompact_univ (X := UnitAddCircle))) ?_
        intro z hz
        have : χ (z.2, f z) = 0 := by
          by_contra h
          exact hz ⟨Set.Ioo_subset_Icc_self (hsup z h).2, trivial⟩
        simp [this]
      · intro z
        simp only [ContinuousLinearMap.smul_apply, real_inner_smul_right, Pi.zero_apply]
        by_cases h : χ (z.2, f z) = 0
        · simp [h]
        · exact mul_nonneg (hχ0 _) (hsup z h).1.le
      · simp only [ContinuousLinearMap.smul_apply, real_inner_smul_right]
        exact (mul_pos hχp hg0).ne'
