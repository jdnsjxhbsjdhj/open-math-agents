import OMAReductions.R_mo_13681_R1

-- Credit: @bigdegenenergy

namespace OMA.P_mo_13681_R1_H1

open Filter Topology

lemma key {d u w : ℂ → ℂ} (hd : AnalyticAt ℂ d 0) (hu : ContinuousAt u 0)
    (hw : ContinuousAt w 0) (hu0 : u 0 = -4) (hw0 : w 0 = 12)
    (heq : ∀ᶠ z in 𝓝 (0:ℂ), z * deriv d z * u z = d z * w z) : ∀ᶠ z in 𝓝 (0:ℂ), d z = 0 := by
  by_contra h
  obtain ⟨n, g, hg, hg0, hdg⟩ := hd.exists_eventuallyEq_pow_smul_nonzero_iff.2 h
  simp at hdg
  have hF : ∀ᶠ z in 𝓝[≠] (0:ℂ), (n * g z + z * deriv g z) * u z - g z * w z = 0 := by
    filter_upwards [nhdsWithin_le_nhds hdg.eventually_nhds, nhdsWithin_le_nhds hg.eventually_analyticAt,
      nhdsWithin_le_nhds heq, self_mem_nhdsWithin] with z h1 h2 h4 hz
    rw [(((hasDerivAt_pow n z).mul h2.differentiableAt.hasDerivAt).congr_of_eventuallyEq h1).deriv,
      h1.self_of_nhds] at h4
    have h6 : z * (n * z ^ (n - 1)) = n * z ^ n := by cases n <;> simp [pow_succ]; ring
    apply mul_left_cancel₀ (pow_ne_zero n hz)
    linear_combination h4 - g z * u z * h6
  have := hg.deriv
  have h := tendsto_nhds_unique_of_eventuallyEq
    ((ContinuousAt.tendsto (by fun_prop)).mono_left nhdsWithin_le_nhds) tendsto_const_nhds hF
  rw [hu0, hw0] at h
  exact hg0 (mul_left_cancel₀ (by norm_cast : (n * 4 + 12 : ℂ) ≠ 0) (by linear_combination -h))

end OMA.P_mo_13681_R1_H1

open Filter Topology PeriodPair OMA.P_mo_13681_R1_H1 Complex in
theorem OMA.solution : OMA.R_mo_13681_R1.H1 := by
  intro L hg3 l hl
  have hφ (z) : L.weierstrassPExcept 0 z = ℘[L] z - 1 / z ^ 2 := by
    rw [L.weierstrassPExcept_def ⟨0, zero_mem _⟩]; simp; ring
  have hP (z) : L.derivWeierstrassPExcept 0 z = ℘'[L] z + 2 / z ^ 3 := by
    rw [L.derivWeierstrassPExcept_def ⟨0, zero_mem _⟩]; simp
  set φ := L.weierstrassPExcept 0
  set P := L.derivWeierstrassPExcept 0
  set A : Set ℂ := L.lattice \ {0}
  have hAc : IsClosed A := L.isClosed_of_subset_lattice sdiff_le
  have hφa : ∀ z ∉ A, AnalyticAt ℂ φ z := L.analyticOnNhd_weierstrassPExcept 0
  have hPa : ∀ z ∉ A, AnalyticAt ℂ P z := L.analyticOnNhd_derivWeierstrassPExcept 0
  have hφd (z) (hz : z ∉ A) : HasDerivAt φ (P z) z :=
    (hφa z hz).differentiableAt.hasDerivAt.congr_deriv
      (L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hz)
  have hE (z) (hz : z ∉ A) : -4*z*P z - 12*φ z + z^4*P z^2 - 12*z^2*φ z^2 - 4*z^4*φ z^3
      + L.g₂*z^2 + L.g₂*z^4*φ z = 0 := by
    by_cases hz0 : z = 0
    · simp [hz0, φ]
    rw [hφ, hP]
    linear_combination (norm := field)
      z^4 * L.derivWeierstrassP_sq z (fun h => hz ⟨h, hz0⟩) - z^4 * hg3
  set V : Set ℂ := (A ∪ (I * ·) ⁻¹' A)ᶜ
  have hV (z) (hz : z ∈ V) : z ∉ A ∧ I * z ∉ A := not_or.1 hz
  have hV0 : (0:ℂ) ∈ V := by simp [V, A]
  have hA : A.Countable := .mono sdiff_le (inferInstance : Countable L.lattice)
  set d : ℂ → ℂ := fun z => φ z + φ (I * z)
  have hdA : AnalyticOnNhd ℂ d V := fun z hz => by
    obtain ⟨h1, h2⟩ := hV z hz
    fun_prop (disch := assumption)
  have heq (z) (hz : z ∈ V) : z * deriv d z * (-4 + z^3 * (P z - I * P (I * z)))
      = (φ z + φ (I * z)) * (12 + 12*z^2*(φ z - φ (I * z))
        + 4*z^4*(φ z^2 - φ z * φ (I * z) + φ (I * z)^2) - L.g₂*z^4) := by
    obtain ⟨h1, h2⟩ := hV z hz
    rw [((hφd z h1).add ((hφd _ h2).comp z (hasDerivAt_const_mul I))).deriv (f := d)]
    have e2 := hE _ h2
    simp only [mul_pow, I_sq, I_pow_four] at e2
    linear_combination hE z h1 + e2 - z^4 * P (I * z)^2 * I_sq
  have hdV : ∀ z ∈ V, φ z + φ (I * z) = 0 :=
    hdA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      ((hA.union (hA.preimage (mul_right_injective₀ I_ne_zero))).isConnected_compl_of_one_lt_rank
        (by simp)).isPreconnected hV0
      (key (hdA 0 hV0) (by fun_prop (disch := simp [A])) (by fun_prop (disch := simp [A]))
        (by simp) (by simp)
        (eventually_of_mem ((hAc.union (hAc.preimage (by fun_prop))).isOpen_compl.mem_nhds hV0) heq))
  by_contra hIl
  have hl0 : l ≠ 0 := by rintro rfl; simp at hIl
  have hm : I * l ∉ A := fun h => hIl h.1
  have := hφa _ hm
  have := (by fun_prop (disch := simpa) :
    AnalyticAt ℂ (fun y => -φ (I * y) + 1 / y ^ 2) l).meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr (f₁ := ℘[L]), L.order_weierstrassP l hl] at this
  · exact absurd this (by decide)
  filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds l),
    nhdsWithin_le_nhds ((hAc.isOpen_compl.preimage (continuous_const_mul I)).mem_nhds hm),
    self_mem_nhdsWithin] with y h1 h2 h3
  linear_combination hdV y (not_or.2 ⟨fun h => h1 ⟨h.1, h3⟩, h2⟩) - hφ y
