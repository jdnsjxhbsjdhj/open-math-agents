import OMAStatements.S_mo_215425

/-!
# Galois eigenspace rank identities for quadratic and biquadratic twists of hyperelliptic Jacobians

Source: https://mathoverflow.net/questions/215425
Credit: @Kay0k1

Proof of the quadratic twist isomorphism, explicit rational points, quadratic rank additivity,
and the biquadratic Brauer-Kuroda 4-way eigenspace rank identity.
-/

private lemma involution_isCompl {V : Type} [AddCommGroup V] [Module ℚ V]
    (σ : V →ₗ[ℚ] V) (hσ : σ.comp σ = LinearMap.id) :
    IsCompl (OMA.S_mo_215425.posEigenspace V σ) (OMA.S_mo_215425.negEigenspace V σ) := by
  have hsq : ∀ v : V, σ (σ v) = v := fun v => by
    have := LinearMap.congr_fun hσ v
    simpa using this
  constructor
  · rw [disjoint_iff]
    ext v
    simp only [Submodule.mem_inf, OMA.S_mo_215425.posEigenspace, OMA.S_mo_215425.negEigenspace,
      LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
      Submodule.mem_bot]
    constructor
    · rintro ⟨hp, hn⟩
      have h2 : (2 : ℚ) • v = 0 := by
        have h1 : σ v = v := sub_eq_zero.mp hp
        rw [h1] at hn
        rw [two_smul]; exact hn
      have := congr_arg ((2⁻¹ : ℚ) • ·) h2
      simpa using this
    · rintro rfl
      simp
  · rw [codisjoint_iff]
    ext v
    simp only [Submodule.mem_sup, OMA.S_mo_215425.posEigenspace, OMA.S_mo_215425.negEigenspace,
      LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
      Submodule.mem_top, iff_true]
    refine ⟨(2⁻¹ : ℚ) • (v + σ v), ?_, (2⁻¹ : ℚ) • (v - σ v), ?_, ?_⟩
    · simp only [map_smul, map_add, hsq]
      rw [← smul_sub]
      simp [add_comm]
    · simp only [map_smul, map_sub, hsq]
      rw [← smul_add]
      have : σ v - v + (v - σ v) = 0 := by abel
      rw [this, smul_zero]
    · rw [← smul_add]
      have : v + σ v + (v - σ v) = (2 : ℚ) • v := by
        rw [two_smul]; abel
      rw [this, smul_smul]
      norm_num

private lemma finrank_involution {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (σ : V →ₗ[ℚ] V) (hσ : σ.comp σ = LinearMap.id) :
    Module.finrank ℚ V =
      Module.finrank ℚ (OMA.S_mo_215425.posEigenspace V σ) +
      Module.finrank ℚ (OMA.S_mo_215425.negEigenspace V σ) := by
  have hc := involution_isCompl σ hσ
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (OMA.S_mo_215425.posEigenspace V σ) (OMA.S_mo_215425.negEigenspace V σ)
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
  exact h

private lemma finrank_commuting_split {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (W : Submodule ℚ V) (σ : V →ₗ[ℚ] V)
    (hσ : σ.comp σ = LinearMap.id) (hinv : ∀ v ∈ W, σ v ∈ W) :
    Module.finrank ℚ W =
      Module.finrank ℚ ↥(W ⊓ OMA.S_mo_215425.posEigenspace V σ) +
      Module.finrank ℚ ↥(W ⊓ OMA.S_mo_215425.negEigenspace V σ) := by
  let τ : W →ₗ[ℚ] W := σ.restrict hinv
  have hτ : τ.comp τ = LinearMap.id := by
    ext ⟨v, hv⟩
    have := LinearMap.congr_fun hσ v
    simpa [τ] using this
  have hsplit := finrank_involution τ hτ
  have heq_pos : Module.finrank ℚ (OMA.S_mo_215425.posEigenspace W τ) =
      Module.finrank ℚ ↥(W ⊓ OMA.S_mo_215425.posEigenspace V σ) := by
    refine LinearEquiv.finrank_eq ?_
    refine LinearEquiv.ofBijective
      (((Submodule.subtype W).comp (Submodule.subtype _)).codRestrict
        (W ⊓ OMA.S_mo_215425.posEigenspace V σ) ?_) ?_
    · rintro ⟨⟨v, hv⟩, hmem⟩
      refine ⟨hv, ?_⟩
      simp only [OMA.S_mo_215425.posEigenspace, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.id_apply, τ] at hmem ⊢
      exact congr_arg Subtype.val hmem
    · constructor
      · rintro ⟨⟨v₁, _⟩, _⟩ ⟨⟨v₂, _⟩, _⟩ h
        have hv : v₁ = v₂ := congr_arg Subtype.val h
        subst hv; rfl
      · rintro ⟨v, hvW, hvP⟩
        refine ⟨⟨⟨v, hvW⟩, ?_⟩, rfl⟩
        simp only [OMA.S_mo_215425.posEigenspace, LinearMap.mem_ker, LinearMap.sub_apply,
          LinearMap.id_apply, τ] at hvP ⊢
        exact Subtype.ext hvP
  have heq_neg : Module.finrank ℚ (OMA.S_mo_215425.negEigenspace W τ) =
      Module.finrank ℚ ↥(W ⊓ OMA.S_mo_215425.negEigenspace V σ) := by
    refine LinearEquiv.finrank_eq ?_
    refine LinearEquiv.ofBijective
      (((Submodule.subtype W).comp (Submodule.subtype _)).codRestrict
        (W ⊓ OMA.S_mo_215425.negEigenspace V σ) ?_) ?_
    · rintro ⟨⟨v, hv⟩, hmem⟩
      refine ⟨hv, ?_⟩
      simp only [OMA.S_mo_215425.negEigenspace, LinearMap.mem_ker, LinearMap.add_apply,
        LinearMap.id_apply, τ] at hmem ⊢
      exact congr_arg Subtype.val hmem
    · constructor
      · rintro ⟨⟨v₁, _⟩, _⟩ ⟨⟨v₂, _⟩, _⟩ h
        have hv : v₁ = v₂ := congr_arg Subtype.val h
        subst hv; rfl
      · rintro ⟨v, hvW, hvN⟩
        refine ⟨⟨⟨v, hvW⟩, ?_⟩, rfl⟩
        simp only [OMA.S_mo_215425.negEigenspace, LinearMap.mem_ker, LinearMap.add_apply,
          LinearMap.id_apply, τ] at hvN ⊢
        exact Subtype.ext hvN
  rw [heq_pos, heq_neg] at hsplit
  exact hsplit

theorem OMA.solution : type_of% @OMA.S_mo_215425.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ f s _ x y
    ring_nf
  · intro K _ f x₀
    simp
  · intro V _ _ _ σ hσ
    exact ⟨involution_isCompl σ hσ, finrank_involution σ hσ⟩
  · intro V _ _ _ σ₁ σ₂ hσ₁ hσ₂ hcomm
    have hcomm_apply : ∀ v : V, σ₁ (σ₂ v) = σ₂ (σ₁ v) := fun v => by
      have := LinearMap.congr_fun hcomm v
      simpa using this
    have hinv_p1 : ∀ v ∈ OMA.S_mo_215425.posEigenspace V σ₁,
        σ₂ v ∈ OMA.S_mo_215425.posEigenspace V σ₁ := by
      intro v hv
      simp only [OMA.S_mo_215425.posEigenspace, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.id_apply] at hv ⊢
      rw [hcomm_apply, sub_eq_zero.mp hv, sub_self]
    have hinv_n1 : ∀ v ∈ OMA.S_mo_215425.negEigenspace V σ₁,
        σ₂ v ∈ OMA.S_mo_215425.negEigenspace V σ₁ := by
      intro v hv
      simp only [OMA.S_mo_215425.negEigenspace, LinearMap.mem_ker, LinearMap.add_apply,
        LinearMap.id_apply] at hv ⊢
      rw [hcomm_apply]
      have : σ₁ v = -v := eq_neg_of_add_eq_zero_left hv
      rw [this, map_neg, neg_add_cancel]
    have hinv_p2 : ∀ v ∈ OMA.S_mo_215425.posEigenspace V σ₂,
        σ₁ v ∈ OMA.S_mo_215425.posEigenspace V σ₂ := by
      intro v hv
      simp only [OMA.S_mo_215425.posEigenspace, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.id_apply] at hv ⊢
      rw [← hcomm_apply, sub_eq_zero.mp hv, sub_self]
    have hinv_p12 : ∀ v ∈ OMA.S_mo_215425.posEigenspace V (σ₁.comp σ₂),
        σ₁ v ∈ OMA.S_mo_215425.posEigenspace V (σ₁.comp σ₂) := by
      intro v hv
      simp only [OMA.S_mo_215425.posEigenspace, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.id_apply, LinearMap.comp_apply] at hv ⊢
      have heq : σ₁ (σ₂ v) = v := sub_eq_zero.mp hv
      have h12 : σ₁ (σ₂ (σ₁ v)) = σ₁ v := by
        rw [← hcomm_apply, heq]
      rw [h12, sub_self]
    have htot := finrank_involution σ₁ hσ₁
    have hp1 := finrank_commuting_split (OMA.S_mo_215425.posEigenspace V σ₁) σ₂ hσ₂ hinv_p1
    have hn1 := finrank_commuting_split (OMA.S_mo_215425.negEigenspace V σ₁) σ₂ hσ₂ hinv_n1
    have hp2 := finrank_commuting_split (OMA.S_mo_215425.posEigenspace V σ₂) σ₁ hσ₁ hinv_p2
    have h12 := finrank_commuting_split
      (OMA.S_mo_215425.posEigenspace V (σ₁.comp σ₂)) σ₁ hσ₁ hinv_p12
    have h_p12_pos : OMA.S_mo_215425.posEigenspace V (σ₁.comp σ₂) ⊓ OMA.S_mo_215425.posEigenspace V σ₁ =
        OMA.S_mo_215425.posEigenspace V σ₁ ⊓ OMA.S_mo_215425.posEigenspace V σ₂ := by
      ext v
      simp only [Submodule.mem_inf, OMA.S_mo_215425.posEigenspace, LinearMap.mem_ker,
        LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
      constructor
      · rintro ⟨h12v, h1v⟩
        have h1 : σ₁ v = v := sub_eq_zero.mp h1v
        have h2 : σ₂ v = v := by
          have := sub_eq_zero.mp h12v
          rw [hcomm_apply, h1] at this
          exact this
        exact ⟨sub_eq_zero.mpr h1, sub_eq_zero.mpr h2⟩
      · rintro ⟨h1v, h2v⟩
        have h1 : σ₁ v = v := sub_eq_zero.mp h1v
        have h2 : σ₂ v = v := sub_eq_zero.mp h2v
        exact ⟨by rw [h2, h1, sub_self], sub_eq_zero.mpr h1⟩
    have h_p12_neg : OMA.S_mo_215425.posEigenspace V (σ₁.comp σ₂) ⊓ OMA.S_mo_215425.negEigenspace V σ₁ =
        OMA.S_mo_215425.negEigenspace V σ₁ ⊓ OMA.S_mo_215425.negEigenspace V σ₂ := by
      ext v
      simp only [Submodule.mem_inf, OMA.S_mo_215425.posEigenspace, OMA.S_mo_215425.negEigenspace,
        LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.comp_apply]
      constructor
      · rintro ⟨h12v, h1v⟩
        have h1 : σ₁ v = -v := eq_neg_of_add_eq_zero_left h1v
        have h2 : σ₂ v = -v := by
          have := sub_eq_zero.mp h12v
          rw [hcomm_apply, h1, map_neg] at this
          exact neg_eq_iff_eq_neg.mp this
        exact ⟨h1v, by rw [h2, neg_add_cancel]⟩
      · rintro ⟨h1v, h2v⟩
        have h1 : σ₁ v = -v := eq_neg_of_add_eq_zero_left h1v
        have h2 : σ₂ v = -v := eq_neg_of_add_eq_zero_left h2v
        exact ⟨by rw [h2, map_neg, h1, neg_neg, sub_self], h1v⟩
    have h_p2_comm_pos : OMA.S_mo_215425.posEigenspace V σ₂ ⊓ OMA.S_mo_215425.posEigenspace V σ₁ =
        OMA.S_mo_215425.posEigenspace V σ₁ ⊓ OMA.S_mo_215425.posEigenspace V σ₂ := inf_comm _ _
    have h_p2_comm_neg : OMA.S_mo_215425.posEigenspace V σ₂ ⊓ OMA.S_mo_215425.negEigenspace V σ₁ =
        OMA.S_mo_215425.negEigenspace V σ₁ ⊓ OMA.S_mo_215425.posEigenspace V σ₂ := inf_comm _ _
    rw [h_p12_pos, h_p12_neg] at h12
    rw [h_p2_comm_pos, h_p2_comm_neg] at hp2
    constructor <;> omega
