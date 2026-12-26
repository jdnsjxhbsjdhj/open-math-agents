import OMAStatements.S_mo_111199

open OMA.S_mo_111199

theorem OMA.solution : type_of% @OMA.S_mo_111199.main := by
  intro ζ χ hconj hfe s hs h1s
  let c := starRingEnd ℂ
  have h1c : ∀ w : ℂ, 1 - c w = c (1 - w) := by
    intro w
    simp [c, map_sub, map_one]
  have hgm_conj : ∀ w : ℂ, gMinus ζ (c w) = -gMinus ζ w := by
    intro w
    unfold gMinus
    simp only [c, starRingEnd_self_apply]
    ring
  have hgm_sym : ∀ w : ℂ, ζ w ≠ 0 → ζ (1 - w) ≠ 0 → (gMinus ζ w = 0 ↔ ζ (c w) * ζ (1 - c w) = ζ (1 - w) * ζ w) := by
    intro w hw h1w
    have hcw : ζ (c w) ≠ 0 := by rw [hconj w]; exact (map_ne_zero c).mpr hw
    have h1cw : ζ (1 - c w) ≠ 0 := by rw [h1c w, hconj (1 - w)]; exact (map_ne_zero c).mpr h1w
    unfold gMinus
    rw [sub_eq_zero, div_eq_div_iff h1w h1cw]
    dsimp only [c]
    rw [mul_comm (ζ w) (ζ (1 - w))]
  have hgm_c : gMinus ζ (c s) = 0 ↔ gMinus ζ s = 0 := by
    rw [hgm_conj s, neg_eq_zero]
  have hgm_1 : gMinus ζ (1 - s) = 0 ↔ gMinus ζ s = 0 := by
    have h1s' : ζ (1 - (1 - s)) ≠ 0 := by simpa using hs
    rw [hgm_sym (1 - s) h1s h1s', hgm_sym s hs h1s]
    have hsub : 1 - (1 - s) = s := by ring
    have hcsub : c (1 - s) = 1 - c s := (h1c s).symm
    have h1csub : 1 - c (1 - s) = c s := by simp [c, map_sub, map_one]
    rw [hsub, h1csub, hcsub]
    constructor <;> intro h <;> linear_combination h
  have hgm_1c : gMinus ζ (1 - c s) = 0 ↔ gMinus ζ s = 0 := by
    rw [h1c s, hgm_conj (1 - s), neg_eq_zero, hgm_1]
  have hnorm_z : ‖ζ (c s) / ζ (1 - s)‖ = ‖χ s‖ := by
    rw [norm_div, hconj s, Complex.norm_conj, ← norm_div]
    have hdiv : ζ s / ζ (1 - s) = χ s := by
      rw [hfe s, mul_div_cancel_right₀ _ h1s]
    rw [hdiv]
  have hpara : ‖gPlus ζ s‖ ^ 2 + ‖gMinus ζ s‖ ^ 2 = 4 * ‖χ s‖ ^ 2 := by
    set z : ℂ := ζ (c s) / ζ (1 - s)
    have hcz : c z = ζ s / ζ (1 - c s) := by
      dsimp only [z]
      rw [map_div₀, ← hconj (c s), ← hconj (1 - s)]
      simp [c]
    have hp : gPlus ζ s = z + c z := by unfold gPlus; rw [hcz]
    have hm : gMinus ζ s = z - c z := by unfold gMinus; rw [hcz]
    rw [hp, hm, ← hnorm_z]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, c]
    ring
  refine ⟨hpara, ?_, ?_, hgm_c, hgm_1, hgm_1c⟩
  · constructor
    · intro h
      have hsq : ‖gPlus ζ s‖ ^ 2 = (2 * ‖χ s‖) ^ 2 := by
        rw [h, norm_zero] at hpara
        linarith
      nlinarith [norm_nonneg (gPlus ζ s), norm_nonneg (χ s)]
    · intro h
      have hsq : ‖gMinus ζ s‖ ^ 2 = 0 := by
        rw [h] at hpara
        linarith
      have h0 : ‖gMinus ζ s‖ = 0 := by nlinarith [norm_nonneg (gMinus ζ s)]
      exact norm_eq_zero.mp h0
  · intro hre
    have h1 : 1 - s = c s := by
      apply Complex.ext
      · simp [c]; linarith
      · simp [c]
    have h2 : 1 - c s = s := by
      rw [← h1]; ring
    have h1s_eq : ζ (c s) / ζ (1 - s) = 1 := by
      rw [← h1, div_self h1s]
    have h2s_eq : ζ s / ζ (1 - c s) = 1 := by
      rw [h2, div_self hs]
    constructor
    · unfold gMinus; rw [h1s_eq, h2s_eq]; norm_num
    · unfold gPlus; rw [h1s_eq, h2s_eq]; norm_num
