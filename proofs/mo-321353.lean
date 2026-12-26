import OMAStatements.S_mo_321353

open OMA.S_mo_321353

theorem OMA.solution : type_of% @OMA.S_mo_321353.main := by
  refine ⟨?_, ?_⟩
  · intro H _ _ γ x y hsq hsym
    have hp : ∀ z : H, projP γ z = (1 / 2 : ℂ) • (z + γ z) := fun z => rfl
    have hm : ∀ z : H, projM γ z = (1 / 2 : ℂ) • (z - γ z) := fun z => rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun ho => ?_⟩
    iterate 5
      simp only [hp, hm, map_smul, map_add, map_sub, hsq]
      module
    · simp only [hp, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hsym]
      simp [map_ofNat]
    · simp only [hm, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, hsym]
      simp [map_ofNat]
    have hg : ‖γ x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h := congrArg RCLike.re (show inner ℂ (γ x) (γ x) = inner ℂ x x by rw [hsym, hsq])
      rwa [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h
    have hr : RCLike.re (inner ℂ x (γ x)) = 0 := by rw [← hsym, ho, map_zero]
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hM : ‖projM γ x‖ ^ 2 = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
      rw [hm, norm_smul, mul_pow, h12, norm_sub_sq (𝕜 := ℂ) x (γ x), hg, hr]
      ring
    have hP : ‖projP γ x‖ ^ 2 = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
      rw [hp, norm_smul, mul_pow, h12, norm_add_sq (𝕜 := ℂ) x (γ x), hg, hr]
      ring
    exact ⟨hM, hP, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hP.trans hM.symm)⟩
  · intro ξ f g hξ
    dsimp only
    have hz : ((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) ≠ 0 := by
      intro hz
      have hre := congrArg Complex.re hz
      have him := congrArg Complex.im hz
      simp at hre him
      apply hξ; ext i; fin_cases i
      exacts [hre, him]
    refine ⟨?_, ?_, hz, (fun hpM => ⟨hpM, ?_, ?_, ?_⟩) ?_⟩
    · intro x; ext i; fin_cases i <;> simp [chiral2] <;> ring_nf <;> simp [Complex.I_sq]
    · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, chiral2, dSym]
      ring
    · ext i; fin_cases i
      · change (1 / 2 : ℂ) * ((ξ 0 : ℂ) * 1 - -(Complex.I * ((ξ 1 : ℂ) * 1))) =
            (((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) / 2) * 1
        ring
      · change (1 / 2 : ℂ) * ((ξ 1 : ℂ) * 1 - Complex.I * ((ξ 0 : ℂ) * 1)) =
            (((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) / 2) * (-Complex.I)
        simp only [mul_one, mul_neg, mul_add, div_mul_eq_mul_div]
        ring_nf; simp [Complex.I_sq]; ring
    · ext i; fin_cases i
      · change (1 / 2 : ℂ) * ((ξ 0 : ℂ) * 1 + -(Complex.I * ((ξ 1 : ℂ) * 1))) =
            (star ((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) / 2) * 1
        simp [Complex.star_def]; ring
      · change (1 / 2 : ℂ) * ((ξ 1 : ℂ) * 1 + Complex.I * ((ξ 0 : ℂ) * 1)) =
            (star ((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) / 2) * Complex.I
        simp [Complex.star_def]
        ring_nf; simp [Complex.I_sq]; ring
    · rw [hpM, smul_smul]
      congr 1; field_simp
    · rw [norm_div, Complex.star_def, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hz)]
