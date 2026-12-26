import OMAStatements.S_mo_396847

open OMA.S_mo_396847
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_396847.main := by
  have scale (L : ℝ) (hL : 0 < L) : 0 < 2 * Real.pi / L :=
    div_pos (by positivity) hL
  have cancel (L : ℝ) (hL : 0 < L) : (2 * Real.pi / L) * L = 2 * Real.pi :=
    div_mul_cancel₀ _ hL.ne'
  have rexpArg (L τ t : ℝ) :
      ((((2 * Real.pi / L : ℝ) : ℂ) * ((τ : ℂ) + Complex.I * (t : ℂ)))).re =
        (2 * Real.pi / L) * τ := by
    simp [Complex.mul_re, Complex.add_re]
  have iexpArg (L τ t : ℝ) :
      ((((2 * Real.pi / L : ℝ) : ℂ) * ((τ : ℂ) + Complex.I * (t : ℂ)))).im =
        (2 * Real.pi / L) * t := by
    simp [Complex.mul_im, Complex.add_im]
  have normMap (L τ t : ℝ) : ‖cylMap L τ t‖ = Real.exp (2 * Real.pi / L * τ) := by
    rw [cylMap, Complex.norm_exp, rexpArg]
  have period (L τ₁ t₁ τ₂ t₂ : ℝ) (hL : 0 < L) :
      cylMap L τ₁ t₁ = cylMap L τ₂ t₂ ↔
        τ₁ = τ₂ ∧ ∃ m : ℤ, t₁ - t₂ = (m : ℝ) * L := by
    let a := 2 * Real.pi / L
    have ha : a ≠ 0 := (scale L hL).ne'
    have haL : a * L = 2 * Real.pi := cancel L hL
    rw [cylMap, cylMap, Complex.exp_eq_exp_iff_exists_int]
    constructor
    · rintro ⟨m, hm⟩
      have hr := congrArg Complex.re hm
      have hi := congrArg Complex.im hm
      simp [Complex.sub_re, Complex.mul_re, rexpArg, ← Complex.ofReal_mul, hL.ne'] at hr
      simp [Complex.sub_im, Complex.mul_im, iexpArg, ← Complex.ofReal_mul] at hi
      constructor
      · exact hr
      · refine ⟨m, mul_left_cancel₀ ha ?_⟩
        calc
          a * (t₁ - t₂) = a * t₁ - a * t₂ := by ring
          _ = (m : ℝ) * (2 * Real.pi) := by
            dsimp [a]
            linarith
          _ = a * ((m : ℝ) * L) := by rw [← haL]; ring
    · rintro ⟨rfl, m, hm⟩
      refine ⟨m, Complex.ext ?_ ?_⟩
      · simp [Complex.sub_re, Complex.mul_re, rexpArg, ← Complex.ofReal_mul]
      · simp [Complex.sub_im, Complex.mul_im, iexpArg, ← Complex.ofReal_mul]
        change a * t₁ = a * t₂ + (m : ℝ) * (2 * Real.pi)
        have he : a * (t₁ - t₂) = (m : ℝ) * (2 * Real.pi) := by
          rw [hm, ← haL]
          ring
        linarith
  refine ⟨?_, period, ?_, ?_, ?_, ?_⟩
  · intro L τ t hL
    refine ⟨Complex.exp_ne_zero _, (period L τ (t + L) τ t hL).2 ?_, normMap L τ t⟩
    exact ⟨rfl, 1, by push_cast; ring⟩
  · intro L z hL
    let c : ℂ := ((2 * Real.pi / L : ℝ) : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      exact_mod_cast (scale L hL).ne'
    have hm : HasDerivAt (fun w : ℂ => c * w) c z := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul c
    have hd := hm.cexp
    refine ⟨?_, mul_ne_zero hc (Complex.exp_ne_zero _)⟩
    change HasDerivAt (fun w : ℂ => Complex.exp (c * w)) (c * Complex.exp (c * z)) z
    rw [mul_comm c]
    exact hd
  · intro L t hL
    simp only [normMap]
    exact ⟨Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (scale L hL)),
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (scale L hL))⟩
  · intro w c hc
    rw [Complex.normSq_mul, mul_div_cancel_right₀]
    exact fun h => hc (Complex.normSq_eq_zero.mp h)
  · intro z hz
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    refine ⟨?_, ?_⟩
    · rcases lt_trichotomy ‖z‖ 1 with h | h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rw [norm_inv]
      exact ⟨fun h => ⟨inv_pos.mpr hp, inv_lt_one_of_one_lt₀ h⟩,
        fun h => (inv_lt_one₀ hp).mp h.2⟩
