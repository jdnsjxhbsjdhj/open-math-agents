import OMAStatements.S_mo_214488

open OMA.S_mo_214488

theorem OMA.solution : type_of% @OMA.S_mo_214488.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d z hd hz
    let w : ℂ := (c : ℂ) * z + (d : ℂ)
    have hw : w ≠ 0 := by
      intro h
      have hi := congrArg Complex.im h
      simp [w, Complex.add_im, Complex.mul_im] at hi
      have hc : c = 0 := hi.resolve_right (ne_of_gt hz)
      have hr := congrArg Complex.re h
      simp [w, hc] at hr
      simp [hc, hr] at hd
    have hn : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
    have him : (mobiusR a b c d z).im = z.im / Complex.normSq w := by
      unfold mobiusR
      change (((a : ℂ) * z + (b : ℂ)) / w).im = _
      rw [Complex.div_im]
      congr 1
      simp [w, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      linear_combination z.im * (Complex.normSq ((c : ℂ) * z + (d : ℂ)))⁻¹ * hd
    have hp : 0 < (mobiusR a b c d z).im := him ▸ div_pos hz hn
    refine ⟨hw, him, hp, ?_, ?_⟩
    · have ha : HasDerivAt (fun x : ℂ => (a : ℂ) * x + (b : ℂ)) (a : ℂ) z := by
        simpa using (((hasDerivAt_id z).const_mul (a : ℂ)).add_const (b : ℂ))
      have hc : HasDerivAt (fun x : ℂ => (c : ℂ) * x + (d : ℂ)) (c : ℂ) z := by
        simpa using (((hasDerivAt_id z).const_mul (c : ℂ)).add_const (d : ℂ))
      have hdC : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) = 1 := by
        exact_mod_cast hd
      have hnum : (a : ℂ) * w - ((a : ℂ) * z + (b : ℂ)) * (c : ℂ) = 1 := by
        dsimp [w]
        linear_combination hdC
      have hderiv := ha.div hc hw
      change HasDerivAt (mobiusR a b c d)
        (((a : ℂ) * w - ((a : ℂ) * z + (b : ℂ)) * (c : ℂ)) / w ^ 2) z at hderiv
      rwa [hnum, one_div] at hderiv
    · change ‖(w ^ 2)⁻¹‖ / (mobiusR a b c d z).im = _
      rw [norm_inv, norm_pow, Complex.sq_norm, him]
      field_simp
  · intro lam a b hl ha hb
    have hl2 : 0 < lam ^ 2 := pow_pos hl 2
    refine ⟨?_, ?_⟩
    · congr 2
      field_simp
    · intro hl1 n y hy
      constructor
      · intro h
        have he : (lam ^ 2) ^ n = 1 := by
          apply mul_right_cancel₀ (ne_of_gt hy)
          simpa using h
        have hlog := congrArg Real.log he
        rw [Real.log_zpow, Real.log_one] at hlog
        have hne : Real.log (lam ^ 2) ≠ 0 := by
          intro he0
          have hs : lam ^ 2 = 1 := (Real.log_eq_zero.mp he0).resolve_left
            (ne_of_gt hl2) |>.resolve_right (by linarith)
          apply hl1
          nlinarith [sq_nonneg (lam - 1)]
        exact_mod_cast (mul_eq_zero.mp hlog).resolve_right hne
      · rintro rfl
        simp
  · intro G H X _ _ _ φ x0
    have hker : (∀ g : G, φ g = 1 → g = 1) → Function.Injective φ := by
      intro h g k hg
      have hk : g / k = 1 := h _ (by rw [map_div, hg, div_self'])
      exact div_eq_one.mp hk
    refine ⟨⟨fun h g hg => h (hg.trans φ.map_one.symm), hker⟩, ?_⟩
    intro hf hi g k hg
    change φ g • x0 = φ k • x0 at hg
    apply hi
    have hk : (φ k)⁻¹ * φ g = 1 := hf _ (by
      rw [mul_smul, hg, inv_smul_smul])
    simpa using congrArg (fun h : H => φ k * h) hk
