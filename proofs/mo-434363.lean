import OMAStatements.S_mo_434363

open OMA.S_mo_434363

theorem OMA.solution : type_of% @OMA.S_mo_434363.main := by
  constructor
  · intro ω₁ ω₂ h₁ hpos
    let t := ω₂ / ω₁
    have ht : t * ω₁ = ω₂ := by
      dsimp [t]
      exact div_mul_cancel₀ _ h₁
    have hi : ∀ x y : ℝ, (x : ℂ) * ω₁ + (y : ℂ) * ω₂ = 0 → x = 0 ∧ y = 0 := by
      intro x y h
      have he : ((x : ℂ) + (y : ℂ) * t) * ω₁ = 0 := by
        calc
          _ = (x : ℂ) * ω₁ + (y : ℂ) * (t * ω₁) := by ring
          _ = 0 := by rwa [ht]
      have hz := (mul_eq_zero.mp he).resolve_right h₁
      have him := congrArg Complex.im hz
      simp [Complex.add_im, Complex.mul_im] at him
      have hy : y = 0 := him.resolve_right (ne_of_gt hpos)
      subst y
      simp at hz
      exact ⟨hz, rfl⟩
    refine ⟨hi, ?_⟩
    intro γ
    let a := γ.1 0 0
    let b := γ.1 0 1
    let c := γ.1 1 0
    let d := γ.1 1 1
    change ((c : ℂ) * ω₂ + (d : ℂ) * ω₁) ≠ 0 ∧
      0 < (((a : ℂ) * ω₂ + (b : ℂ) * ω₁) / ((c : ℂ) * ω₂ + (d : ℂ) * ω₁)).im ∧ _
    have hdet : a * d - b * c = 1 := by
      have hγ : γ.1.det = 1 := γ.2
      rw [Matrix.det_fin_two] at hγ
      exact hγ
    have hdetR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by
      exact_mod_cast hdet
    have hdetC : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) = 1 := by
      exact_mod_cast hdet
    have hn : (c : ℂ) * ω₂ + (d : ℂ) * ω₁ ≠ 0 := by
      intro hz
      have hh := hi (d : ℝ) (c : ℝ) (by simpa [add_comm] using hz)
      simp [hh.1, hh.2] at hdetR
    refine ⟨hn, ?_, ?_⟩
    · have hden : (c : ℂ) * t + (d : ℂ) ≠ 0 := by
        intro hz
        apply hn
        calc
          _ = ((c : ℂ) * t + (d : ℂ)) * ω₁ := by rw [add_mul, mul_assoc, ht]
          _ = 0 := by simp [hz]
      have he :
          ((a : ℂ) * ω₂ + (b : ℂ) * ω₁) / ((c : ℂ) * ω₂ + (d : ℂ) * ω₁) =
            ((a : ℂ) * t + (b : ℂ)) / ((c : ℂ) * t + (d : ℂ)) := by
        apply (div_eq_div_iff hn hden).2
        rw [← ht]
        ring
      rw [he, Complex.div_im, ← sub_div]
      apply div_pos _ (Complex.normSq_pos.mpr hden)
      have him :
          (((a : ℂ) * t + (b : ℂ)).im * ((c : ℂ) * t + (d : ℂ)).re -
            ((a : ℂ) * t + (b : ℂ)).re * ((c : ℂ) * t + (d : ℂ)).im) = t.im := by
        simp [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re]
        linear_combination t.im * hdetR
      rwa [him]
    · intro m n
      refine ⟨a * m - b * n, d * n - c * m, ?_⟩
      change _ = _ * ((c : ℂ) * ω₂ + (d : ℂ) * ω₁) +
        _ * ((a : ℂ) * ω₂ + (b : ℂ) * ω₁)
      push_cast
      linear_combination (-((m : ℂ) * ω₁ + (n : ℂ) * ω₂)) * hdetC
  · intro a b c d z w h hz hw
    have hC : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) = 1 := by
      exact_mod_cast h
    constructor
    · rw [div_sub_div _ _ hz hw]
      congr 1
      linear_combination (z - w) * hC
    · have ha : HasDerivAt (fun u : ℂ ↦ (a : ℂ) * u + (b : ℂ)) (a : ℂ) z := by
        simpa using (((hasDerivAt_id z).const_mul (a : ℂ)).add_const (b : ℂ))
      have hc : HasDerivAt (fun u : ℂ ↦ (c : ℂ) * u + (d : ℂ)) (c : ℂ) z := by
        simpa using (((hasDerivAt_id z).const_mul (c : ℂ)).add_const (d : ℂ))
      have hnum : (a : ℂ) * ((c : ℂ) * z + (d : ℂ)) -
          ((a : ℂ) * z + (b : ℂ)) * (c : ℂ) = 1 := by
        linear_combination hC
      have hq := ha.div hc hz
      rw [hnum, one_div] at hq
      first | exact hq | with_unfolding_all exact hq
