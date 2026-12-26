import OMAStatements.S_arxiv_1907_09056

open OMA.S_arxiv_1907_09056

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09056.main := by
  intro a c₀ c₁ c₂ b ha hc₂ hb
  rintro ⟨a₀, a₁, _, ha₁, h⟩
  let p := a * (c₀ + c₁ * b)
  let d := a * c₂ * b
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' hc₂.ne') hb
  have heval (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      (p - d * t) ^ 2 * (1 + a₁ * t) = a₀ ^ 2 := by
    have hz := Real.sq_sqrt ht
    have hz' : Real.sqrt t ≤ 1 := by
      by_contra! hgt
      nlinarith [mul_pos (sub_pos.mpr hgt) (show 0 < Real.sqrt t + 1 by linarith)]
    have he := h (Real.sqrt t) ⟨by linarith [Real.sqrt_nonneg t], hz'⟩
    rw [hz] at he
    have hv : 0 < 1 + a₁ * t := by
      rcases ht.eq_or_lt with ht0 | htpos
      · rw [← ht0, mul_zero, add_zero]
        norm_num
      · nlinarith [mul_pos (show 0 < a₁ + 1 by linarith) htpos]
    have he' : (p - d * t) * Real.sqrt (1 + a₁ * t) = a₀ := by
      have hp : p - d * t = a * (c₀ + (c₁ - c₂ * t) * b) := by
        dsimp [p, d]
        ring
      rw [hp, he, div_mul_cancel₀ _ (Real.sqrt_pos.2 hv).ne']
    have hs := congrArg (fun x : ℝ => x ^ 2) he'
    change ((p - d * t) * Real.sqrt (1 + a₁ * t)) ^ 2 = a₀ ^ 2 at hs
    rwa [mul_pow, Real.sq_sqrt hv.le] at hs
  have e₀ := heval 0 (by norm_num) (by norm_num)
  have e₁ := heval (1 / 3) (by norm_num) (by norm_num)
  have e₂ := heval (2 / 3) (by norm_num) (by norm_num)
  have e₃ := heval 1 (by norm_num) (by norm_num)
  have h₃ : d ^ 2 * a₁ = 0 := by
    linear_combination (9 / 2 : ℝ) * (e₃ - 3 * e₂ + 3 * e₁ - e₀)
  have ha₁zero : a₁ = 0 := (mul_eq_zero.mp h₃).resolve_left (pow_ne_zero _ hd)
  rw [ha₁zero] at e₀ e₁ e₂
  apply (pow_ne_zero 2 hd)
  linear_combination (9 / 2 : ℝ) * (e₂ - 2 * e₁ + e₀)
