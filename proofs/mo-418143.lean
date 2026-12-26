import OMAStatements.S_mo_418143

open OMA.S_mo_418143 Complex

namespace O264W

theorem scale_sq (τ : ℂ) (hy : 0 < τ.im) : scale τ ^ 2 * τ.im = 1 := by
  unfold scale
  rw [div_pow, Real.sq_sqrt hy.le]
  field_simp

theorem scale_ne (τ : ℂ) (hy : 0 < τ.im) : scale τ ≠ 0 := by
  intro h
  have := scale_sq τ hy
  rw [h] at this
  simp at this

theorem one_sub_ne (τ : ℂ) (hy : 0 < τ.im) : (1 : ℂ) - I * τ ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

theorem lattice (τ : ℂ) (m n : ℤ) :
    affMap τ ((m : ℂ) + (n : ℂ) * I) = (scale τ : ℂ) * ((m : ℂ) + (n : ℂ) * τ) := by
  simp only [affMap, coefA, coefB, map_add, map_mul, Complex.conj_I,
    map_intCast]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem area (τ : ℂ) (hy : 0 < τ.im) : normSq (coefA τ) - normSq (coefB τ) = 1 := by
  have h := scale_sq τ hy
  simp only [coefA, coefB, Complex.normSq_apply]
  simp
  nlinarith [h]

theorem pullback (A B v : ℂ) :
    normSq (A * v + B * (starRingEnd ℂ) v) =
      (normSq A + normSq B) * normSq v + 2 * (A * (starRingEnd ℂ) B * v ^ 2).re := by
  simp [Complex.normSq_apply, pow_two]
  ring

theorem coefA_ne (τ : ℂ) (hy : 0 < τ.im) : coefA τ ≠ 0 := by
  unfold coefA
  have := scale_ne τ hy
  have := one_sub_ne τ hy
  simp_all

theorem teich_lt (τ : ℂ) (hy : 0 < τ.im) : normSq (teich τ) < 1 := by
  have h := area τ hy
  have hA : 0 < normSq (coefA τ) := Complex.normSq_pos.mpr (coefA_ne τ hy)
  unfold teich beltrami
  rw [Complex.normSq_conj, Complex.normSq_div, div_lt_one hA]
  linarith

theorem w_of_t (t : ℂ) (ht : normSq t < 1) : wolfToTeich (teichToWolf t) = t := by
  set k := normSq t with hk
  have h1 : 0 < 1 - k := by linarith
  have k0 : 0 ≤ k := Complex.normSq_nonneg t
  have hn : normSq (teichToWolf t) = k / (1 - k) ^ 2 := by
    unfold teichToWolf
    rw [Complex.normSq_mul, Complex.normSq_ofReal, ← hk]
    field_simp
  have hs : Real.sqrt (1 + 4 * normSq (teichToWolf t)) = (1 + k) / (1 - k) := by
    rw [hn, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    field_simp
    ring
  unfold wolfToTeich
  rw [hs]
  unfold teichToWolf
  rw [← mul_assoc, ← Complex.ofReal_mul]
  have : 2 / (1 + (1 + k) / (1 - k)) * (1 / (1 - k)) = 1 := by
    field_simp
    ring
  rw [this]
  simp

theorem t_of_w (w : ℂ) : normSq (wolfToTeich w) < 1 ∧ teichToWolf (wolfToTeich w) = w := by
  set s := normSq w with hsdef
  have s0 : 0 ≤ s := Complex.normSq_nonneg w
  set R := Real.sqrt (1 + 4 * s) with hR
  have R1 : 1 ≤ R := by
    rw [hR, Real.one_le_sqrt]
    linarith
  have R2 : R ^ 2 = 1 + 4 * s := by
    rw [hR, Real.sq_sqrt (by linarith)]
  have hn : normSq (wolfToTeich w) = (R - 1) / (R + 1) := by
    unfold wolfToTeich
    rw [Complex.normSq_mul, Complex.normSq_ofReal, ← hsdef, ← hR]
    field_simp
    nlinarith [R2]
  refine ⟨?_, ?_⟩
  · rw [hn, div_lt_one (by linarith)]
    linarith
  · unfold teichToWolf
    rw [hn]
    unfold wolfToTeich
    rw [← hR, ← mul_assoc, ← Complex.ofReal_mul]
    have : 1 / (1 - (R - 1) / (R + 1)) * (2 / (1 + R)) = 1 := by
      field_simp
      ring
    rw [this]
    simp

theorem beltrami_eq (τ : ℂ) (hy : 0 < τ.im) :
    beltrami τ = (1 + I * τ) / (1 - I * τ) := by
  have h1 := scale_ne τ hy
  have h2 := one_sub_ne τ hy
  unfold beltrami coefA coefB
  have h3 : (scale τ : ℂ) ≠ 0 := by exact_mod_cast h1
  field_simp

theorem hopf_eq (τ : ℂ) (hy : 0 < τ.im) : hopf τ = teichToWolf (teich τ) := by
  have h := area τ hy
  have hA := coefA_ne τ hy
  have hAn : normSq (coefA τ) ≠ 0 := by simpa using hA
  have e : 1 - normSq (teich τ) = 1 / normSq (coefA τ) := by
    unfold teich beltrami
    rw [Complex.normSq_conj, Complex.normSq_div]
    field_simp
    linarith
  unfold teichToWolf
  rw [e]
  unfold teich beltrami hopf
  rw [one_div_one_div, map_div₀, ← Complex.mul_conj]
  have hc : (starRingEnd ℂ) (coefA τ) ≠ 0 := by simpa using hA
  field_simp

/-- Inverse of the Teichmuller parametrization (Cayley transform). -/
noncomputable def tinv (t : ℂ) : ℂ := I * (1 - (starRingEnd ℂ) t) / (1 + (starRingEnd ℂ) t)

theorem tinv_im (t : ℂ) (ht : normSq t < 1) : 0 < (tinv t).im := by
  have hu : (1 : ℂ) + (starRingEnd ℂ) t ≠ 0 := by
    intro h
    have : (starRingEnd ℂ) t = -1 := by linear_combination h
    have h2 := congrArg normSq this
    simp at h2
    linarith
  have hpos : 0 < normSq (1 + (starRingEnd ℂ) t) := Complex.normSq_pos.mpr hu
  unfold tinv
  rw [mul_div_assoc, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.div_re]
  rw [← add_div]
  apply div_pos _ hpos
  have : normSq t = t.re * t.re + t.im * t.im := Complex.normSq_apply t
  simp
  nlinarith

theorem teich_bij : Set.BijOn teich {τ : ℂ | 0 < τ.im} {t : ℂ | normSq t < 1} := by
  refine Set.InvOn.bijOn (f' := tinv) ⟨?_, ?_⟩ (fun τ hy => teich_lt τ hy)
    (fun t ht => tinv_im t ht)
  · intro τ hy
    have hy' : 0 < τ.im := hy
    have h2 := one_sub_ne τ hy'
    show tinv (teich τ) = τ
    unfold tinv teich
    rw [Complex.conj_conj, beltrami_eq τ hy']
    have h4 : (1 : ℂ) + (1 + I * τ) / (1 - I * τ) = 2 / (1 - I * τ) := by
      field_simp
      ring
    rw [h4]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  · intro t ht
    have ht' : normSq t < 1 := ht
    have hy := tinv_im t ht'
    have h2 := one_sub_ne (tinv t) hy
    show teich (tinv t) = t
    have hu : (1 : ℂ) + (starRingEnd ℂ) t ≠ 0 := by
      intro h
      have : (starRingEnd ℂ) t = -1 := by linear_combination h
      have h2 := congrArg normSq this
      simp at h2
      linarith
    unfold teich
    rw [beltrami_eq _ hy]
    have e1 : (1 : ℂ) + I * tinv t = 2 * (starRingEnd ℂ) t / (1 + (starRingEnd ℂ) t) := by
      unfold tinv
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    have e2 : (1 : ℂ) - I * tinv t = 2 / (1 + (starRingEnd ℂ) t) := by
      unfold tinv
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [e1, e2]
    field_simp
    simp

end O264W

open O264W in
theorem OMA.solution : type_of% @OMA.S_mo_418143.main := by
  have hT : Set.BijOn teichToWolf {t : ℂ | normSq t < 1} Set.univ :=
    Set.InvOn.bijOn (f' := wolfToTeich)
      ⟨fun t ht => w_of_t t ht, fun w _ => (t_of_w w).2⟩
      (fun _ _ => Set.mem_univ _) (fun w _ => (t_of_w w).1)
  refine ⟨fun τ hy => ⟨lattice τ, area τ hy, fun v => pullback _ _ v, teich_lt τ hy,
    hopf_eq τ hy, ?_⟩, teich_bij, ?_, t_of_w, w_of_t⟩
  · rw [hopf_eq τ hy, w_of_t _ (teich_lt τ hy)]
  · exact (hT.comp teich_bij).congr (fun τ hy => (hopf_eq τ hy).symm)
