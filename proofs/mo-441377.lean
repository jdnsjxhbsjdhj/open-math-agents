import OMAStatements.S_mo_441377

open OMA.S_mo_441377 HahnSeries

private lemma coeff_mul_of_ge {K : Type*} [Field K] {f g : LaurentSeries K} {a b : ℤ}
    (hf : ∀ i < a, f.coeff i = 0) (hg : ∀ j < b, g.coeff j = 0) :
    (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
  rw [HahnSeries.coeff_mul]
  rw [Finset.sum_eq_single (a, b)]
  · intro p hp hne
    have hsum : p.1 + p.2 = a + b := (Finset.mem_antidiagonal.mp hp).2.2
    by_cases h1 : p.1 < a
    · simp [hf p.1 h1]
    · by_cases h2 : p.2 < b
      · simp [hg p.2 h2]
      · exfalso; apply hne; ext <;> omega
  · intro hnot
    by_cases h1 : f.coeff a = 0
    · simp [h1]
    · by_cases h2 : g.coeff b = 0
      · simp [h2]
      · exfalso; apply hnot
        exact Finset.mem_antidiagonal.mpr ⟨h1, h2, rfl⟩

private lemma coeff_eq_zero_of_lt_orderTop {K : Type*} [Field K] {f : LaurentSeries K} {a n : ℤ}
    (h : f.orderTop ≥ (a : WithTop ℤ)) (hn : n < a) : f.coeff n = 0 := by
  by_contra hne
  have hle : f.orderTop ≤ (n : WithTop ℤ) := HahnSeries.orderTop_le_of_coeff_ne_zero hne
  have : (a : WithTop ℤ) ≤ (n : WithTop ℤ) := le_trans h hle
  have : a ≤ n := WithTop.coe_le_coe.mp this
  omega

theorem OMA.solution : type_of% @OMA.S_mo_441377.main := by
  intro K _
  constructor
  · intro f
    simp [res, laurentDeriv]
  · intro x y ω hx_ord hx_c2 hx_c1 hy_ord hy_c3 hy_c2 hω_ord hω_c0 hω_c1
    have hx_zero : ∀ i < (-2 : ℤ), x.coeff i = 0 := fun i hi => coeff_eq_zero_of_lt_orderTop hx_ord hi
    have hy_zero : ∀ i < (-3 : ℤ), y.coeff i = 0 := fun i hi => coeff_eq_zero_of_lt_orderTop hy_ord hi
    have hω_zero : ∀ i < (0 : ℤ), ω.coeff i = 0 := fun i hi => coeff_eq_zero_of_lt_orderTop hω_ord hi
    have h1 : res K ω = 0 := by
      change ω.coeff (-1) = 0
      exact hω_zero (-1) (by omega)
    have h3 : res K (x * ω) = 0 := by
      change (x * ω).coeff (-1) = 0
      rw [HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = -1 := (Finset.mem_antidiagonal.mp hp).2.2
      by_cases h1 : p.1 < -2
      · simp [hx_zero p.1 h1]
      · by_cases h2 : p.2 < 0
        · simp [hω_zero p.2 h2]
        · have hp1 : p.1 = -2 ∨ p.1 = -1 := by omega
          rcases hp1 with hp1 | hp1
          · have hp2 : p.2 = 1 := by omega
            simp [hp1, hp2, hω_c1]
          · simp [hp1, hx_c1]
    have hx_ne : x ≠ 0 := by
      intro hz; rw [hz] at hx_c2; simp at hx_c2
    have hinv_ord : x⁻¹.orderTop ≥ (2 : ℤ) := by
      have hmul : (x * x⁻¹).orderTop = 0 := by rw [mul_inv_cancel₀ hx_ne]; simp
      have hordx : x.orderTop = (-2 : ℤ) := by
        apply le_antisymm
        · exact HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hx_c2]; exact one_ne_zero)
        · exact hx_ord
      rw [HahnSeries.orderTop_mul, hordx] at hmul
      cases h : x⁻¹.orderTop with
      | top => simp
      | coe k =>
        rw [h] at hmul
        change ((-2 : ℤ) + k : WithTop ℤ) = (0 : ℤ) at hmul
        have : -2 + k = 0 := WithTop.coe_eq_coe.mp hmul
        exact WithTop.coe_le_coe.mpr (by omega)
    have hinv_zero : ∀ i < (2 : ℤ), x⁻¹.coeff i = 0 :=
      fun i hi => coeff_eq_zero_of_lt_orderTop hinv_ord hi
    have hinv_c2 : x⁻¹.coeff 2 = 1 := by
      have h0 : (x * x⁻¹).coeff 0 = 1 := by rw [mul_inv_cancel₀ hx_ne]; simp
      have hmul0 := coeff_mul_of_ge hx_zero hinv_zero
      simp only [show (-2 : ℤ) + 2 = 0 from rfl] at hmul0
      rw [hmul0, hx_c2, one_mul] at h0
      exact h0
    have hyx_zero : ∀ i < (-1 : ℤ), (y * x⁻¹).coeff i = 0 := by
      intro i hi
      rw [HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = i := (Finset.mem_antidiagonal.mp hp).2.2
      by_cases h1 : p.1 < -3
      · simp [hy_zero p.1 h1]
      · have h2 : p.2 < 2 := by omega
        simp [hinv_zero p.2 h2]
    have hyx_c1 : (y * x⁻¹).coeff (-1) = -1 := by
      have hmul := coeff_mul_of_ge hy_zero hinv_zero
      simp only [show (-3 : ℤ) + 2 = -1 from rfl] at hmul
      rw [hmul, hy_c3, hinv_c2, mul_one]
    have h2 : res K (y * x⁻¹ * ω) = -1 := by
      change (y * x⁻¹ * ω).coeff (-1) = -1
      have hmul := coeff_mul_of_ge hyx_zero hω_zero
      simp only [show (-1 : ℤ) + 0 = -1 from rfl] at hmul
      rw [hmul, hyx_c1, hω_c0, mul_one]
    exact ⟨h1, h2, h3⟩
