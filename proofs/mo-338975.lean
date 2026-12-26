import OMAStatements.S_mo_338975

open OMA.S_mo_338975

theorem OMA.solution : type_of% @OMA.S_mo_338975.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ h3 μ
    constructor
    · rintro ⟨x, y, z, hne, hx, hy, hz⟩
      have ex : x ^ 2 = μ * y * z := by
        have := (mul_eq_zero.mp hx).resolve_left h3; linear_combination this
      have ey : y ^ 2 = μ * x * z := by
        have := (mul_eq_zero.mp hy).resolve_left h3; linear_combination this
      have ez : z ^ 2 = μ * x * y := by
        have := (mul_eq_zero.mp hz).resolve_left h3; linear_combination this
      have hxyz : x * y * z ≠ 0 := by
        intro hz0
        rcases mul_eq_zero.mp hz0 with hxy | hzz
        · rcases mul_eq_zero.mp hxy with hxx | hyy
          · have hy0 : y = 0 := by rw [hxx, mul_zero, zero_mul] at ey; exact eq_zero_of_pow_eq_zero ey
            have hz0' : z = 0 := by rw [hxx, mul_zero, zero_mul] at ez; exact eq_zero_of_pow_eq_zero ez
            exact hne.elim (fun h => h hxx) (fun h => h.elim (fun h => h hy0) (fun h => h hz0'))
          · have hx0 : x = 0 := by rw [hyy, mul_zero, zero_mul] at ex; exact eq_zero_of_pow_eq_zero ex
            have hz0' : z = 0 := by rw [hyy, mul_zero] at ez; exact eq_zero_of_pow_eq_zero ez
            exact hne.elim (fun h => h hx0) (fun h => h.elim (fun h => h hyy) (fun h => h hz0'))
        · have hx0 : x = 0 := by rw [hzz, mul_zero] at ex; exact eq_zero_of_pow_eq_zero ex
          have hy0 : y = 0 := by rw [hzz, mul_zero] at ey; exact eq_zero_of_pow_eq_zero ey
          exact hne.elim (fun h => h hx0) (fun h => h.elim (fun h => h hy0) (fun h => h hzz))
      have hprod : (x * y * z) ^ 2 = μ ^ 3 * (x * y * z) ^ 2 := by
        calc (x * y * z) ^ 2 = x ^ 2 * y ^ 2 * z ^ 2 := by ring
          _ = (μ * y * z) * (μ * x * z) * (μ * x * y) := by rw [ex, ey, ez]
          _ = μ ^ 3 * (x * y * z) ^ 2 := by ring
      have hsqne : (x * y * z) ^ 2 ≠ 0 := pow_ne_zero 2 hxyz
      exact (mul_right_cancel₀ hsqne (by rw [one_mul]; exact hprod)).symm
    · intro hμ
      refine ⟨1, 1, μ ^ 2, Or.inl one_ne_zero, ?_, ?_, ?_⟩
      · linear_combination -3 * hμ
      · linear_combination -3 * hμ
      · linear_combination 3 * μ * hμ
  · intro t; ring
  · intro K _ h3 μ hμ
    unfold hesseTau
    have hsub : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ
    field_simp [hsub]
    ring_nf
    field_simp [h3]
  · intro K _ h3 μ hμ hμ3 hτ3
    unfold hesseJ hesseTau
    have hsub : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ
    have hd1 : μ ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr hμ3
    have hd2 : ((μ + 2) / (μ - 1)) ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr hτ3
    rw [div_eq_div_iff (pow_ne_zero 3 hd2) (pow_ne_zero 3 hd1)]
    have h1 : ((μ + 2) / (μ - 1)) ^ 3 * (μ - 1) ^ 3 = (μ + 2) ^ 3 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 3 hsub)]
    have h2 : (((μ + 2) / (μ - 1)) ^ 3 + 8) * (μ - 1) ^ 3 = 9 * μ * (μ ^ 2 - 2 * μ + 4) := by
      rw [add_mul, h1]; ring
    have h3' : (((μ + 2) / (μ - 1)) ^ 3 - 1) * (μ - 1) ^ 3 = 9 * (μ ^ 2 + μ + 1) := by
      rw [sub_mul, h1]; ring
    have hq_ne : μ ^ 2 + μ + 1 ≠ 0 := by
      intro hq
      have hz : (((μ + 2) / (μ - 1)) ^ 3 - 1) * (μ - 1) ^ 3 = 0 := by rw [h3', hq]; simp
      exact mul_ne_zero hd2 (pow_ne_zero 3 hsub) hz
    have hmul_eq : (μ - 1) ^ 12 ≠ 0 := pow_ne_zero 12 hsub
    apply mul_right_cancel₀ hmul_eq
    have hlhs : 27 * ((μ + 2) / (μ - 1)) ^ 3 * (((μ + 2) / (μ - 1)) ^ 3 + 8) ^ 3 *
        (μ ^ 3 - 1) ^ 3 * (μ - 1) ^ 12 =
        27 * (μ + 2) ^ 3 * (9 * μ * (μ ^ 2 - 2 * μ + 4)) ^ 3 * (μ ^ 3 - 1) ^ 3 := by
      calc _ = 27 * (((μ + 2) / (μ - 1)) ^ 3 * (μ - 1) ^ 3) *
              ((((μ + 2) / (μ - 1)) ^ 3 + 8) * (μ - 1) ^ 3) ^ 3 * (μ ^ 3 - 1) ^ 3 := by ring
        _ = 27 * (μ + 2) ^ 3 * (9 * μ * (μ ^ 2 - 2 * μ + 4)) ^ 3 * (μ ^ 3 - 1) ^ 3 := by rw [h1, h2]
    have hrhs : 27 * μ ^ 3 * (μ ^ 3 + 8) ^ 3 * (((μ + 2) / (μ - 1)) ^ 3 - 1) ^ 3 *
        (μ - 1) ^ 12 =
        27 * μ ^ 3 * (μ ^ 3 + 8) ^ 3 * (9 * (μ ^ 2 + μ + 1)) ^ 3 * (μ - 1) ^ 3 := by
      calc _ = 27 * μ ^ 3 * (μ ^ 3 + 8) ^ 3 *
              ((((μ + 2) / (μ - 1)) ^ 3 - 1) * (μ - 1) ^ 3) ^ 3 * (μ - 1) ^ 3 := by ring
        _ = 27 * μ ^ 3 * (μ ^ 3 + 8) ^ 3 * (9 * (μ ^ 2 + μ + 1)) ^ 3 * (μ - 1) ^ 3 := by rw [h3']
    rw [hlhs, hrhs]
    ring
