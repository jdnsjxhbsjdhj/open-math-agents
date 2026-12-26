import OMAStatements.S_mo_410320

-- Problem: mo-410320
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_410320

private theorem disc_identity (R : Type) [CommRing R] (A B x : R) :
    (3 * x ^ 2 + 4 * A) * (3 * x ^ 2 + A) ^ 2 -
      27 * (x ^ 3 + A * x - B) * (x ^ 3 + A * x + B) =
      weierstrassDiscFactor A B := by
  unfold weierstrassDiscFactor
  ring

private theorem doubling_dvd (R : Type) [CommRing R] (A B x y x2 : R)
    (hy : y ^ 2 = x ^ 3 + A * x + B)
    (hx : 4 * y ^ 2 * (x2 + 2 * x) = (3 * x ^ 2 + A) ^ 2) :
    y ^ 2 ∣ weierstrassDiscFactor A B := by
  rw [← disc_identity R A B x, ← hx, ← hy]
  refine ⟨(3 * x ^ 2 + 4 * A) * 4 * (x2 + 2 * x) - 27 * (x ^ 3 + A * x - B), ?_⟩
  ring

private theorem denominator_eq (A B u w v s : ℤ)
    (hw : 0 < w) (hs : 0 < s) (hu : Int.gcd u w = 1) (hv : Int.gcd v s = 1)
    (he : (u ^ 3 + A * u * w ^ 2 + B * w ^ 3) * s ^ 2 = v ^ 2 * w ^ 3) :
    w ^ 3 = s ^ 2 := by
  have hx : IsCoprime (u ^ 3 + A * u * w ^ 2 + B * w ^ 3) (w ^ 3) := by
    rw [show u ^ 3 + A * u * w ^ 2 + B * w ^ 3 =
      u ^ 3 + w * (A * u * w + B * w ^ 2) by ring]
    exact ((Int.isCoprime_iff_gcd_eq_one.mpr hu).pow_left.add_mul_left_left _).pow_right
  have hy : IsCoprime (v ^ 2) (s ^ 2) := (Int.isCoprime_iff_gcd_eq_one.mpr hv).pow
  apply Int.dvd_antisymm (by positivity) (by positivity)
  · apply hx.symm.dvd_of_dvd_mul_left
    rw [he]
    exact dvd_mul_left _ _
  · apply hy.symm.dvd_of_dvd_mul_left
    rw [← he]
    exact dvd_mul_left _ _

private theorem integral_root (A B : ℤ) (r : ℚ)
    (h : r ^ 3 + (A : ℚ) * r + (B : ℚ) = 0) : ∃ n : ℤ, r = n := by
  have hd : 0 < (r.den : ℤ) := by exact_mod_cast r.den_pos
  have hc : Int.gcd r.num r.den = 1 := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact r.reduced
  have he : r.num ^ 3 + A * r.num * (r.den : ℤ) ^ 2 + B * (r.den : ℤ) ^ 3 = 0 := by
    have hn : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    rw [← r.num_div_den] at h
    field_simp at h
    have cleared : (r.num : ℚ) ^ 3 + A * (r.num : ℚ) * r.den ^ 2 + B * (r.den : ℚ) ^ 3 = 0 := by
      linear_combination h
    exact_mod_cast cleared
  have hp := denominator_eq A B r.num r.den 0 1 hd (by decide) hc (by decide)
    (by simp [he])
  have h1 : (r.den : ℤ) = 1 := by
    apply (pow_left_inj₀ hd.le (by decide) (show 3 ≠ 0 by decide)).mp
    simpa using hp
  have hden : r.den = 1 := by exact_mod_cast h1
  exact ⟨r.num, by simpa [hden] using r.num_div_den.symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_410320.main := by
  exact ⟨disc_identity, doubling_dvd, integral_root, denominator_eq⟩
