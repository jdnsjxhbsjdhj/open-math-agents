import OMAStatements.S_mo_82131

open OMA.S_mo_82131

namespace OMA.P82131

theorem fin_even (B q m : ℤ) (h1 : B = 8 * q + 5) (h2 : B = 2 * m) : False := by omega

theorem fin_odd (B q t : ℤ) (h1 : B = 8 * q + 5) (h2 : B = 8 * t + 1 ∨ B = 3 * (8 * t + 1)) : False := by
  omega

theorem even_case (D Q S R : ℤ) (h1 : D = 8 * Q + 5 * S) (h2 : S = 16 * R ∨ S = 8 * R + 1)
    (hu : D = 1 ∨ D = -1) : False := by omega

theorem mod8 (c q : ℤ) (h : c = 8 * q + 1) : c % 8 = 1 := by omega

/-- There are no integers `x`, `y` with `x` congruent to 1 modulo 8 and `x^3 - y^2 = 1728` or `-1728`. -/
theorem core (x y e : ℤ) (he : e = 12 ∨ e = -12) (hx : x % 8 = 1) (h : x ^ 3 - y ^ 2 = e ^ 3) : False := by
  have he2 : e ^ 2 = 144 := by rcases he with rfl | rfl <;> norm_num
  have hAB : (x - e) * (x ^ 2 + e * x + 144) = y ^ 2 := by linear_combination h - (x - e) * he2
  have hB8 : ∃ q : ℤ, x ^ 2 + e * x + 144 = 8 * q + 5 := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, x = 8 * k + 1 := ⟨x / 8, by omega⟩
    rcases he with rfl | rfl
    · exact ⟨8 * k ^ 2 + 14 * k + 19, by rw [hk]; ring⟩
    · exact ⟨8 * k ^ 2 - 10 * k + 16, by rw [hk]; ring⟩
  obtain ⟨q, hq⟩ := hB8
  have hBpos : 0 < x ^ 2 + e * x + 144 := by nlinarith [sq_nonneg (2 * x + e)]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hBpos.le
  obtain ⟨a, b, hab, hsf⟩ := Nat.sq_mul_squarefree n
  have hBab : x ^ 2 + e * x + 144 = (b : ℤ) ^ 2 * (a : ℤ) := by
    rw [hn, ← hab]; push_cast; ring
  have hb0 : (b : ℤ) ≠ 0 := by
    intro hb
    rw [hBab, hb] at hBpos
    simp at hBpos
  have ha0 : a ≠ 0 := by
    intro ha
    rw [hBab, ha] at hBpos
    simp at hBpos
  have hdiv : (b : ℤ) ∣ y := by
    have h2 : (b : ℤ) ^ 2 ∣ y ^ 2 := ⟨(x - e) * (a : ℤ), by rw [← hAB, hBab]; ring⟩
    exact (Int.pow_dvd_pow_iff two_ne_zero).1 h2
  obtain ⟨z, hyz⟩ := hdiv
  have hz : z ^ 2 = (x - e) * (a : ℤ) := by
    have h3 : (b : ℤ) ^ 2 * z ^ 2 = (b : ℤ) ^ 2 * ((x - e) * (a : ℤ)) := by
      have h4 := hAB
      rw [hBab, hyz] at h4
      linear_combination -h4
    exact mul_left_cancel₀ (pow_ne_zero 2 hb0) h3
  -- the only prime that can divide `a` is 3
  have hp3 : ∀ p : ℕ, p.Prime → p ∣ a → p = 3 := by
    intro p hp hpa
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    obtain ⟨a', ha'⟩ := hpa
    have hpz : (p : ℤ) ∣ z := by
      apply hpi.dvd_of_dvd_pow (n := 2)
      rw [hz, ha']
      exact ⟨(x - e) * (a' : ℤ), by push_cast; ring⟩
    obtain ⟨z', hz'⟩ := hpz
    have h2 : (p : ℤ) * z' ^ 2 = (x - e) * (a' : ℤ) := by
      have h3 : (p : ℤ) * ((p : ℤ) * z' ^ 2) = (p : ℤ) * ((x - e) * (a' : ℤ)) := by
        have h4 := hz
        rw [hz', ha'] at h4
        push_cast at h4
        linear_combination h4
      exact mul_left_cancel₀ hpi.ne_zero h3
    have hpa' : ¬ (p ∣ a') := by
      rintro ⟨c, hc⟩
      have h5 : IsUnit p := hsf p ⟨c, by rw [ha', hc]; ring⟩
      exact hp.one_lt.ne' (Nat.isUnit_iff.1 h5)
    have hpA : (p : ℤ) ∣ x - e := by
      have h5 : (p : ℤ) ∣ (x - e) * (a' : ℤ) := ⟨z' ^ 2, h2.symm⟩
      rcases hpi.dvd_or_dvd h5 with h6 | h6
      · exact h6
      · exact absurd (Int.natCast_dvd_natCast.1 h6) hpa'
    have hpB : (p : ℤ) ∣ x ^ 2 + e * x + 144 := by
      rw [hBab, ha']
      exact ⟨(b : ℤ) ^ 2 * (a' : ℤ), by push_cast; ring⟩
    have hp432 : (p : ℤ) ∣ ((432 : ℕ) : ℤ) := by
      have h5 : (((432 : ℕ) : ℤ)) = (x ^ 2 + e * x + 144) - (x - e) * (x + 2 * e) := by
        push_cast
        linear_combination (-2 : ℤ) * he2
      rw [h5]
      exact dvd_sub hpB (Dvd.dvd.mul_right hpA _)
    have hpn : p ∣ 432 := Int.natCast_dvd_natCast.1 hp432
    have h432 : p ∣ 2 ^ 4 * 3 ^ 3 := by
      rw [show (2 ^ 4 * 3 ^ 3 : ℕ) = 432 by norm_num]
      exact hpn
    rcases (Nat.Prime.dvd_mul hp).1 h432 with h6 | h6
    · have h7 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h6)
      exfalso
      rw [h7] at hpB
      obtain ⟨c, hc⟩ := hpB
      push_cast at hc
      exact fin_even _ _ _ hq hc
    · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h6)
  have ha13 : a = 1 ∨ a = 3 := by
    by_cases h1 : a = 1
    · exact Or.inl h1
    · right
      obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd h1
      have hp' : p = 3 := hp3 p hp hpa
      rw [hp'] at hpa
      obtain ⟨a', ha'⟩ := hpa
      by_cases h2 : a' = 1
      · rw [ha', h2]
      · exfalso
        obtain ⟨r, hr, hra⟩ := Nat.exists_prime_and_dvd h2
        have hr' : r = 3 := hp3 r hr (ha' ▸ Dvd.dvd.mul_left hra 3)
        rw [hr'] at hra
        obtain ⟨c, hc⟩ := hra
        have h5 : IsUnit 3 := hsf 3 ⟨c, by rw [ha', hc]; ring⟩
        exact absurd (Nat.isUnit_iff.1 h5) (by norm_num)
  obtain ⟨c, hc | hc⟩ := Int.even_or_odd' (b : ℤ)
  · have h5 : x ^ 2 + e * x + 144 = 2 * (2 * c ^ 2 * (a : ℤ)) := by rw [hBab, hc]; ring
    exact fin_even _ _ _ hq h5
  · obtain ⟨t, ht⟩ := Int.even_mul_succ_self c
    have hb2 : (b : ℤ) ^ 2 = 8 * t + 1 := by rw [hc]; linear_combination 4 * ht
    rcases ha13 with h1 | h1
    · have h5 : x ^ 2 + e * x + 144 = 8 * t + 1 := by rw [hBab, hb2, h1]; push_cast; ring
      exact fin_odd _ _ _ hq (Or.inl h5)
    · have h5 : x ^ 2 + e * x + 144 = 3 * (8 * t + 1) := by rw [hBab, hb2, h1]; push_cast; ring
      exact fin_odd _ _ _ hq (Or.inr h5)

theorem no_unit (W : WeierstrassCurve ℤ) : ¬ IsUnit W.Δ := by
  intro hu
  rw [Int.isUnit_iff] at hu
  have hc := W.c_relation
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' W.a₁
  · -- `a₁` even: the discriminant is 0 or 5 modulo 8
    have hΔ : W.Δ = 8 * (-2 * (k ^ 2 + W.a₂) ^ 2 *
          (4 * k ^ 2 * W.a₆ + 4 * W.a₂ * W.a₆ - 2 * k * W.a₃ * W.a₄ + W.a₂ * W.a₃ ^ 2 - W.a₄ ^ 2)
          - 8 * (W.a₄ + k * W.a₃) ^ 3
          + 9 * (k ^ 2 + W.a₂) * (W.a₄ + k * W.a₃) * (W.a₃ ^ 2 + 4 * W.a₆)
          - 4 * (W.a₃ ^ 2 + 4 * W.a₆) ^ 2) + 5 * (W.a₃ ^ 2 + 4 * W.a₆) ^ 2 := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      rw [hk]; ring
    obtain ⟨t, ht | ht⟩ := Int.even_or_odd' W.a₃
    · have hS : (W.a₃ ^ 2 + 4 * W.a₆) ^ 2 = 16 * (t ^ 2 + W.a₆) ^ 2 := by rw [ht]; ring
      exact even_case _ _ _ _ hΔ (Or.inl hS) hu
    · have hS : (W.a₃ ^ 2 + 4 * W.a₆) ^ 2 =
          8 * (2 * (t ^ 2 + t + W.a₆) ^ 2 + (t ^ 2 + t + W.a₆)) + 1 := by rw [ht]; ring
      exact even_case _ _ _ _ hΔ (Or.inr hS) hu
  · -- `a₁` odd: `c₄` is 1 modulo 8
    have hc4 : W.c₄ = 8 * (2 * (k ^ 2 + k + W.a₂) ^ 2 + (k ^ 2 + k + W.a₂)
          - 3 * (2 * W.a₄ + (2 * k + 1) * W.a₃)) + 1 := by
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      rw [hk]; ring
    have hx : W.c₄ % 8 = 1 := mod8 _ _ hc4
    rcases hu with h1 | h1
    · rw [h1] at hc
      exact core W.c₄ W.c₆ 12 (Or.inl rfl) hx (by linear_combination -hc)
    · rw [h1] at hc
      exact core W.c₄ W.c₆ (-12) (Or.inr rfl) hx (by linear_combination -hc)

end OMA.P82131

theorem OMA.solution : type_of% @OMA.S_mo_82131.main := by
  refine ⟨OMA.P82131.no_unit, ⟨⟨0, -1, 1, 0, 0⟩, ?_⟩⟩
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num
