import OMAReductions.R_mo_213033_R1

open WeierstrassCurve Polynomial

namespace OMA.P_mo_213033_R1_H3

private abbrev Z0 := WithZero (Multiplicative ℤ)

private abbrev E (K : Type) [Field K] [Algebra ℚ K] : WeierstrassCurve.Affine K :=
  ((⟨0, 0, 0, 0, -3⟩ : WeierstrassCurve ℚ).baseChange K).toAffine

private lemma three_not_dvd (K : Type) [Field K] [NumberField K]
    (hd : ∃ k : ℕ, (NumberField.discr K).natAbs = 7 ^ k) :
    ¬ (3 : ℤ) ∣ NumberField.discr K := by
  obtain ⟨k, hk⟩ := hd
  intro h
  have ha : (3 : ℕ) ∣ 7 ^ k := by
    simpa [hk] using Int.natAbs_dvd_natAbs.mpr h
  exact (by decide : ¬ (3 : ℕ) ∣ 7) ((by decide : Nat.Prime 3).dvd_of_dvd_pow ha)

private lemma exp_neg_one_lt_one : WithZero.exp (-1 : ℤ) < (1 : Z0) := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

private lemma no_sq_eq_exp_neg_one (a : Z0) : a ^ 2 ≠ WithZero.exp (-1 : ℤ) := by
  by_cases ha : a = 0
  · subst ha; rw [zero_pow (by decide)]; exact (WithZero.exp_ne_zero).symm
  · intro h
    rw [← WithZero.exp_log ha, ← WithZero.exp_nsmul, WithZero.exp_inj] at h
    have h' : 2 * WithZero.log a = -1 := by simpa [nsmul_eq_mul] using h
    omega

private lemma no_cube_eq_exp_neg_one (a : Z0) : a ^ 3 ≠ WithZero.exp (-1 : ℤ) := by
  by_cases ha : a = 0
  · subst ha; rw [zero_pow (by decide)]; exact (WithZero.exp_ne_zero).symm
  · intro h
    rw [← WithZero.exp_log ha, ← WithZero.exp_nsmul, WithZero.exp_inj] at h
    have h' : 3 * WithZero.log a = -1 := by simpa [nsmul_eq_mul] using h
    omega

private lemma lt_one_imp_le_exp_neg_one {a : Z0} (h : a < 1) : a ≤ WithZero.exp (-1 : ℤ) := by
  by_cases ha : a = 0
  · subst ha; exact bot_le
  · rw [← WithZero.exp_log ha, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [← WithZero.exp_log ha, WithZero.exp_le_exp]
    omega

private lemma eq_exp_neg_one_of_bounds {a : Z0}
    (h1 : WithZero.exp (-2 : ℤ) < a) (h2 : a ≤ WithZero.exp (-1 : ℤ)) :
    a = WithZero.exp (-1 : ℤ) := by
  have ha : a ≠ 0 := by
    intro h0
    rw [h0] at h1
    exact not_lt_of_ge bot_le h1
  rw [← WithZero.exp_log ha, WithZero.exp_lt_exp] at h1
  rw [← WithZero.exp_log ha, WithZero.exp_le_exp] at h2
  rw [← WithZero.exp_log ha, WithZero.exp_inj]
  omega

private lemma le_one_of_sq_le_one {a : Z0} (h : a ^ 2 ≤ 1) : a ≤ 1 := by
  by_cases ha : a = 0
  · subst ha; exact bot_le
  · rw [← WithZero.exp_log ha, ← WithZero.exp_nsmul, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
    have h' : 2 * WithZero.log a ≤ 0 := by simpa [nsmul_eq_mul] using h
    rw [← WithZero.exp_log ha, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega

private lemma exists_valuation_three (K : Type) [Field K] [NumberField K]
    (hd : ¬ (3 : ℤ) ∣ NumberField.discr K) :
    ∃ v : Valuation K Z0,
      v 3 = WithZero.exp (-1 : ℤ) ∧
      (∀ n : ℕ, v (n : K) ≤ 1) ∧
      (∀ n : ℕ, ¬ (3 : ℕ) ∣ n → v (n : K) = 1) := by
  classical
  let O := NumberField.RingOfIntegers K
  have hp : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  let p : Ideal ℤ := Ideal.span {3}
  have : p.IsMaximal := (Ideal.irreducible_iff_isMaximal_span_singleton hp.ne_zero).mp
    hp.irreducible
  have hu : Algebra.IsUnramifiedIn O p :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn K O hp).mp hd
  obtain ⟨P, hP, hPo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := O) p
  have : P.IsMaximal := hP
  have : P.LiesOver p := hPo
  have hmap : p.map (algebraMap ℤ O) = Ideal.span {(3 : O)} := by
    simp [p, Ideal.map_span]
  have hle : p.map (algebraMap ℤ O) ≤ P := by
    rw [Ideal.map_le_iff_le_comap]
    change p ≤ P.under ℤ
    rw [← Ideal.over_def P p]
  have h3map : (3 : O) ∈ p.map (algebraMap ℤ O) :=
    hmap ▸ Ideal.mem_span_singleton_self (3 : O)
  have h3P : (3 : O) ∈ P := hle h3map
  have h3ne : (3 : O) ≠ 0 := by norm_num
  have hPne : P ≠ ⊥ := by
    intro e
    rw [e, Ideal.mem_bot] at h3P
    exact h3ne h3P
  have h3notP2 : (3 : O) ∉ P ^ 2 := by
    intro h3sq
    have hram : p.ramificationIdx' P ≠ 1 :=
      (Ideal.ramificationIdx'_ne_one_iff hle).mpr (by rwa [hmap, Ideal.span_singleton_le_iff_mem])
    apply hram
    have hne : p.map (algebraMap ℤ O) ≠ ⊥ := by
      intro e
      rw [e, Ideal.mem_bot] at h3map
      exact h3ne h3map
    rw [Ideal.ramificationIdx'_eq_ramificationIdx' p P hne]
    exact hu.ramificationIdx_eq_one hPo
  let w : IsDedekindDomain.HeightOneSpectrum O := ⟨P, hP.isPrime, hPne⟩
  refine ⟨w.valuation K, ?_, ?_, ?_⟩
  · have h3eq : (3 : K) = algebraMap O K (3 : O) := (map_ofNat (algebraMap O K) 3).symm
    rw [h3eq, w.valuation_of_algebraMap]
    have hle1 : w.intValuation (3 : O) ≤ WithZero.exp (-1 : ℤ) := by
      have := (w.intValuation_le_pow_iff_mem (3 : O) 1).mpr (by simpa [w] using h3P)
      simpa using this
    have hgt2 : WithZero.exp (-2 : ℤ) < w.intValuation (3 : O) := by
      rw [lt_iff_not_ge]
      intro hle2
      have hmem2 := (w.intValuation_le_pow_iff_mem (3 : O) 2).mp (by simpa using hle2)
      exact h3notP2 hmem2
    exact eq_exp_neg_one_of_bounds hgt2 hle1
  · intro n
    have hneq : (n : K) = algebraMap O K (n : O) := (map_natCast (algebraMap O K) n).symm
    rw [hneq, w.valuation_of_algebraMap]
    exact w.intValuation_le_one (n : O)
  · intro n hn
    have hneq : (n : K) = algebraMap O K (n : O) := (map_natCast (algebraMap O K) n).symm
    rw [hneq, w.valuation_of_algebraMap, w.intValuation_eq_one_iff]
    intro hmem
    have hunder : (n : ℤ) ∈ P.under ℤ := by
      change algebraMap ℤ O (n : ℤ) ∈ P
      simpa using hmem
    rw [← Ideal.over_def P p] at hunder
    have hdvd : (3 : ℤ) ∣ (n : ℤ) := Ideal.mem_span_singleton.mp hunder
    exact hn (Int.ofNat_dvd.mp hdvd)

private lemma eq_of_nonsingular {K : Type} [Field K] [Algebra ℚ K]
    {x y : K} (hxy : (E K).Nonsingular x y) : y ^ 2 = x ^ 3 - 3 := by
  have he := ((Affine.nonsingular_iff x y).mp hxy).1
  have hc := (Affine.equation_iff x y).mp he
  simp [E, WeierstrassCurve.baseChange, WeierstrassCurve.map] at hc
  linear_combination hc

private lemma negY_eq {K : Type} [Field K] [Algebra ℚ K] (x y : K) :
    (E K).negY x y = -y := by
  simp [E, Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map]

private lemma point_val_props {K : Type} [Field K]
    (v : Valuation K Z0) (hv3 : v 3 = WithZero.exp (-1 : ℤ))
    {x y : K} (hxy : y ^ 2 = x ^ 3 - 3) :
    1 ≤ v x ∧ v y ^ 2 = v x ^ 3 ∧ x ≠ 0 ∧ y ≠ 0 ∧
      v (x / y) ≤ 1 ∧ v (1 / y) = v (x / y) ^ 3 ∧
      1 / y = (x / y) ^ 3 - 3 * (1 / y) ^ 3 := by
  have hx1 : 1 ≤ v x := by
    by_contra hlt
    push Not at hlt
    have hxle : v x ≤ WithZero.exp (-1 : ℤ) := lt_one_imp_le_exp_neg_one hlt
    have hx3lt : v (x ^ 3) < v 3 := by
      calc v (x ^ 3) = v x ^ 3 := map_pow v x 3
        _ ≤ WithZero.exp (-1 : ℤ) ^ 3 := pow_le_pow_left' hxle 3
        _ = WithZero.exp (-3 : ℤ) := by
          rw [← WithZero.exp_nsmul]; norm_num
        _ < WithZero.exp (-1 : ℤ) := by rw [WithZero.exp_lt_exp]; omega
        _ = v 3 := hv3.symm
    have hvy2 : v (y ^ 2) = v 3 := by
      rw [hxy, v.map_sub_swap, v.map_sub_eq_of_lt_left hx3lt]
    rw [map_pow, hv3] at hvy2
    exact no_sq_eq_exp_neg_one (v y) hvy2
  have hv3lt : v 3 < v (x ^ 3) := by
    calc v 3 = WithZero.exp (-1 : ℤ) := hv3
      _ < 1 := exp_neg_one_lt_one
      _ = (1 : Z0) ^ 3 := by simp
      _ ≤ v x ^ 3 := pow_le_pow_left' hx1 3
      _ = v (x ^ 3) := (map_pow v x 3).symm
  have hvy2 : v y ^ 2 = v x ^ 3 := by
    have h := (v.map_sub_swap (x ^ 3) 3).trans (v.map_sub_eq_of_lt_right hv3lt)
    rw [← hxy, map_pow, map_pow] at h
    exact h
  have hxne : x ≠ 0 := by
    intro hx0
    rw [hx0, map_zero] at hx1
    exact not_le_of_gt zero_lt_one hx1
  have hyne : y ≠ 0 := by
    intro hy0
    rw [hy0, map_zero, zero_pow (by decide : 2 ≠ 0)] at hvy2
    have hpos : (0 : Z0) < v x ^ 3 := by
      calc (0 : Z0) < 1 := zero_lt_one
        _ = (1 : Z0) ^ 3 := by simp
        _ ≤ v x ^ 3 := pow_le_pow_left' hx1 3
    exact ne_of_lt hpos hvy2
  have hvxne : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hxne
  have hvyne : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hyne
  have hvt2 : v (x / y) ^ 2 ≤ 1 := by
    rw [map_div₀, div_pow, hvy2, pow_succ (v x) 2, div_mul_eq_div_div,
      div_self (pow_ne_zero 2 hvxne), one_div]
    exact inv_le_one_of_one_le₀ hx1
  have hvt1 : v (x / y) ≤ 1 := le_one_of_sq_le_one hvt2
  have hvw : v (1 / y) = v (x / y) ^ 3 := by
    rw [map_div₀, map_one, map_div₀, div_pow, ← hvy2, pow_succ (v y) 2,
      div_mul_eq_div_div, div_self (pow_ne_zero 2 hvyne)]
  have htw : 1 / y = (x / y) ^ 3 - 3 * (1 / y) ^ 3 := by
    field_simp
    linear_combination hxy
  exact ⟨hx1, hvy2, hxne, hyne, hvt1, hvw, htw⟩

private lemma vieta_core {K : Type} [Field K]
    {x1 y1 x2 y2 x3 y3 α β : K}
    (h1 : y1 ^ 2 = x1 ^ 3 - 3)
    (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0) (hy3 : y3 ≠ 0) (hβ : β ≠ 0)
    (hden : 1 - 3 * α ^ 3 ≠ 0)
    (hline1 : α * x1 + β * y1 = 1)
    (hline2 : α * x2 + β * y2 = 1)
    (hline3 : 1 - α * x3 = -β * y3)
    (he1 : x1 + x2 + x3 = α ^ 2 / β ^ 2)
    (he2 : x1 * x2 + x2 * x3 + x3 * x1 = 2 * α / β ^ 2) :
    x3 / y3 - (x1 / y1 + x2 / y2) = -(9 * α ^ 2 * β) / (1 - 3 * α ^ 3) := by
  have hG1 : x1 ^ 3 - (α ^ 2 / β ^ 2) * x1 ^ 2 + (2 * α / β ^ 2) * x1 - (3 + 1 / β ^ 2) = 0 := by
    have hsub : β * y1 = 1 - α * x1 := by linear_combination hline1
    field_simp
    linear_combination -β ^ 2 * h1 + (β * y1 + (1 - α * x1)) * hsub
  have he3 : x1 * x2 * x3 = 3 + 1 / β ^ 2 := by
    linear_combination hG1 - x1 ^ 2 * he1 + x1 * he2
  let c := -β ^ 3 * y1 * y2 * y3
  have hb1 : β * y1 = 1 - α * x1 := by linear_combination hline1
  have hb2 : β * y2 = 1 - α * x2 := by linear_combination hline2
  have hb3 : -β * y3 = 1 - α * x3 := hline3.symm
  have hc1 : c = 1 - 3 * α ^ 3 := by
    have hprod : c = (1 - α * x1) * (1 - α * x2) * (1 - α * x3) := by
      calc c = (β * y1) * (β * y2) * (-β * y3) := by simp only [c]; ring
        _ = (1 - α * x1) * (1 - α * x2) * (1 - α * x3) := by rw [hb1, hb2, hb3]
    have hexp : (1 - α * x1) * (1 - α * x2) * (1 - α * x3) =
        1 - α * (x1 + x2 + x3) + α ^ 2 * (x1 * x2 + x2 * x3 + x3 * x1) - α ^ 3 * (x1 * x2 * x3) := by
      ring
    rw [hprod, hexp, he1, he2, he3]
    field_simp
    ring
  have hc2 : c * (x1 / y1 + x2 / y2 - x3 / y3) = 9 * α ^ 2 * β := by
    have ht1c : c * (x1 / y1) = β * x1 * (1 - α * x2) * (1 - α * x3) := by
      have htmp : c * (x1 / y1) = (β * x1) * (β * y2) * (-β * y3) := by
        simp only [c]; field_simp
      rw [htmp, hb2, hb3]
    have ht2c : c * (x2 / y2) = β * x2 * (1 - α * x1) * (1 - α * x3) := by
      have htmp : c * (x2 / y2) = (β * x2) * (β * y1) * (-β * y3) := by
        simp only [c]; field_simp
      rw [htmp, hb1, hb3]
    have ht3c : c * (-(x3 / y3)) = β * x3 * (1 - α * x1) * (1 - α * x2) := by
      have htmp : c * (-(x3 / y3)) = (β * x3) * (β * y1) * (β * y2) := by
        simp only [c]; field_simp
      rw [htmp, hb1, hb2]
    have hsum : c * (x1 / y1 + x2 / y2 - x3 / y3) =
        β * ((x1 + x2 + x3) - 2 * α * (x1 * x2 + x2 * x3 + x3 * x1) +
          3 * α ^ 2 * (x1 * x2 * x3)) := by
      calc c * (x1 / y1 + x2 / y2 - x3 / y3) =
            c * (x1 / y1) + c * (x2 / y2) + c * (-(x3 / y3)) := by ring
        _ = β * x1 * (1 - α * x2) * (1 - α * x3) + β * x2 * (1 - α * x1) * (1 - α * x3) +
              β * x3 * (1 - α * x1) * (1 - α * x2) := by rw [ht1c, ht2c, ht3c]
        _ = β * ((x1 + x2 + x3) - 2 * α * (x1 * x2 + x2 * x3 + x3 * x1) +
              3 * α ^ 2 * (x1 * x2 * x3)) := by ring
    rw [hsum, he1, he2, he3]
    field_simp
    ring
  rw [eq_div_iff hden]
  rw [hc1] at hc2
  linear_combination -hc2

private lemma vieta_t_identity {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {x1 y1 x2 y2 x3 y3 ℓ : K}
    (h1 : y1 ^ 2 = x1 ^ 3 - 3) (h2 : y2 ^ 2 = x2 ^ 3 - 3)
    (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0) (hy3 : y3 ≠ 0)
    (hnotneg : ¬ (x1 = x2 ∧ y1 = -y2))
    (hℓ : ℓ = if x1 = x2 then (3 * x1 ^ 2) / (2 * y1) else (y1 - y2) / (x1 - x2))
    (hx3 : x3 = ℓ ^ 2 - x1 - x2)
    (hy3def : y3 = -(ℓ * (x3 - x1) + y1))
    (hD : 1 + 3 * ((1 / y2) ^ 2 + (1 / y1) * (1 / y2) + (1 / y1) ^ 2) ≠ 0)
    (hden : 1 - 3 * (((x2 / y2) ^ 2 + (x1 / y1) * (x2 / y2) + (x1 / y1) ^ 2) /
        (1 + 3 * ((1 / y2) ^ 2 + (1 / y1) * (1 / y2) + (1 / y1) ^ 2))) ^ 3 ≠ 0) :
    let t1 := x1 / y1
    let w1 := 1 / y1
    let t2 := x2 / y2
    let w2 := 1 / y2
    let α := (t2 ^ 2 + t1 * t2 + t1 ^ 2) / (1 + 3 * (w2 ^ 2 + w1 * w2 + w1 ^ 2))
    let β := w1 - α * t1
    x3 / y3 - (t1 + t2) = -(9 * α ^ 2 * β) / (1 - 3 * α ^ 3) := by
  intro t1 w1 t2 w2 α β
  set D := 1 + 3 * (w2 ^ 2 + w1 * w2 + w1 ^ 2) with hDdef
  have hw1 : w1 = t1 ^ 3 - 3 * w1 ^ 3 := by
    simp only [t1, w1]; field_simp; linear_combination h1
  have hw2 : w2 = t2 ^ 3 - 3 * w2 ^ 3 := by
    simp only [t2, w2]; field_simp; linear_combination h2
  have hα_mul : α * (t2 - t1) = w2 - w1 := by
    have hstep : α * D = t2 ^ 2 + t1 * t2 + t1 ^ 2 := div_mul_cancel₀ _ hD
    have hmul : (α * (t2 - t1)) * D = (w2 - w1) * D := by
      calc (α * (t2 - t1)) * D = (α * D) * (t2 - t1) := by ring
        _ = (t2 ^ 2 + t1 * t2 + t1 ^ 2) * (t2 - t1) := by rw [hstep]
        _ = t2 ^ 3 - t1 ^ 3 := by ring
        _ = (w2 + 3 * w2 ^ 3) - (w1 + 3 * w1 ^ 3) := by linear_combination -hw2 + hw1
        _ = (w2 - w1) * D := by simp only [D]; ring
    exact mul_right_cancel₀ hD hmul
  have hline1 : α * x1 + β * y1 = 1 := by
    have ht1y : t1 * y1 = x1 := div_mul_cancel₀ _ hy1
    have hw1y : w1 * y1 = 1 := one_div_mul_cancel hy1
    calc α * x1 + β * y1 = α * (t1 * y1) + (w1 - α * t1) * y1 := by rw [ht1y]
      _ = w1 * y1 := by ring
      _ = 1 := hw1y
  have hline2 : α * x2 + β * y2 = 1 := by
    have ht2y : t2 * y2 = x2 := div_mul_cancel₀ _ hy2
    have hw2y : w2 * y2 = 1 := one_div_mul_cancel hy2
    calc α * x2 + β * y2 = α * (t2 * y2) + (w1 - α * t1) * y2 := by rw [ht2y]
      _ = (α * (t2 - t1) + w1) * y2 := by ring
      _ = ((w2 - w1) + w1) * y2 := by rw [hα_mul]
      _ = w2 * y2 := by ring
      _ = 1 := hw2y
  have hβ : β ≠ 0 := by
    intro hβ0
    by_cases hx : x1 = x2
    · have hy : y1 = y2 := by
        have hysq : y1 ^ 2 = y2 ^ 2 := by rw [h1, h2, hx]
        have hfac : (y1 - y2) * (y1 + y2) = 0 := by linear_combination hysq
        rcases mul_eq_zero.mp hfac with hsub | hadd
        · exact sub_eq_zero.mp hsub
        · exfalso; exact hnotneg ⟨hx, eq_neg_of_add_eq_zero_left hadd⟩
      have ht21 : t2 = t1 := by simp only [t1, t2, hx, hy]
      have hw21 : w2 = w1 := by simp only [w1, w2, hy]
      have hαD : α * (1 + 9 * w1 ^ 2) = 3 * t1 ^ 2 := by
        have hstep : α * D = t2 ^ 2 + t1 * t2 + t1 ^ 2 := div_mul_cancel₀ _ hD
        rw [hDdef, ht21, hw21] at hstep
        linear_combination hstep
      have hwα : w1 = α * t1 := sub_eq_zero.mp hβ0
      have ht1c : t1 ^ 3 = w1 + 3 * w1 ^ 3 := by linear_combination -hw1
      have h3' : w1 + 9 * w1 ^ 3 = 3 * w1 + 9 * w1 ^ 3 := by
        calc w1 + 9 * w1 ^ 3 = (1 + 9 * w1 ^ 2) * w1 := by ring
          _ = (1 + 9 * w1 ^ 2) * (α * t1) := by rw [hwα]
          _ = (α * (1 + 9 * w1 ^ 2)) * t1 := by ring
          _ = (3 * t1 ^ 2) * t1 := by rw [hαD]
          _ = 3 * t1 ^ 3 := by ring
          _ = 3 * (w1 + 3 * w1 ^ 3) := by rw [ht1c]
          _ = 3 * w1 + 9 * w1 ^ 3 := by ring
      have h2w : 2 * w1 = 0 := by
        calc 2 * w1 = (3 * w1 + 9 * w1 ^ 3) - (w1 + 9 * w1 ^ 3) := by ring
          _ = (w1 + 9 * w1 ^ 3) - (w1 + 9 * w1 ^ 3) := by rw [← h3']
          _ = 0 := sub_self _
      have hw1ne : w1 ≠ 0 := one_div_ne_zero hy1
      have h2ne : (2 : K) ≠ 0 := by norm_num
      exact (mul_ne_zero h2ne hw1ne) h2w
    · have h1' : α * x1 = 1 := by linear_combination hline1 - y1 * hβ0
      have h2' : α * x2 = 1 := by linear_combination hline2 - y2 * hβ0
      have hdiff : α * (x1 - x2) = 0 := by linear_combination h1' - h2'
      have hαne : α ≠ 0 := by
        intro hα0
        rw [hα0, zero_mul] at h1'
        exact zero_ne_one h1'
      exact hx (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hαne))
  have hℓeq : ℓ = -α / β := by
    by_cases hx : x1 = x2
    · have hy : y1 = y2 := by
        have hysq : y1 ^ 2 = y2 ^ 2 := by rw [h1, h2, hx]
        have hfac : (y1 - y2) * (y1 + y2) = 0 := by linear_combination hysq
        rcases mul_eq_zero.mp hfac with hsub | hadd
        · exact sub_eq_zero.mp hsub
        · exfalso; exact hnotneg ⟨hx, eq_neg_of_add_eq_zero_left hadd⟩
      rw [hℓ, if_pos hx]
      have ht21 : t2 = t1 := by simp only [t1, t2, hx, hy]
      have hw21 : w2 = w1 := by simp only [w1, w2, hy]
      have hαD : α * (1 + 9 * w1 ^ 2) = 3 * t1 ^ 2 := by
        have hstep : α * D = t2 ^ 2 + t1 * t2 + t1 ^ 2 := div_mul_cancel₀ _ hD
        rw [hDdef, ht21, hw21] at hstep
        linear_combination hstep
      have hrel : 3 * t1 ^ 2 * β = -2 * w1 * α := by
        have ht1c : t1 ^ 3 = w1 + 3 * w1 ^ 3 := by linear_combination -hw1
        calc 3 * t1 ^ 2 * β = 3 * t1 ^ 2 * (w1 - α * t1) := rfl
          _ = (3 * t1 ^ 2) * w1 - 3 * t1 ^ 3 * α := by ring
          _ = (α * (1 + 9 * w1 ^ 2)) * w1 - 3 * (w1 + 3 * w1 ^ 3) * α := by rw [← hαD, ht1c]
          _ = -2 * w1 * α := by ring
      have hrel_xy : 3 * x1 ^ 2 * β = -2 * y1 * α := by
        have ht1y : t1 * y1 = x1 := div_mul_cancel₀ _ hy1
        have hw1y : w1 * y1 = 1 := one_div_mul_cancel hy1
        calc 3 * x1 ^ 2 * β = 3 * (t1 * y1) ^ 2 * β := by rw [ht1y]
          _ = (3 * t1 ^ 2 * β) * y1 ^ 2 := by ring
          _ = (-2 * w1 * α) * y1 ^ 2 := by rw [hrel]
          _ = -2 * (w1 * y1) * y1 * α := by ring
          _ = -2 * 1 * y1 * α := by rw [hw1y]
          _ = -2 * y1 * α := by ring
      have h2y1 : (2 : K) * y1 ≠ 0 := mul_ne_zero (by norm_num) hy1
      rw [div_eq_div_iff h2y1 hβ]
      linear_combination hrel_xy
    · rw [hℓ, if_neg hx]
      have hxne : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
      rw [div_eq_div_iff hxne hβ]
      linear_combination hline1 - hline2
  have hline3 : 1 - α * x3 = -β * y3 := by
    have hℓβ : ℓ * β = -α := by rw [hℓeq]; exact div_mul_cancel₀ _ hβ
    have hmul : y3 * β = -(ℓ * (x3 - x1) + y1) * β := congr_arg (· * β) hy3def
    linear_combination hmul - (x3 - x1) * hℓβ - hline1
  have he1 : x1 + x2 + x3 = α ^ 2 / β ^ 2 := by
    rw [hx3, hℓeq, div_pow, neg_sq]; ring
  have he2 : x1 * x2 + x2 * x3 + x3 * x1 = 2 * α / β ^ 2 := by
    generalize hαg : α = a at hline1 hline2 hline3 hℓeq he1 ⊢
    generalize hβg : β = b at hline1 hline2 hline3 hℓeq he1 hβ ⊢
    by_cases hx : x1 = x2
    · have hℓ1 : ℓ = (3 * x1 ^ 2) / (2 * y1) := by rw [hℓ, if_pos hx]
      have h2y1 : (2 : K) * y1 ≠ 0 := mul_ne_zero (by norm_num) hy1
      have hmul : 2 * y1 * ℓ = 3 * x1 ^ 2 := by
        rw [hℓ1]; exact mul_div_cancel₀ _ h2y1
      have hderiv : 3 * x1 ^ 2 = -2 * a * y1 / b := by
        rw [hℓeq] at hmul; linear_combination -hmul
      have hsub : b * y1 = 1 - a * x1 := by linear_combination hline1
      rw [← hx] at he1 ⊢
      field_simp at he1 hderiv ⊢
      linear_combination 2 * x1 * he1 - b * hderiv + 2 * a * hsub
    · have hxne : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
      have hG1 : x1 ^ 3 - (a ^ 2 / b ^ 2) * x1 ^ 2 + (2 * a / b ^ 2) * x1 - (3 + 1 / b ^ 2) = 0 := by
        have hsub : b * y1 = 1 - a * x1 := by linear_combination hline1
        field_simp
        linear_combination -b ^ 2 * h1 + (b * y1 + (1 - a * x1)) * hsub
      have hG2 : x2 ^ 3 - (a ^ 2 / b ^ 2) * x2 ^ 2 + (2 * a / b ^ 2) * x2 - (3 + 1 / b ^ 2) = 0 := by
        have hsub : b * y2 = 1 - a * x2 := by linear_combination hline2
        field_simp
        linear_combination -b ^ 2 * h2 + (b * y2 + (1 - a * x2)) * hsub
      have hdiff : (x1 - x2) * (x1 ^ 2 + x1 * x2 + x2 ^ 2 - (a ^ 2 / b ^ 2) * (x1 + x2) +
          2 * a / b ^ 2) = 0 := by
        linear_combination hG1 - hG2
      have hfac := (mul_eq_zero.mp hdiff).resolve_left hxne
      linear_combination -hfac + (x1 + x2) * he1
  exact vieta_core h1 hy1 hy2 hy3 hβ hden hline1 hline2 hline3 he1 he2

private noncomputable def tCoord {K : Type} [Field K] [Algebra ℚ K] : (E K).Point → K
  | .zero => 0
  | .some x y _ => x / y

private lemma tCoord_zero {K : Type} [Field K] [Algebra ℚ K] :
    tCoord (0 : (E K).Point) = 0 := rfl

private lemma tCoord_some {K : Type} [Field K] [Algebra ℚ K]
    {x y : K} (h : (E K).Nonsingular x y) :
    tCoord (Affine.Point.some x y h) = x / y := rfl

private lemma v_tCoord_le_one {K : Type} [Field K] [Algebra ℚ K]
    (v : Valuation K Z0) (hv3 : v 3 = WithZero.exp (-1 : ℤ)) (P : (E K).Point) :
    v (tCoord P) ≤ 1 := by
  cases P with
  | zero => simp [tCoord]
  | some x y h =>
    exact (point_val_props v hv3 (eq_of_nonsingular h)).2.2.2.2.1

private lemma tCoord_add_sub_le {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (v : Valuation K Z0) (hv3 : v 3 = WithZero.exp (-1 : ℤ))
    (P1 P2 : (E K).Point) {r : Z0} (hr1 : r ≤ 1)
    (h1 : v (tCoord P1) ≤ r) (h2 : v (tCoord P2) ≤ r) :
    v (tCoord (P1 + P2) - (tCoord P1 + tCoord P2)) ≤ v 9 * r := by
  cases P1 with
  | zero =>
    change v (tCoord (0 + P2) - (0 + tCoord P2)) ≤ v 9 * r
    simp
  | some x1 y1 hxy1 =>
    cases P2 with
    | zero =>
      change v (tCoord (Affine.Point.some x1 y1 hxy1 + 0) -
        (tCoord (Affine.Point.some x1 y1 hxy1) + 0)) ≤ v 9 * r
      simp
    | some x2 y2 hxy2 =>
      have heq1 := eq_of_nonsingular hxy1
      have heq2 := eq_of_nonsingular hxy2
      have hp1 := point_val_props v hv3 heq1
      have hp2 := point_val_props v hv3 heq2
      by_cases hneg : x1 = x2 ∧ y1 = (E K).negY x2 y2
      · have hsum : Affine.Point.some x1 y1 hxy1 + Affine.Point.some x2 y2 hxy2 = 0 :=
          Affine.Point.add_of_Y_eq hneg.1 hneg.2
        rw [hsum, tCoord_zero, tCoord_some, tCoord_some]
        have hy12 : y1 = -y2 := by simpa [negY_eq] using hneg.2
        have hzero : (0 : K) - (x1 / y1 + x2 / y2) = 0 := by
          rw [hneg.1, hy12]; ring
        rw [hzero, map_zero]
        exact bot_le
      · have hadd := Affine.Point.add_some (h₁ := hxy1) (h₂ := hxy2) hneg
        rw [hadd, tCoord_some, tCoord_some, tCoord_some]
        set ℓ := (E K).slope x1 x2 y1 y2
        set x3 := (E K).addX x1 x2 ℓ
        set y3 := (E K).addY x1 x2 y1 ℓ
        have hxy3 : (E K).Nonsingular x3 y3 := Affine.nonsingular_add hxy1 hxy2 hneg
        have heq3 := eq_of_nonsingular hxy3
        have hp3 := point_val_props v hv3 heq3
        set t1 := x1 / y1
        set w1 := 1 / y1
        set t2 := x2 / y2
        set w2 := 1 / y2
        set D := 1 + 3 * (w2 ^ 2 + w1 * w2 + w1 ^ 2)
        set α := (t2 ^ 2 + t1 * t2 + t1 ^ 2) / D
        set β := w1 - α * t1
        have ht1 : v t1 ≤ r := h1
        have ht2 : v t2 ≤ r := h2
        have hw1 : v w1 ≤ r ^ 3 := by
          rw [hp1.2.2.2.2.2.1]; exact pow_le_pow_left' ht1 3
        have hw2 : v w2 ≤ r ^ 3 := by
          rw [hp2.2.2.2.2.2.1]; exact pow_le_pow_left' ht2 3
        have hw1_1 : v w1 ≤ 1 := le_trans hw1 (by simpa using pow_le_pow_left' hr1 3)
        have hw2_1 : v w2 ≤ 1 := le_trans hw2 (by simpa using pow_le_pow_left' hr1 3)
        have hvW : v (w2 ^ 2 + w1 * w2 + w1 ^ 2) ≤ 1 := by
          refine le_trans (v.map_add _ _) (max_le (le_trans (v.map_add _ _) (max_le ?_ ?_)) ?_)
          · rw [map_pow]; simpa using pow_le_pow_left' hw2_1 2
          · rw [map_mul]; exact mul_le_one' hw1_1 hw2_1
          · rw [map_pow]; simpa using pow_le_pow_left' hw1_1 2
        have hv3W : v (3 * (w2 ^ 2 + w1 * w2 + w1 ^ 2)) < v (1 : K) := by
          rw [map_mul, map_one, hv3]
          calc WithZero.exp (-1 : ℤ) * v (w2 ^ 2 + w1 * w2 + w1 ^ 2)
              ≤ WithZero.exp (-1 : ℤ) * 1 := mul_le_mul' le_rfl hvW
            _ = WithZero.exp (-1 : ℤ) := mul_one _
            _ < 1 := exp_neg_one_lt_one
        have hvD : v D = 1 := by
          have h := v.map_add_eq_of_lt_right hv3W
          simpa [D, map_one, add_comm] using h
        have hDne : D ≠ 0 := by
          intro h0; rw [h0, map_zero] at hvD; exact zero_ne_one hvD
        have hvT : v (t2 ^ 2 + t1 * t2 + t1 ^ 2) ≤ r ^ 2 := by
          refine le_trans (v.map_add _ _) (max_le (le_trans (v.map_add _ _) (max_le ?_ ?_)) ?_)
          · rw [map_pow]; exact pow_le_pow_left' ht2 2
          · rw [map_mul, sq]; exact mul_le_mul' ht1 ht2
          · rw [map_pow]; exact pow_le_pow_left' ht1 2
        have hvα : v α ≤ r ^ 2 := by
          rw [map_div₀, hvD, div_one]; exact hvT
        have hvα1 : v α ≤ 1 := le_trans hvα (by simpa using pow_le_pow_left' hr1 2)
        have hv3α : v (3 * α ^ 3) < v (1 : K) := by
          rw [map_mul, map_pow, map_one, hv3]
          have hα3 : v α ^ 3 ≤ 1 := by simpa using pow_le_pow_left' hvα1 3
          calc WithZero.exp (-1 : ℤ) * v α ^ 3
              ≤ WithZero.exp (-1 : ℤ) * 1 := mul_le_mul' le_rfl hα3
            _ = WithZero.exp (-1 : ℤ) := mul_one _
            _ < 1 := exp_neg_one_lt_one
        have hvden : v (1 - 3 * α ^ 3) = 1 := by
          have h := v.map_sub_eq_of_lt_right hv3α
          rw [v.map_sub_swap]
          simpa [map_one] using h
        have hdenne : 1 - 3 * α ^ 3 ≠ 0 := by
          intro h0; rw [h0, map_zero] at hvden; exact zero_ne_one hvden
        have hvβ : v β ≤ r ^ 3 := by
          refine le_trans (v.map_sub _ _) (max_le hw1 ?_)
          rw [map_mul, pow_succ]
          exact mul_le_mul' hvα ht1
        have hnotneg' : ¬ (x1 = x2 ∧ y1 = -y2) := by
          simpa [negY_eq] using hneg
        have hℓform : ℓ = if x1 = x2 then (3 * x1 ^ 2) / (2 * y1) else (y1 - y2) / (x1 - x2) := by
          by_cases hx : x1 = x2
          · have hyne' : y1 ≠ (E K).negY x2 y2 := fun h => hneg ⟨hx, h⟩
            rw [if_pos hx]
            have hs := Affine.slope_of_Y_ne (W := E K) hx hyne'
            simpa [ℓ, E, Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map,
              sub_neg_eq_add, two_mul] using hs
          · rw [if_neg hx]
            exact Affine.slope_of_X_ne (W := E K) hx
        have hx3form : x3 = ℓ ^ 2 - x1 - x2 := by
          simp [x3, E, Affine.addX, WeierstrassCurve.baseChange, WeierstrassCurve.map]
        have hy3form : y3 = -(ℓ * (x3 - x1) + y1) := by
          simp [y3, x3, E, Affine.addY, Affine.negY, Affine.negAddY,
            WeierstrassCurve.baseChange, WeierstrassCurve.map]
        have hid := vieta_t_identity heq1 heq2 hp1.2.2.2.1 hp2.2.2.2.1 hp3.2.2.2.1
          hnotneg' hℓform hx3form hy3form hDne hdenne
        rw [hid, map_div₀, hvden, div_one, v.map_neg, map_mul, map_mul, map_pow]
        have hr7 : r ^ 7 ≤ r := by
          have hr6 : r ^ 6 ≤ 1 := by simpa using pow_le_pow_left' hr1 6
          calc r ^ 7 = r ^ 6 * r := pow_succ r 6
            _ ≤ 1 * r := mul_le_mul' hr6 le_rfl
            _ = r := one_mul r
        have hpow : v α ^ 2 * v β ≤ r ^ 7 := by
          calc v α ^ 2 * v β ≤ (r ^ 2) ^ 2 * r ^ 3 :=
                mul_le_mul' (pow_le_pow_left' hvα 2) hvβ
            _ = r ^ 7 := by rw [← pow_mul, ← pow_add]
        calc v 9 * v α ^ 2 * v β = v 9 * (v α ^ 2 * v β) := mul_assoc _ _ _
          _ ≤ v 9 * r ^ 7 := mul_le_mul' le_rfl hpow
          _ ≤ v 9 * r := mul_le_mul' le_rfl hr7

private lemma tCoord_nsmul_approx {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (v : Valuation K Z0) (hv3 : v 3 = WithZero.exp (-1 : ℤ))
    (hvnat : ∀ n : ℕ, v (n : K) ≤ 1)
    (P : (E K).Point) :
    ∀ n : ℕ, v (tCoord (n • P)) ≤ v (tCoord P) ∧
      v (tCoord (n • P) - (n : K) * tCoord P) ≤ v 9 * v (tCoord P) := by
  set r := v (tCoord P)
  have hr1 : r ≤ 1 := v_tCoord_le_one v hv3 P
  have hv9 : v 9 ≤ 1 := by
    have h9 : (9 : K) = 3 * 3 := by norm_num
    rw [h9, map_mul, hv3]
    exact mul_le_one' (le_of_lt exp_neg_one_lt_one) (le_of_lt exp_neg_one_lt_one)
  intro n
  induction n with
  | zero =>
    simp [tCoord_zero]
  | succ n ih =>
    have hadd_err : v (tCoord (n • P + P) - (tCoord (n • P) + tCoord P)) ≤ v 9 * r :=
      tCoord_add_sub_le v hv3 (n • P) P hr1 ih.1 le_rfl
    have hstep : tCoord ((n + 1) • P) - ((n + 1 : ℕ) : K) * tCoord P =
        (tCoord (n • P + P) - (tCoord (n • P) + tCoord P)) +
        (tCoord (n • P) - (n : K) * tCoord P) := by
      rw [add_nsmul, one_nsmul, Nat.cast_add, Nat.cast_one]
      ring
    have herr : v (tCoord ((n + 1) • P) - ((n + 1 : ℕ) : K) * tCoord P) ≤ v 9 * r := by
      rw [hstep]
      exact le_trans (v.map_add _ _) (max_le hadd_err ih.2)
    refine ⟨?_, herr⟩
    have hsplit : tCoord ((n + 1) • P) =
        (tCoord ((n + 1) • P) - ((n + 1 : ℕ) : K) * tCoord P) +
        ((n + 1 : ℕ) : K) * tCoord P := by ring
    rw [hsplit]
    refine le_trans (v.map_add _ _) (max_le ?_ ?_)
    · exact le_trans herr (by simpa using mul_le_mul' hv9 (le_refl r))
    · rw [map_mul]
      exact le_trans (mul_le_mul' (hvnat (n + 1)) (le_refl r)) (by simp)

private lemma eq_zero_of_three_smul {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (v : Valuation K Z0) (hv3 : v 3 = WithZero.exp (-1 : ℤ))
    (hvnat1 : ∀ n : ℕ, ¬ (3 : ℕ) ∣ n → v (n : K) = 1)
    (P : (E K).Point) (h3 : 3 • P = 0) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y hxy =>
    exfalso
    have heq := eq_of_nonsingular hxy
    have hp := point_val_props v hv3 heq
    have hyne : y ≠ 0 := hp.2.2.2.1
    have hxne : x ≠ 0 := hp.2.2.1
    have h2eq : Affine.Point.some x y hxy + Affine.Point.some x y hxy =
        -Affine.Point.some x y hxy := by
      have h3' : (Affine.Point.some x y hxy + Affine.Point.some x y hxy) +
          Affine.Point.some x y hxy = 0 := by
        simpa [succ_nsmul, two_nsmul] using h3
      exact eq_neg_of_add_eq_zero_left h3'
    have hyne_neg : y ≠ (E K).negY x y := by
      rw [negY_eq]
      intro h
      have h2y : (2 : K) * y = 0 := by linear_combination h
      exact (mul_ne_zero (by norm_num) hyne) h2y
    rw [Affine.Point.add_self_of_Y_ne hyne_neg, Affine.Point.neg_some,
      Affine.Point.some.injEq] at h2eq
    have hx2 : (E K).addX x x ((E K).slope x x y y) = x := h2eq.1
    have hsl : (E K).slope x x y y = (3 * x ^ 2) / (2 * y) := by
      have hs := Affine.slope_of_Y_ne (W := E K) rfl hyne_neg
      simpa [E, Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map,
        sub_neg_eq_add, two_mul] using hs
    have hx2' : ((3 * x ^ 2) / (2 * y)) ^ 2 - x - x = x := by
      rw [hsl] at hx2
      simpa [E, Affine.addX, WeierstrassCurve.baseChange, WeierstrassCurve.map] using hx2
    have hx3 : x ^ 3 = 12 := by
      have h2y : (2 : K) * y ≠ 0 := mul_ne_zero (by norm_num) hyne
      have h4 : 9 * x ^ 3 = 12 * y ^ 2 := by
        field_simp at hx2'
        linear_combination hx2'
      linear_combination -(h4 + 12 * heq) / 3
    have hv12 : v (x ^ 3) = WithZero.exp (-1 : ℤ) := by
      have h12 : (12 : K) = (4 : ℕ) * 3 := by norm_num
      rw [hx3, h12, map_mul, hvnat1 4 (by decide), one_mul, hv3]
    rw [map_pow] at hv12
    exact no_cube_eq_exp_neg_one (v x) hv12

private lemma eq_zero_of_not_three_dvd_smul {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (v : Valuation K Z0) (hv3 : v 3 = WithZero.exp (-1 : ℤ))
    (hvnat : ∀ n : ℕ, v (n : K) ≤ 1)
    (hvnat1 : ∀ n : ℕ, ¬ (3 : ℕ) ∣ n → v (n : K) = 1)
    (P : (E K).Point) (n : ℕ) (hn3 : ¬ (3 : ℕ) ∣ n) (hkill : n • P = 0) : P = 0 := by
  by_contra hP
  have happrox := (tCoord_nsmul_approx v hv3 hvnat P n).2
  rw [hkill, tCoord_zero, zero_sub, v.map_neg, map_mul, hvnat1 n hn3, one_mul] at happrox
  have htne : tCoord P ≠ 0 := by
    cases P with
    | zero => exact absurd rfl hP
    | some x y hxy =>
      have hp := point_val_props v hv3 (eq_of_nonsingular hxy)
      exact div_ne_zero hp.2.2.1 hp.2.2.2.1
  have hrne : v (tCoord P) ≠ 0 := (Valuation.ne_zero_iff v).mpr htne
  have hv9 : v 9 = WithZero.exp (-2 : ℤ) := by
    have h9 : (9 : K) = 3 * 3 := by norm_num
    rw [h9, map_mul, hv3, ← WithZero.exp_add]
    norm_num
  rw [hv9, ← WithZero.exp_log hrne, ← WithZero.exp_add, WithZero.exp_le_exp] at happrox
  omega

end OMA.P_mo_213033_R1_H3

theorem OMA.solution : OMA.R_mo_213033_R1.H3 := by
  classical
  intro K _ _ hd P n hodd hkill
  obtain ⟨v, hv3, hvnat, hvnat1⟩ :=
    OMA.P_mo_213033_R1_H3.exists_valuation_three K (OMA.P_mo_213033_R1_H3.three_not_dvd K hd)
  have hnpos : 0 < n := by
    rcases hodd with ⟨m, rfl⟩
    omega
  clear hodd
  revert hkill
  revert hnpos
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnpos hkill
    by_cases h3 : (3 : ℕ) ∣ n
    · obtain ⟨m, hm⟩ := h3
      have hmpos : 0 < m := by omega
      have hmlt : m < n := by omega
      have hm' : n = m * 3 := by omega
      have h3m : 3 • (m • P) = 0 := by
        simpa [hm', mul_nsmul] using hkill
      have hmP : m • P = 0 :=
        OMA.P_mo_213033_R1_H3.eq_zero_of_three_smul v hv3 hvnat1 (m • P) h3m
      exact ih m hmlt hmpos hmP
    · exact OMA.P_mo_213033_R1_H3.eq_zero_of_not_three_dvd_smul v hv3 hvnat hvnat1 P n h3 hkill
