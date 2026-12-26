import OMAStatements.S_mo_16425

open OMA.S_mo_16425
open Complex

namespace Work16425

noncomputable def f (k : ℕ) (τ z s : ℂ) : ℂ := exp (2 * Real.pi * I * k * (τ * s ^ 2 + z * s))

lemma theta_eq (k : ℕ) (m : ℤ) (τ z : ℂ) :
    theta k m τ z = ∑' n : ℤ, f k τ z ((n : ℂ) + (m : ℂ) / (2 * k)) := rfl

lemma summable_theta (k : ℕ) (hk : 0 < k) (m : ℤ) (τ z : ℂ) (hτ : 0 < τ.im) :
    Summable (fun n : ℤ => f k τ z ((n : ℂ) + (m : ℂ) / (2 * k))) := by
  set μ : ℂ := (m : ℂ) / (2 * k) with hμ
  have him : 0 < (2 * (k : ℂ) * τ).im := by
    have : (2 * (k : ℂ) * τ).im = 2 * k * τ.im := by
      simp [Complex.mul_im, Complex.mul_re]
    rw [this]
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  have h := (summable_jacobiTheta₂_term_iff (k * (2 * τ * μ + z)) (2 * k * τ)).2 him
  refine (h.mul_left (f k τ z μ)).congr (fun n => ?_)
  unfold f jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  ring

lemma split_int (N : ℕ) [NeZero N] (g : ℤ → ℂ) (hg : Summable g) :
    ∑' n : ℤ, g n = ∑ j : Fin N, ∑' q : ℤ, g (((j : ℕ) : ℤ) + q * (N : ℤ)) := by
  have hsp : Summable (fun p : ℤ × Fin N => g ((Int.divModEquiv N).symm p)) :=
    (Int.divModEquiv N).symm.summable_iff.2 hg
  rw [← (Int.divModEquiv N).symm.tsum_eq g, hsp.tsum_prod, Summable.tsum_comm (by exact hsp.prod_symm),
    tsum_fintype]
  refine Finset.sum_congr rfl (fun j _ => tsum_congr (fun q => ?_))
  congr 1
  simp [Int.divModEquiv, add_comm]

lemma split_mod (k : ℕ) (hk : 0 < k) (m : ℤ) (τ z : ℂ)
    (hgs : Summable (fun n : ℤ => exp (-(Real.pi * I * m * n / k)) * f k τ z ((n : ℂ) / (2 * k)))) :
    ∑' n : ℤ, exp (-(Real.pi * I * m * n / k)) * f k τ z ((n : ℂ) / (2 * k))
      = ∑ j ∈ Finset.range (2 * k), exp (-(Real.pi * I * m * j / k)) * theta k j τ z := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  haveI : NeZero (2 * k) := ⟨by omega⟩
  rw [split_int (2 * k) _ hgs, Finset.sum_range]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [theta_eq, ← tsum_mul_left]
  refine tsum_congr (fun q => ?_)
  have e1 : ((((j : ℕ) : ℤ) + q * ((2 * k : ℕ) : ℤ) : ℤ) : ℂ) / (2 * k)
      = (q : ℂ) + ((((j : ℕ) : ℤ)) : ℂ) / (2 * k) := by
    push_cast; field_simp; ring
  have e2 : exp (-(Real.pi * I * m * ((((j : ℕ) : ℤ) + q * ((2 * k : ℕ) : ℤ) : ℤ) : ℂ) / k))
      = exp (-(Real.pi * I * m * ((j : ℕ) : ℂ) / k)) := by
    have e3 : (-(Real.pi * I * m * ((((j : ℕ) : ℤ) + q * ((2 * k : ℕ) : ℤ) : ℤ) : ℂ) / k))
        = -(Real.pi * I * m * ((j : ℕ) : ℂ) / k) + ((-(m * q) : ℤ) : ℂ) * (2 * Real.pi * I) := by
      push_cast; field_simp; ring
    rw [e3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [e1, e2]

lemma theta_S (k : ℕ) (hk : 0 < k) (m : ℤ) (τ z : ℂ) (hτ : 0 < τ.im) :
    theta k m (-1 / τ) (z / τ)
      = (-I * τ / (2 * k)) ^ (1 / 2 : ℂ) * exp (Real.pi * I * k * z ^ 2 / (2 * τ)) *
        ∑ j ∈ Finset.range (2 * k), exp (-(Real.pi * I * m * j / k)) * theta k j τ z := by
  have hτ0 : τ ≠ 0 := by
    intro h; rw [h] at hτ; simp at hτ
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set a : ℂ := 2 * I * k / τ with ha
  have ha0 : a ≠ 0 := by
    rw [ha]; exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hk0) hτ0
  have hare : 0 < a.re := by
    have e : a.re = 2 * k * τ.im / Complex.normSq τ := by
      rw [ha, Complex.div_re]
      simp [Complex.mul_re, Complex.mul_im]
    rw [e]
    have : 0 < Complex.normSq τ := Complex.normSq_pos.2 hτ0
    positivity
  set μ : ℂ := (m : ℂ) / (2 * k) with hμ
  set b : ℂ := -(a / 2) * (2 * μ - z) with hb
  set E : ℂ := exp (-(Real.pi * a * (μ ^ 2 - z * μ))) with hE
  set g : ℤ → ℂ := fun n => exp (-(Real.pi * I * m * n / k)) * f k τ z ((n : ℂ) / (2 * k)) with hg
  have h1 : theta k m (-1 / τ) (z / τ)
      = E * ∑' n : ℤ, exp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * n) := by
    rw [theta_eq, ← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    unfold f
    rw [← hμ, hE, ← Complex.exp_add]
    congr 1
    rw [hb, ha]
    field_simp
    ring
  have h2 : ∀ n : ℤ, E * exp (-Real.pi / a * (((-n : ℤ) : ℂ) + I * b) ^ 2)
      = exp (Real.pi * I * k * z ^ 2 / (2 * τ)) * g n := by
    intro n
    simp only [hg]
    unfold f
    rw [hE, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hb, ha, hμ]
    push_cast
    field_simp
    ring_nf
    simp only [I_sq, I_pow_three, show (I : ℂ) ^ 4 = 1 from I_pow_four]
    ring
  have hf0 : Summable (fun n : ℤ => f k τ z ((n : ℂ) / (2 * k))) := by
    have him : 0 < (τ / (2 * k)).im := by
      have : (τ / (2 * (k : ℂ))).im = τ.im / (2 * k) := by
        have e : (2 * (k : ℂ)) = ((2 * k : ℝ) : ℂ) := by push_cast; ring
        rw [e, Complex.div_ofReal_im]
      rw [this]; positivity
    have h := (summable_jacobiTheta₂_term_iff (z / 2) (τ / (2 * k))).2 him
    refine h.congr (fun n => ?_)
    unfold f jacobiTheta₂_term
    congr 1
    field_simp
    ring
  have hgs : Summable g := by
    apply Summable.of_norm
    refine hf0.norm.congr (fun n => ?_)
    have e : (-(Real.pi * I * m * n / k) : ℂ) = ((-(Real.pi * m * n / k) : ℝ) : ℂ) * I := by
      push_cast; ring
    simp only [hg]
    rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h3 : ∑' n : ℤ, g n
      = ∑ j ∈ Finset.range (2 * k), exp (-(Real.pi * I * m * j / k)) * theta k j τ z :=
    split_mod k hk m τ z hgs
  have h4 : ∑' n : ℤ, exp (-Real.pi / a * ((n : ℂ) + I * b) ^ 2)
      = ∑' n : ℤ, exp (-Real.pi / a * (((-n : ℤ) : ℂ) + I * b) ^ 2) :=
    ((Equiv.neg ℤ).tsum_eq (fun n : ℤ => exp (-Real.pi / a * ((n : ℂ) + I * b) ^ 2))).symm
  have h5 : (1 : ℂ) / a ^ (1 / 2 : ℂ) = (-I * τ / (2 * k)) ^ (1 / 2 : ℂ) := by
    have e : -I * τ / (2 * k) = a⁻¹ := by
      rw [ha, inv_div]
      field_simp
      rw [I_sq]
      try ring
    have harg : a.arg ≠ Real.pi := by
      intro h
      rw [Complex.arg_eq_pi_iff] at h
      linarith [h.1]
    rw [e, Complex.inv_cpow _ _ harg, one_div]
  rw [h1, Complex.tsum_exp_neg_quadratic hare b, h5, h4, ← h3]
  rw [mul_left_comm, mul_assoc]
  congr 1
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr h2

lemma theta_T (k : ℕ) (hk : 0 < k) (m : ℤ) (τ z : ℂ) :
    theta k m (τ + 1) z = exp (Real.pi * I * m ^ 2 / (2 * k)) * theta k m τ z := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [theta_eq, theta_eq, ← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  unfold f
  have e : (2 * Real.pi * I * k * ((τ + 1) * ((n : ℂ) + (m : ℂ) / (2 * k)) ^ 2
        + z * ((n : ℂ) + (m : ℂ) / (2 * k))))
      = Real.pi * I * m ^ 2 / (2 * k)
        + 2 * Real.pi * I * k * (τ * ((n : ℂ) + (m : ℂ) / (2 * k)) ^ 2
          + z * ((n : ℂ) + (m : ℂ) / (2 * k)))
        + ((k * n ^ 2 + n * m : ℤ) : ℂ) * (2 * Real.pi * I) := by
    push_cast; field_simp; ring
  rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma theta_per (k : ℕ) (hk : 0 < k) (m : ℤ) (τ z : ℂ) :
    theta k (m + 2 * k) τ z = theta k m τ z := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [theta_eq, theta_eq,
    ← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ => f k τ z ((n : ℂ) + (m : ℂ) / (2 * k)))]
  refine tsum_congr (fun n => ?_)
  congr 1
  simp only [Equiv.coe_addRight]
  push_cast
  field_simp
  ring

lemma sum_odd (p : ℕ) (g : ℕ → ℂ) (h0 : g 0 = 0) (h1 : g (p + 1) = 0) :
    ∑ j ∈ Finset.range (2 * (p + 1)), g j
      = ∑ i ∈ Finset.range p, (g (i + 1) + g (2 * (p + 1) - (i + 1))) := by
  have e : 2 * (p + 1) = (p + 1) + (p + 1) := by ring
  rw [Finset.sum_add_distrib]
  conv_lhs => rw [e, Finset.sum_range_add, Finset.sum_range_succ' g p,
    Finset.sum_range_succ' (fun x => g (p + 1 + x)) p]
  simp only [Nat.add_zero, h0, h1, add_zero]
  congr 1
  rw [← Finset.sum_range_reflect (fun x => g (p + 1 + (x + 1))) p]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have := Finset.mem_range.1 hi
  congr 1
  omega

lemma alt_S (p : ℕ) (m : ℤ) (τ z : ℂ) (hτ : 0 < τ.im) :
    alt (p + 1) m (-1 / τ) (z / τ)
      = (-I * τ / (2 * ((p + 1 : ℕ) : ℂ))) ^ (1 / 2 : ℂ)
          * exp (Real.pi * I * ((p + 1 : ℕ) : ℂ) * z ^ 2 / (2 * τ))
          * (-2 * I) * ∑ i ∈ Finset.range p,
            (Real.sin (Real.pi * m * (i + 1) / (p + 1)) : ℂ) * alt (p + 1) ((i : ℤ) + 1) τ z := by
  have hk : 0 < p + 1 := Nat.succ_pos p
  have hp0 : ((p : ℂ) + 1) ≠ 0 := by exact_mod_cast hk.ne'
  set c : ℕ → ℂ := fun j => exp (-(Real.pi * I * m * j / ((p + 1 : ℕ) : ℂ)))
    - exp (-(Real.pi * I * ((-m : ℤ) : ℂ) * j / ((p + 1 : ℕ) : ℂ))) with hc
  have hcs : ∀ j : ℕ, c j = -2 * I * (Real.sin (Real.pi * m * j / (p + 1)) : ℂ) := by
    intro j
    have e1 : (-(Real.pi * I * m * j / ((p + 1 : ℕ) : ℂ)))
        = -((Real.pi * m * j / (p + 1) : ℝ) : ℂ) * I := by push_cast; ring
    have e2 : (-(Real.pi * I * ((-m : ℤ) : ℂ) * j / ((p + 1 : ℕ) : ℂ)))
        = ((Real.pi * m * j / (p + 1) : ℝ) : ℂ) * I := by push_cast; ring
    simp only [hc]
    rw [e1, e2, Complex.ofReal_sin, Complex.sin]
    linear_combination (exp (-((Real.pi * m * j / (p + 1) : ℝ) : ℂ) * I)
      - exp (((Real.pi * m * j / (p + 1) : ℝ) : ℂ) * I)) * I_sq
  set g : ℕ → ℂ := fun j => c j * theta (p + 1) j τ z with hg
  have hsum : alt (p + 1) m (-1 / τ) (z / τ)
      = (-I * τ / (2 * ((p + 1 : ℕ) : ℂ))) ^ (1 / 2 : ℂ)
          * exp (Real.pi * I * ((p + 1 : ℕ) : ℂ) * z ^ 2 / (2 * τ))
          * ∑ j ∈ Finset.range (2 * (p + 1)), g j := by
    unfold alt
    rw [theta_S (p + 1) hk m τ z hτ, theta_S (p + 1) hk (-m) τ z hτ, ← mul_sub,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hg, hc]
    ring
  have h0 : g 0 = 0 := by
    simp [hg, hc]
  have h1 : g (p + 1) = 0 := by
    have e : Real.pi * m * ((p + 1 : ℕ) : ℝ) / (p + 1) = m * Real.pi := by
      have : ((p : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp
    simp only [hg, hcs, e, Real.sin_int_mul_pi]
    simp
  rw [hsum, sum_odd p g h0 h1, mul_assoc _ (-2 * I)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  have hle : i + 1 ≤ 2 * (p + 1) := by omega
  have hth : theta (p + 1) ((2 * (p + 1) - (i + 1) : ℕ) : ℤ) τ z
      = theta (p + 1) (-((i : ℤ) + 1)) τ z := by
    have e : ((2 * (p + 1) - (i + 1) : ℕ) : ℤ) = -((i : ℤ) + 1) + 2 * ((p + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hle]; push_cast
      try ring
    rw [e, theta_per (p + 1) hk]
  have hcr : c (2 * (p + 1) - (i + 1)) = -c (i + 1) := by
    have e : Real.pi * m * (((2 * (p + 1) - (i + 1) : ℕ)) : ℝ) / (p + 1)
        = (m : ℝ) * (2 * Real.pi) - Real.pi * m * ((i + 1 : ℕ) : ℝ) / (p + 1) := by
      have : ((p : ℝ) + 1) ≠ 0 := by positivity
      rw [Nat.cast_sub hle]; push_cast; field_simp
      try ring
    rw [hcs, hcs, e, Real.sin_int_mul_two_pi_sub]
    push_cast; ring
  simp only [hg]
  rw [hth, hcr, hcs (i + 1)]
  unfold alt
  push_cast
  ring

lemma chi_S (k l : ℕ) (τ z : ℂ) (hτ : 0 < τ.im) :
    chi k l (-1 / τ) (z / τ)
      = exp (Real.pi * I * k * z ^ 2 / (2 * τ)) *
        ∑ j ∈ Finset.range (k + 1),
          (Real.sqrt (2 / (k + 2)) * Real.sin (Real.pi * (l + 1) * (j + 1) / (k + 2)) : ℝ) *
            chi k j τ z := by
  have hτ0 : τ ≠ 0 := by
    intro h; rw [h] at hτ; simp at hτ
  set w : ℂ := (-I * τ / 4) ^ (1 / 2 : ℂ) with hw
  have hw0 : w ≠ 0 := by
    rw [hw, Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl (div_ne_zero (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hτ0) (by norm_num))
  have hroot : (-I * τ / (2 * ((k + 1 + 1 : ℕ) : ℂ))) ^ (1 / 2 : ℂ)
      = (Real.sqrt (2 / (k + 2)) : ℂ) * w := by
    have hr : (0 : ℝ) ≤ 2 / (k + 2) := by positivity
    have e : -I * τ / (2 * ((k + 1 + 1 : ℕ) : ℂ))
        = ((2 / (k + 2) : ℝ) : ℂ) * (-I * τ / 4) := by
      have : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
      have : ((k : ℂ) + 1 + 1) ≠ 0 := by exact_mod_cast (show k + 1 + 1 ≠ 0 by omega)
      push_cast; field_simp; ring
    have hs : ((2 / (k + 2) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (2 / (k + 2)) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hr]
      norm_num
    have hm : (((2 / (k + 2) : ℝ) : ℂ) * (-I * τ / 4)) ^ (1 / 2 : ℂ)
        = ((2 / (k + 2) : ℝ) : ℂ) ^ (1 / 2 : ℂ) * w := by
      have hrne : ((2 / (k + 2) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (show (2 / (k + 2) : ℝ) ≠ 0 by positivity)
      have hx : -I * τ / 4 ≠ 0 :=
        div_ne_zero (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hτ0) (by norm_num)
      rw [hw, Complex.cpow_def_of_ne_zero (mul_ne_zero hrne hx),
        Complex.cpow_def_of_ne_zero hrne, Complex.cpow_def_of_ne_zero hx,
        Complex.log_ofReal_mul (by positivity) hx, Complex.ofReal_log hr,
        ← Complex.exp_add, add_mul]
    rw [e, hm, hs]
  have hden : alt 2 1 (-1 / τ) (z / τ)
      = w * exp (Real.pi * I * 2 * z ^ 2 / (2 * τ)) * (-2 * I) * alt 2 1 τ z := by
    have h := alt_S 1 1 τ z hτ
    have es : Real.sin (Real.pi * ((1 : ℤ) : ℝ) * (((0 : ℕ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 1)) = 1 := by
      have ea : Real.pi * ((1 : ℤ) : ℝ) * (((0 : ℕ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 1)
          = Real.pi / 2 := by
        push_cast; ring
      rw [ea, Real.sin_pi_div_two]
    have ew : (-I * τ / (2 * ((1 + 1 : ℕ) : ℂ))) = -I * τ / 4 := by push_cast; ring
    rw [Finset.sum_range_one, es, ew, ← hw] at h
    simpa using h
  have hnum := alt_S (k + 1) ((l : ℤ) + 1) τ z hτ
  rw [hroot] at hnum
  have hexp : exp (Real.pi * I * ((k + 1 + 1 : ℕ) : ℂ) * z ^ 2 / (2 * τ))
      = exp (Real.pi * I * k * z ^ 2 / (2 * τ)) * exp (Real.pi * I * 2 * z ^ 2 / (2 * τ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  rw [hexp] at hnum
  have hsum : (∑ j ∈ Finset.range (k + 1),
        ((Real.sqrt (2 / (k + 2)) * Real.sin (Real.pi * (l + 1) * (j + 1) / (k + 2)) : ℝ) : ℂ) *
          chi k j τ z)
      = (Real.sqrt (2 / (k + 2)) : ℂ) * (∑ i ∈ Finset.range (k + 1),
          (Real.sin (Real.pi * (((l : ℤ) + 1 : ℤ) : ℝ) * (i + 1) / (((k + 1 : ℕ) : ℝ) + 1)) : ℂ) *
            alt (k + 1 + 1) ((i : ℤ) + 1) τ z) / alt 2 1 τ z := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have e : Real.pi * (((l : ℤ) + 1 : ℤ) : ℝ) * (i + 1) / (((k + 1 : ℕ) : ℝ) + 1)
        = Real.pi * (l + 1) * (i + 1) / (k + 2) := by
      push_cast; ring
    rw [e]
    unfold chi
    push_cast
    ring
  rw [hsum]
  show alt (k + 1 + 1) ((l : ℤ) + 1) (-1 / τ) (z / τ) / alt 2 1 (-1 / τ) (z / τ) = _
  rw [hnum, hden]
  set X := ∑ i ∈ Finset.range (k + 1),
    (Real.sin (Real.pi * (((l : ℤ) + 1 : ℤ) : ℝ) * (i + 1) / (((k + 1 : ℕ) : ℝ) + 1)) : ℂ) *
      alt (k + 1 + 1) ((i : ℤ) + 1) τ z with hX
  set s : ℂ := (Real.sqrt (2 / (k + 2)) : ℂ)
  set e1 : ℂ := exp (Real.pi * I * k * z ^ 2 / (2 * τ))
  set e2 : ℂ := exp (Real.pi * I * 2 * z ^ 2 / (2 * τ)) with he2
  have he20 : e2 ≠ 0 := by rw [he2]; exact Complex.exp_ne_zero _
  have hI : (-2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  have en : s * w * (e1 * e2) * (-2 * I) * X = (w * e2 * (-2 * I)) * (e1 * (s * X)) := by ring
  rw [en, mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero hw0 he20) hI), mul_div_assoc]

lemma alt_T (k : ℕ) (hk : 0 < k) (m : ℤ) (τ z : ℂ) :
    alt k m (τ + 1) z = exp (Real.pi * I * m ^ 2 / (2 * k)) * alt k m τ z := by
  unfold alt
  rw [theta_T k hk, theta_T k hk, mul_sub]
  have e : (((-m : ℤ)) : ℂ) ^ 2 = (m : ℂ) ^ 2 := by push_cast; ring
  rw [e]

lemma chi_T (k l : ℕ) (τ z : ℂ) :
    chi k l (τ + 1) z
      = exp (2 * Real.pi * I * (((l : ℂ) + 1) ^ 2 / (4 * (k + 2)) - 1 / 8)) * chi k l τ z := by
  unfold chi
  rw [alt_T (k + 2) (by omega), alt_T 2 (by omega), mul_div_mul_comm, ← Complex.exp_sub]
  congr 2
  have : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
  push_cast
  field_simp
  ring

lemma den_ne (t : ℝ) (ht : 0 < t) : alt 2 1 (I * t) (1 / 2) ≠ 0 := by
  have him : 0 < (I * t).im := by simp [ht]
  set r : ℤ → ℝ := fun n => Real.exp (-(4 * Real.pi * t * ((n : ℝ) + 1 / 4) ^ 2)) with hr
  have hterm : ∀ (m n : ℤ), f 2 (I * t) (1 / 2) ((n : ℂ) + (m : ℂ) / 4)
      = (Real.exp (-(4 * Real.pi * t * ((n : ℝ) + m / 4) ^ 2)) : ℂ)
        * exp (Real.pi / 2 * I * m) := by
    intro m n
    unfold f
    have e : (2 * Real.pi * I * ((2 : ℕ) : ℂ) * (I * t * ((n : ℂ) + (m : ℂ) / 4) ^ 2
          + 1 / 2 * ((n : ℂ) + (m : ℂ) / 4)))
        = ((-(4 * Real.pi * t * ((n : ℝ) + m / 4) ^ 2) : ℝ) : ℂ) + Real.pi / 2 * I * m
          + (n : ℂ) * (2 * Real.pi * I) := by
      push_cast
      linear_combination (4 * Real.pi * t * ((n : ℂ) + (m : ℂ) / 4) ^ 2) * I_sq
    rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      ← Complex.ofReal_exp]
  have h4 : (2 * ((2 : ℕ) : ℂ)) = 4 := by push_cast; ring
  have hth : ∀ m : ℤ, theta 2 m (I * t) (1 / 2)
      = ((∑' n : ℤ, Real.exp (-(4 * Real.pi * t * ((n : ℝ) + m / 4) ^ 2)) : ℝ) : ℂ)
        * exp (Real.pi / 2 * I * m) := by
    intro m
    rw [theta_eq, Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr (fun n => ?_)
    rw [h4, hterm]
  have hsym : (∑' n : ℤ, Real.exp (-(4 * Real.pi * t * ((n : ℝ) + ((-1 : ℤ) : ℝ) / 4) ^ 2)))
      = ∑' n : ℤ, r n := by
    rw [← (Equiv.neg ℤ).tsum_eq r]
    refine tsum_congr (fun n => ?_)
    simp only [hr, Equiv.neg_apply]
    congr 1
    push_cast; ring
  have hrs : Summable r := by
    have h := summable_theta 2 (by omega) 1 (I * t) (1 / 2) him
    have h' := h.norm
    refine h'.congr (fun n => ?_)
    rw [h4, hterm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have e : (Real.pi / 2 * I * ((1 : ℤ) : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [e, Complex.norm_exp_ofReal_mul_I, mul_one]
    simp [hr]
  have hpos : 0 < ∑' n : ℤ, r n :=
    hrs.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have hr1 : (∑' n : ℤ, Real.exp (-(4 * Real.pi * t * ((n : ℝ) + ((1 : ℤ) : ℝ) / 4) ^ 2)))
      = ∑' n : ℤ, r n := by
    refine tsum_congr (fun n => ?_)
    simp [hr]
  have e1 : exp (Real.pi / 2 * I * ((1 : ℤ) : ℂ)) = I := by
    rw [Int.cast_one, mul_one, Complex.exp_pi_div_two_mul_I]
  have e2 : exp (Real.pi / 2 * I * ((-1 : ℤ) : ℂ)) = -I := by
    have e : (Real.pi / 2 * I * ((-1 : ℤ) : ℂ) : ℂ) = -(Real.pi / 2 * I) := by push_cast; ring
    rw [e, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  unfold alt
  rw [hth, hth, hr1, hsym, e1, e2]
  intro h
  have h2 : ((∑' n : ℤ, r n : ℝ) : ℂ) * (2 * I) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hpos.ne' (by exact_mod_cast h3)
  · exact (mul_ne_zero two_ne_zero I_ne_zero) h3

end Work16425

theorem OMA.solution : type_of% @OMA.S_mo_16425.main :=
  ⟨Work16425.theta_S, Work16425.theta_T, fun k l _ τ z h => Work16425.chi_S k l τ z h,
    Work16425.chi_T, Work16425.den_ne⟩
