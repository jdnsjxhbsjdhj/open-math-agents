import OMAReductions.R_rock_salt_densest_packing_of_two_sphere_sizes_R1

-- Credit: @longvvy

/-!
Proof of `OMA.R_rock_salt_densest_packing_of_two_sphere_sizes_R1.H2`:
every packing of `ℝ³` by spheres of radius `√2 - 1` has density at most
`(5 / 3 - √2) * π ≈ 0.793105`.

We prove this via a self-contained, non-periodic Cohn–Elkies (2003) 3D linear
programming bound using a degree-5 radial polynomial times a Gaussian:
1. By homothety scaling, any pure packing of radius `smallRadius` has the same
   density as a packing of radius `r₀ = (1 / 2) * √(u₀ / (2 * π))` with
   `u₀ = 59 / 10`.
2. We construct explicit rational degree-5 polynomials `P` and `Ph` such that
   `g(x) = P(2π ‖x‖²) exp(-π ‖x‖²)` and `gh(ξ) = Ph(2π ‖ξ‖²) exp(-π ‖ξ‖²)` are
   3D Fourier transforms of each other (proved from the 1D Hermite–Gaussian
   recursion and Fubini on `Fin 3`).
3. Explicit sum-of-squares factorizations give `P(u) ≤ 0` for all `u ≥ 59 / 10`
   and `Ph(v) ≥ 0` for all `v ≥ 0`.
4. Applying Bochner positivity to `ψ(ξ) = ∑_{p ∈ S} e^{-2π i ⟪ξ, p⟫} - λ ∫_B e^{-2π i ⟪ξ, y⟫} dy`
   on `B = ball 0 (R + M)` for a fixed large `M` and taking `limsup` as `R → ∞`
   yields density `≤ (π / 6) * (u₀ / (2 * π))^(3/2) * (P 0 / Ph 0) ≈ 0.791187 < (5 / 3 - √2) * π`.
-/

namespace RockSaltH2

open MeasureTheory Real Complex
open scoped ENNReal FourierTransform RealInnerProductSpace Pointwise

abbrev E3 : Type := OMA.S_rock_salt_densest_packing_of_two_sphere_sizes.E3
noncomputable abbrev density := OMA.S_rock_salt_densest_packing_of_two_sphere_sizes.density
abbrev IsPacking := OMA.S_rock_salt_densest_packing_of_two_sphere_sizes.IsPacking
noncomputable abbrev smallRadius := OMA.S_rock_salt_densest_packing_of_two_sphere_sizes.smallRadius

/-! ### Section 1: 1D Gaussian moments and Hermite–Fourier eigenfunctions -/

lemma integrable_abs_pow_mul_exp_neg_pi_sq (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ n * Real.exp (-π * x ^ 2)) := by
  have hbound : ∀ x : ℝ, |x| ^ n * Real.exp (-π * x ^ 2) ≤
      ((n.factorial : ℝ) * Real.exp (1 / (2 * π))) * Real.exp (-(π / 2) * x ^ 2) := by
    intro x
    have hpow : |x| ^ n ≤ (n.factorial : ℝ) * Real.exp |x| := by
      have h := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) n
      have hfac : (0 : ℝ) < n.factorial := by positivity
      calc |x| ^ n = (|x| ^ n / n.factorial) * n.factorial := by field_simp
        _ ≤ Real.exp |x| * n.factorial := by gcongr
        _ = (n.factorial : ℝ) * Real.exp |x| := by ring
    have hquad : |x| - (π / 2) * x ^ 2 ≤ 1 / (2 * π) := by
      have hpi : 0 < π := Real.pi_pos
      have hsq : 0 ≤ π ^ 2 * x ^ 2 - 2 * π * |x| + 1 := by
        rw [← sq_abs x]
        nlinarith [sq_nonneg (π * |x| - 1)]
      rw [le_div_iff₀ (by positivity : 0 < 2 * π)]
      linarith
    calc |x| ^ n * Real.exp (-π * x ^ 2)
        ≤ ((n.factorial : ℝ) * Real.exp |x|) * Real.exp (-π * x ^ 2) := by gcongr
      _ = (n.factorial : ℝ) * Real.exp (|x| - π * x ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (n.factorial : ℝ) * Real.exp (1 / (2 * π) - (π / 2) * x ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hquad])) (Nat.cast_nonneg _)
      _ = ((n.factorial : ℝ) * Real.exp (1 / (2 * π))) * Real.exp (-(π / 2) * x ^ 2) := by
            rw [sub_eq_add_neg, Real.exp_add, mul_assoc]; congr 3; ring
  refine Integrable.mono'
    (g := fun x : ℝ => ((n.factorial : ℝ) * Real.exp (1 / (2 * π))) * Real.exp (-(π / 2) * x ^ 2))
    ((integrable_exp_neg_mul_sq (by positivity : 0 < π / 2)).const_mul
      ((n.factorial : ℝ) * Real.exp (1 / (2 * π)))) ?_ ?_
  · fun_prop
  · filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    exact hbound x

lemma integrable_pow_mul_exp_neg_pi_sq (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-π * x ^ 2)) := by
  refine (integrable_abs_pow_mul_exp_neg_pi_sq n).mono' (by fun_prop) ?_
  filter_upwards with x
  simp [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Real Hermite polynomials satisfying `H₀ = 1` and `H_{m+1} = H_m' - X * H_m`. -/
noncomputable def hermiteP : ℕ → Polynomial ℝ
  | 0 => 1
  | m + 1 => Polynomial.derivative (hermiteP m) - Polynomial.X * hermiteP m

/-- Real 1D Fourier multiplier polynomials for `(2π x²)^j * exp(-π x²)`. -/
def Rpoly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, v => 1 - v
  | 2, v => v ^ 2 - 6 * v + 3
  | 3, v => -v ^ 3 + 15 * v ^ 2 - 45 * v + 15
  | 4, v => v ^ 4 - 28 * v ^ 3 + 210 * v ^ 2 - 420 * v + 105
  | 5, v => -v ^ 5 + 45 * v ^ 4 - 630 * v ^ 3 + 3150 * v ^ 2 - 4725 * v + 945
  | _ + 6, _ => 0

/-- 1D Hermite function `((-I) * √(2π) * x)^m * exp(-π x²)` as a complex function. -/
noncomputable def hermiteFn (m : ℕ) (x : ℝ) : ℂ :=
  (-Complex.I * (Real.sqrt (2 * π) : ℂ) * (x : ℂ)) ^ m * Complex.exp (-π * (x : ℂ) ^ 2)

lemma integrable_hermiteFn (m : ℕ) : Integrable (hermiteFn m) := by
  have h := (integrable_abs_pow_mul_exp_neg_pi_sq m).const_mul (Real.sqrt (2 * π) ^ m)
  refine h.mono' ?_ ?_
  · unfold hermiteFn; fun_prop
  · filter_upwards with x
    unfold hermiteFn
    rw [norm_mul, norm_pow, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real,
      Real.norm_eq_abs, mul_pow, Complex.norm_exp]
    have hre : (-(π : ℂ) * (x : ℂ) ^ 2).re = -π * x ^ 2 := by norm_cast
    rw [hre, mul_assoc]

lemma integrable_x_smul_hermiteFn (m : ℕ) : Integrable (fun x : ℝ => x • hermiteFn m x) := by
  have h := (integrable_abs_pow_mul_exp_neg_pi_sq (m + 1)).const_mul (Real.sqrt (2 * π) ^ m)
  refine h.mono' ?_ ?_
  · unfold hermiteFn; fun_prop
  · filter_upwards with x
    unfold hermiteFn
    rw [norm_smul, Real.norm_eq_abs, norm_mul, norm_pow, norm_mul, norm_mul, norm_neg,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_real, Real.norm_eq_abs, mul_pow, Complex.norm_exp]
    have hre : (-(π : ℂ) * (x : ℂ) ^ 2).re = -π * x ^ 2 := by norm_cast
    rw [hre, pow_succ]
    exact le_of_eq (by ring)

lemma fourier_hermiteFn (m : ℕ) :
    𝓕 (hermiteFn m) = fun t : ℝ =>
      (((hermiteP m).eval (Real.sqrt (2 * π) * t) : ℝ) : ℂ) * Complex.exp (-π * (t : ℂ) ^ 2) := by
  induction m with
  | zero =>
    ext t
    have h0 := fourier_gaussian_pi (b := (1 : ℂ)) (by norm_num)
    have hfn : hermiteFn 0 = fun x : ℝ => Complex.exp (-π * (1 : ℂ) * (x : ℂ) ^ 2) := by
      ext x; simp [hermiteFn]
    rw [hfn, h0]
    simp [hermiteP]
  | succ m ih =>
    ext t
    set c : ℝ := Real.sqrt (2 * π)
    have hcpos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hcsq : c ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
    have hd1 : HasDerivAt (𝓕 (hermiteFn m))
        (𝓕 (fun x : ℝ => (-2 * π * Complex.I * (x : ℂ)) • hermiteFn m x) t) t :=
      Real.hasDerivAt_fourier (integrable_hermiteFn m) (integrable_x_smul_hermiteFn m) t
    have hp_deriv : HasDerivAt (fun s : ℝ => (hermiteP m).eval (c * s))
        (((Polynomial.derivative (hermiteP m)).eval (c * t)) * c) t := by
      have h1 : HasDerivAt (fun s : ℝ => (hermiteP m).eval s)
          ((Polynomial.derivative (hermiteP m)).eval (c * t)) (c * t) :=
        Polynomial.hasDerivAt (hermiteP m) (c * t)
      have h2 : HasDerivAt (fun s : ℝ => c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      exact h1.comp t h2
    have hp_c : HasDerivAt (fun s : ℝ => (((hermiteP m).eval (c * s) : ℝ) : ℂ))
        ((((Polynomial.derivative (hermiteP m)).eval (c * t) * c : ℝ) : ℂ)) t :=
      hp_deriv.ofReal_comp
    have hexp_d : HasDerivAt (fun s : ℝ => Complex.exp (-π * (s : ℂ) ^ 2))
        (Complex.exp (-π * (t : ℂ) ^ 2) * (-2 * π * (t : ℂ))) t := by
      have hpoly : HasDerivAt (fun s : ℝ => -(π : ℂ) * (s : ℂ) ^ 2) (-2 * (π : ℂ) * (t : ℂ)) t := by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
        have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2) (2 * (t : ℂ)) t := by
          have hmul := h1.mul h1
          have heq_f : (fun s : ℝ => (s : ℂ) ^ 2) = (fun s : ℝ => (s : ℂ)) * (fun s : ℝ => (s : ℂ)) := by
            ext s; simp [pow_two]
          rw [heq_f]
          simp only [one_mul, mul_one, ← two_mul] at hmul
          exact hmul
        have h3 := h2.const_mul (-(π : ℂ))
        simpa only [show -(π : ℂ) * (2 * (t : ℂ)) = -2 * (π : ℂ) * (t : ℂ) by ring] using h3
      exact hpoly.cexp
    have hd2 : HasDerivAt (𝓕 (hermiteFn m))
        (((c : ℂ) * (((hermiteP (m + 1)).eval (c * t) : ℝ) : ℂ)) *
          Complex.exp (-π * (t : ℂ) ^ 2)) t := by
      rw [ih]
      have hprod := hp_c.mul hexp_d
      refine hprod.congr_deriv ?_
      simp only [hermiteP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Complex.ofReal_sub, Complex.ofReal_mul]
      have hcsq_c : (c : ℂ) ^ 2 = 2 * (π : ℂ) := by exact_mod_cast hcsq
      change (((Polynomial.derivative (hermiteP m)).eval (c * t) : ℝ) : ℂ) * (c : ℂ) *
          Complex.exp (-(π : ℂ) * (t : ℂ) ^ 2) +
        (((hermiteP m).eval (c * t) : ℝ) : ℂ) *
          (Complex.exp (-(π : ℂ) * (t : ℂ) ^ 2) * (-2 * (π : ℂ) * (t : ℂ))) =
        (c : ℂ) * ((((Polynomial.derivative (hermiteP m)).eval (c * t) : ℝ) : ℂ) -
          (c : ℂ) * (t : ℂ) * (((hermiteP m).eval (c * t) : ℝ) : ℂ)) *
          Complex.exp (-(π : ℂ) * (t : ℂ) ^ 2)
      linear_combination (((hermiteP m).eval (c * t) : ℝ) : ℂ) * (t : ℂ) *
        Complex.exp (-(π : ℂ) * (t : ℂ) ^ 2) * hcsq_c
    have heq := hd1.unique hd2
    have hsmul : (fun x : ℝ => (-2 * π * Complex.I * (x : ℂ)) • hermiteFn m x) =
        fun x : ℝ => (c : ℂ) • hermiteFn (m + 1) x := by
      ext x
      simp only [hermiteFn, smul_eq_mul, pow_succ]
      have hcsq_c : (c : ℂ) ^ 2 = 2 * (π : ℂ) := by exact_mod_cast hcsq
      calc (-2 * (π : ℂ) * Complex.I * (x : ℂ)) *
              ((-Complex.I * (c : ℂ) * (x : ℂ)) ^ m * Complex.exp (-(π : ℂ) * (x : ℂ) ^ 2))
          = (-(c : ℂ) ^ 2 * Complex.I * (x : ℂ)) *
              ((-Complex.I * (c : ℂ) * (x : ℂ)) ^ m * Complex.exp (-(π : ℂ) * (x : ℂ) ^ 2)) := by
                rw [hcsq_c]; ring
        _ = (c : ℂ) * ((-Complex.I * (c : ℂ) * (x : ℂ)) ^ m * (-Complex.I * (c : ℂ) * (x : ℂ)) *
              Complex.exp (-(π : ℂ) * (x : ℂ) ^ 2)) := by ring
    rw [hsmul] at heq
    have hlin : 𝓕 (fun x : ℝ => (c : ℂ) • hermiteFn (m + 1) x) t =
        (c : ℂ) * 𝓕 (hermiteFn (m + 1)) t := by
      simp only [Real.fourier_eq', smul_eq_mul]
      rw [← integral_const_mul]
      congr 1 with x
      ring
    rw [hlin] at heq
    have hcne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcpos.ne'
    have heq' : (c : ℂ) * 𝓕 (hermiteFn (m + 1)) t =
        (c : ℂ) * ((((hermiteP (m + 1)).eval (c * t) : ℝ) : ℂ) *
          Complex.exp (-(π : ℂ) * (t : ℂ) ^ 2)) := by
      rw [heq]; ring
    exact mul_left_cancel₀ hcne heq'

lemma hermiteP_even_eq_Rpoly (j : ℕ) (hj : j ≤ 5) (s : ℝ) :
    (-1 : ℝ) ^ j * (hermiteP (2 * j)).eval s = Rpoly j (s ^ 2) := by
  interval_cases j <;>
    simp [hermiteP, Rpoly, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_one] <;>
    ring

lemma fourier_u_pow (j : ℕ) (hj : j ≤ 5) (t : ℝ) :
    ∫ x : ℝ, (((2 * π * x ^ 2) ^ j * Real.exp (-π * x ^ 2) : ℝ) : ℂ) *
        Complex.exp (-2 * π * Complex.I * (x : ℂ) * (t : ℂ)) =
      ((Rpoly j (2 * π * t ^ 2) * Real.exp (-π * t ^ 2) : ℝ) : ℂ) := by
  have h := congr_fun (fourier_hermiteFn (2 * j)) t
  have hcsq : Real.sqrt (2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  have hcsq_c : (Real.sqrt (2 * π) : ℂ) ^ 2 = 2 * (π : ℂ) := by exact_mod_cast hcsq
  have hfn : ∀ x : ℝ, hermiteFn (2 * j) x =
      ((-1 : ℂ) ^ j) * (((2 * π * x ^ 2) ^ j * Real.exp (-π * x ^ 2) : ℝ) : ℂ) := by
    intro x
    unfold hermiteFn
    have h1 : (-Complex.I) ^ 2 = (-1 : ℂ) := by simp
    calc (-Complex.I * (Real.sqrt (2 * π) : ℂ) * (x : ℂ)) ^ (2 * j) *
            Complex.exp (-(π : ℂ) * (x : ℂ) ^ 2)
        = ((-Complex.I) ^ 2 * (Real.sqrt (2 * π) : ℂ) ^ 2 * (x : ℂ) ^ 2) ^ j *
            Complex.exp (-(π : ℂ) * (x : ℂ) ^ 2) := by
            congr 1; rw [pow_mul]; congr 1; ring
      _ = ((-1 : ℂ) * (2 * (π : ℂ)) * (x : ℂ) ^ 2) ^ j *
            Complex.exp (-(π : ℂ) * (x : ℂ) ^ 2) := by
            rw [h1, hcsq_c]
      _ = (-1 : ℂ) ^ j * ((2 * (π : ℂ) * (x : ℂ) ^ 2) ^ j *
            Complex.exp (-(π : ℂ) * (x : ℂ) ^ 2)) := by
            rw [show (-1 : ℂ) * (2 * (π : ℂ)) * (x : ℂ) ^ 2 =
              (-1 : ℂ) * (2 * (π : ℂ) * (x : ℂ) ^ 2) by ring, mul_pow, mul_assoc]
      _ = (-1 : ℂ) ^ j * (((2 * π * x ^ 2) ^ j * Real.exp (-π * x ^ 2) : ℝ) : ℂ) := by
            rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_pow]
            push_cast
            rfl
  rw [Real.fourier_eq'] at h
  simp_rw [hfn, smul_eq_mul] at h
  have hpull' : (∫ v : ℝ, Complex.exp (↑(-2 * π * ⟪v, t⟫) * Complex.I) *
        ((-1 : ℂ) ^ j * (((2 * π * v ^ 2) ^ j * Real.exp (-π * v ^ 2) : ℝ) : ℂ))) =
      (-1 : ℂ) ^ j * ∫ v : ℝ, (((2 * π * v ^ 2) ^ j * Real.exp (-π * v ^ 2) : ℝ) : ℂ) *
        Complex.exp (-2 * π * Complex.I * (v : ℂ) * (t : ℂ)) := by
    rw [← integral_const_mul]
    congr 1 with v
    have hinner : ⟪v, t⟫ = v * t := by simp [RCLike.inner_apply, mul_comm]
    rw [hinner]
    push_cast
    ring_nf
  rw [hpull'] at h
  have hmul := congr_arg ((-1 : ℂ) ^ j * ·) h
  have hinv : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
    rw [← mul_pow]; norm_num
  rw [← mul_assoc, hinv, one_mul] at hmul
  rw [hmul]
  have hRp := hermiteP_even_eq_Rpoly j hj (Real.sqrt (2 * π) * t)
  rw [mul_pow, hcsq] at hRp
  have hRp_c : (-1 : ℂ) ^ j * (((hermiteP (2 * j)).eval (Real.sqrt (2 * π) * t) : ℝ) : ℂ) =
      (Rpoly j (2 * π * t ^ 2) : ℂ) := by exact_mod_cast hRp
  rw [← mul_assoc, hRp_c, Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  ring

/-! ### Section 2: 3D Fourier transform via Fubini on `Fin 3` -/

lemma integrable_u_pow_exp (j : ℕ) :
    Integrable (fun x : ℝ => (((2 * π * x ^ 2) ^ j * Real.exp (-π * x ^ 2) : ℝ) : ℂ)) := by
  have h : Integrable (fun x : ℝ => ((2 * π) ^ j * (x ^ (2 * j) * Real.exp (-π * x ^ 2)) : ℝ)) :=
    (integrable_pow_mul_exp_neg_pi_sq (2 * j)).const_mul ((2 * π) ^ j)
  refine (Complex.ofRealCLM.integrable_comp h).congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [Function.comp_apply, Complex.ofRealCLM_apply]
  congr 1
  rw [mul_pow, pow_mul]
  ring

lemma integrable_u_pow_exp_char (j : ℕ) (t : ℝ) :
    Integrable (fun x : ℝ => (((2 * π * x ^ 2) ^ j * Real.exp (-π * x ^ 2) : ℝ) : ℂ) *
      Complex.exp (-2 * π * Complex.I * (x : ℂ) * (t : ℂ))) := by
  refine (integrable_u_pow_exp j).norm.mono' ?_ ?_
  · fun_prop
  · filter_upwards with x
    rw [norm_mul, Complex.norm_exp]
    have hre : (-2 * (π : ℂ) * Complex.I * (x : ℂ) * (t : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero, mul_one]

lemma integrable_E3_prod (g : Fin 3 → ℝ → ℂ) (hg : ∀ i, Integrable (g i)) :
    Integrable (fun x : E3 => ∏ i : Fin 3, g i (x i)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  exact Integrable.fintype_prod hg

lemma integral_E3_prod (g : Fin 3 → ℝ → ℂ) :
    ∫ x : E3, ∏ i : Fin 3, g i (x i) = ∏ i : Fin 3, ∫ t : ℝ, g i t := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  exact integral_fintype_prod_volume_eq_prod g

lemma E3_norm_sq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

lemma E3_inner_eq (x y : E3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

lemma integrable_E3_mono (i j k : ℕ) :
    Integrable (fun x : E3 =>
      (((2 * π * x 0 ^ 2) ^ i * (2 * π * x 1 ^ 2) ^ j * (2 * π * x 2 ^ 2) ^ k *
        Real.exp (-π * ‖x‖ ^ 2) : ℝ) : ℂ)) := by
  let g : Fin 3 → ℝ → ℂ := fun m t =>
    (((2 * π * t ^ 2) ^ (match m with | 0 => i | 1 => j | 2 => k) *
      Real.exp (-π * t ^ 2) : ℝ) : ℂ)
  refine (integrable_E3_prod g (fun m => integrable_u_pow_exp _)).congr
    (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Fin.prod_univ_three, E3_norm_sq,
    show -π * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) = -π * x 0 ^ 2 + -π * x 1 ^ 2 + -π * x 2 ^ 2 by ring,
    Real.exp_add, Real.exp_add]
  simp only [g, Complex.ofReal_mul]
  ring

lemma fourier_E3_mono (i j k : ℕ) (hi : i ≤ 5) (hj : j ≤ 5) (hk : k ≤ 5) (ξ : E3) :
    ∫ x : E3,
      (((2 * π * x 0 ^ 2) ^ i * (2 * π * x 1 ^ 2) ^ j * (2 * π * x 2 ^ 2) ^ k *
        Real.exp (-π * ‖x‖ ^ 2) : ℝ) : ℂ) *
      Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫ : ℂ)) =
    ((Rpoly i (2 * π * ξ 0 ^ 2) * Rpoly j (2 * π * ξ 1 ^ 2) * Rpoly k (2 * π * ξ 2 ^ 2) *
      Real.exp (-π * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  let deg : Fin 3 → ℕ := fun m => match m with | 0 => i | 1 => j | 2 => k
  let g : Fin 3 → ℝ → ℂ := fun m t =>
    (((2 * π * t ^ 2) ^ deg m * Real.exp (-π * t ^ 2) : ℝ) : ℂ) *
      Complex.exp (-2 * π * Complex.I * (t : ℂ) * (ξ m : ℂ))
  have hcongr : (fun x : E3 =>
      (((2 * π * x 0 ^ 2) ^ i * (2 * π * x 1 ^ 2) ^ j * (2 * π * x 2 ^ 2) ^ k *
        Real.exp (-π * ‖x‖ ^ 2) : ℝ) : ℂ) *
      Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫ : ℂ))) =
      fun x : E3 => ∏ m : Fin 3, g m (x m) := by
    ext x
    rw [Fin.prod_univ_three, E3_norm_sq, E3_inner_eq]
    simp only [g, deg]
    rw [show -π * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) = -π * x 0 ^ 2 + -π * x 1 ^ 2 + -π * x 2 ^ 2 by ring,
      Real.exp_add, Real.exp_add]
    have hexp_c : Complex.exp (-2 * π * Complex.I * (((x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2 : ℝ) : ℂ))) =
        Complex.exp (-2 * π * Complex.I * (x 0 : ℂ) * (ξ 0 : ℂ)) *
        Complex.exp (-2 * π * Complex.I * (x 1 : ℂ) * (ξ 1 : ℂ)) *
        Complex.exp (-2 * π * Complex.I * (x 2 : ℂ) * (ξ 2 : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp_c]
    push_cast
    ring
  rw [hcongr, integral_E3_prod, Fin.prod_univ_three]
  simp only [g, deg]
  rw [fourier_u_pow i hi (ξ 0), fourier_u_pow j hj (ξ 1), fourier_u_pow k hk (ξ 2), E3_norm_sq]
  rw [show -π * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) = -π * ξ 0 ^ 2 + -π * ξ 1 ^ 2 + -π * ξ 2 ^ 2 by ring,
    Real.exp_add, Real.exp_add]
  push_cast
  ring

lemma integrable_E3_mono_char (i j k : ℕ) (ξ : E3) :
    Integrable (fun x : E3 =>
      (((2 * π * x 0 ^ 2) ^ i * (2 * π * x 1 ^ 2) ^ j * (2 * π * x 2 ^ 2) ^ k *
        Real.exp (-π * ‖x‖ ^ 2) : ℝ) : ℂ) *
      Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫ : ℂ))) := by
  refine (integrable_E3_mono i j k).norm.mono' ?_ ?_
  · fun_prop
  · filter_upwards with x
    rw [norm_mul, Complex.norm_exp]
    have hre : (-2 * (π : ℂ) * Complex.I * (⟪x, ξ⟫ : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero, mul_one]

/-- Helper for combining a single monomial term in the 3D Fourier transform. -/
lemma fourier_E3_term (c : ℝ) (i j k : ℕ) (hi : i ≤ 5) (hj : j ≤ 5) (hk : k ≤ 5) (ξ : E3) :
    ∫ x : E3,
      ((c * (2 * π * x 0 ^ 2) ^ i * (2 * π * x 1 ^ 2) ^ j * (2 * π * x 2 ^ 2) ^ k *
        Real.exp (-π * ‖x‖ ^ 2) : ℝ) : ℂ) *
      Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫ : ℂ)) =
    ((c * Rpoly i (2 * π * ξ 0 ^ 2) * Rpoly j (2 * π * ξ 1 ^ 2) * Rpoly k (2 * π * ξ 2 ^ 2) *
      Real.exp (-π * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  have heq : (fun x : E3 =>
      ((c * (2 * π * x 0 ^ 2) ^ i * (2 * π * x 1 ^ 2) ^ j * (2 * π * x 2 ^ 2) ^ k *
        Real.exp (-π * ‖x‖ ^ 2) : ℝ) : ℂ) *
      Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫ : ℂ))) =
      fun x : E3 => (c : ℂ) *
        ((((2 * π * x 0 ^ 2) ^ i * (2 * π * x 1 ^ 2) ^ j * (2 * π * x 2 ^ 2) ^ k *
          Real.exp (-π * ‖x‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫ : ℂ))) := by
    ext x; push_cast; ring
  rw [heq, integral_const_mul, fourier_E3_mono i j k hi hj hk ξ]
  push_cast; ring

lemma integrable_E3_term_char (c : ℝ) (i j k : ℕ) (ξ : E3) :
    Integrable (fun x : E3 =>
      ((c * (2 * π * x 0 ^ 2) ^ i * (2 * π * x 1 ^ 2) ^ j * (2 * π * x 2 ^ 2) ^ k *
        Real.exp (-π * ‖x‖ ^ 2) : ℝ) : ℂ) *
      Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫ : ℂ))) := by
  refine ((integrable_E3_mono_char i j k ξ).const_mul (c : ℂ)).congr
    (Filter.Eventually.of_forall fun x => ?_)
  push_cast; ring

/-- 3D radial Fourier multiplier polynomials for `(2π ‖x‖²)^m * exp(-π ‖x‖²)`. -/
def Mpoly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, v => 3 - v
  | 2, v => v ^ 2 - 10 * v + 15
  | 3, v => -v ^ 3 + 21 * v ^ 2 - 105 * v + 105
  | 4, v => v ^ 4 - 36 * v ^ 3 + 378 * v ^ 2 - 1260 * v + 945
  | 5, v => -v ^ 5 + 55 * v ^ 4 - 990 * v ^ 3 + 6930 * v ^ 2 - 17325 * v + 10395
  | _ + 6, _ => 0

/-- Explicit monomial list for `(u₀ + u₁ + u₂)^m` with `m ≤ 5`. -/
def multinomTerms : ℕ → List (ℝ × ℕ × ℕ × ℕ)
  | 0 => [(1, 0, 0, 0)]
  | 1 => [(1, 1, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1)]
  | 2 => [(1, 2, 0, 0), (1, 0, 2, 0), (1, 0, 0, 2),
          (2, 1, 1, 0), (2, 1, 0, 1), (2, 0, 1, 1)]
  | 3 => [(1, 3, 0, 0), (1, 0, 3, 0), (1, 0, 0, 3),
          (3, 2, 1, 0), (3, 2, 0, 1), (3, 1, 2, 0),
          (3, 0, 2, 1), (3, 1, 0, 2), (3, 0, 1, 2),
          (6, 1, 1, 1)]
  | 4 => [(1, 4, 0, 0), (1, 0, 4, 0), (1, 0, 0, 4),
          (4, 3, 1, 0), (4, 3, 0, 1), (4, 1, 3, 0),
          (4, 0, 3, 1), (4, 1, 0, 3), (4, 0, 1, 3),
          (6, 2, 2, 0), (6, 2, 0, 2), (6, 0, 2, 2),
          (12, 2, 1, 1), (12, 1, 2, 1), (12, 1, 1, 2)]
  | 5 => [(1, 5, 0, 0), (1, 0, 5, 0), (1, 0, 0, 5),
          (5, 4, 1, 0), (5, 4, 0, 1), (5, 1, 4, 0),
          (5, 0, 4, 1), (5, 1, 0, 4), (5, 0, 1, 4),
          (10, 3, 2, 0), (10, 3, 0, 2), (10, 2, 3, 0),
          (10, 0, 3, 2), (10, 2, 0, 3), (10, 0, 2, 3),
          (20, 3, 1, 1), (20, 1, 3, 1), (20, 1, 1, 3),
          (30, 2, 2, 1), (30, 2, 1, 2), (30, 1, 2, 2)]
  | _ + 6 => []

lemma multinomTerms_deg (m : ℕ) (hm : m ≤ 5) (t : ℝ × ℕ × ℕ × ℕ) (ht : t ∈ multinomTerms m) :
    t.2.1 ≤ 5 ∧ t.2.2.1 ≤ 5 ∧ t.2.2.2 ≤ 5 := by
  interval_cases m <;> simp only [multinomTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  · rcases ht with rfl; norm_num
  · rcases ht with rfl | rfl | rfl <;> norm_num
  · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma multinomTerms_expand (m : ℕ) (hm : m ≤ 5) (u0 u1 u2 : ℝ) :
    (u0 + u1 + u2) ^ m =
      ((multinomTerms m).map (fun t => t.1 * u0 ^ t.2.1 * u1 ^ t.2.2.1 * u2 ^ t.2.2.2)).sum := by
  interval_cases m <;> simp [multinomTerms] <;> ring

lemma multinomTerms_Mpoly (m : ℕ) (hm : m ≤ 5) (v0 v1 v2 : ℝ) :
    ((multinomTerms m).map (fun t =>
      t.1 * Rpoly t.2.1 v0 * Rpoly t.2.2.1 v1 * Rpoly t.2.2.2 v2)).sum =
      Mpoly m (v0 + v1 + v2) := by
  interval_cases m <;> simp [multinomTerms, Rpoly, Mpoly] <;> ring

lemma integrable_E3_norm_pow (m : ℕ) (hm : m ≤ 5) :
    Integrable (fun x : E3 => (2 * π * ‖x‖ ^ 2) ^ m * Real.exp (-π * ‖x‖ ^ 2)) := by
  have hlist : ∀ (l : List (ℝ × ℕ × ℕ × ℕ)),
      Integrable (fun x : E3 =>
        (l.map (fun t => t.1 * (2 * π * x 0 ^ 2) ^ t.2.1 * (2 * π * x 1 ^ 2) ^ t.2.2.1 *
          (2 * π * x 2 ^ 2) ^ t.2.2.2 * Real.exp (-π * ‖x‖ ^ 2))).sum) := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hhd : Integrable (fun x : E3 =>
          hd.1 * (2 * π * x 0 ^ 2) ^ hd.2.1 * (2 * π * x 1 ^ 2) ^ hd.2.2.1 *
          (2 * π * x 2 ^ 2) ^ hd.2.2.2 * Real.exp (-π * ‖x‖ ^ 2)) := by
        have h0 := (Complex.reCLM.integrable_comp (integrable_E3_mono hd.2.1 hd.2.2.1 hd.2.2.2)).const_mul hd.1
        refine h0.congr (Filter.Eventually.of_forall fun x => ?_)
        dsimp only [Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re]
        ring
      exact hhd.add ih
  refine (hlist (multinomTerms m)).congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [E3_norm_sq, show 2 * π * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) =
      2 * π * x 0 ^ 2 + 2 * π * x 1 ^ 2 + 2 * π * x 2 ^ 2 by ring,
    multinomTerms_expand m hm]
  induction (multinomTerms m) with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, ih]

lemma fourier_E3_list_terms (l : List (ℝ × ℕ × ℕ × ℕ))
    (hl : ∀ t ∈ l, t.2.1 ≤ 5 ∧ t.2.2.1 ≤ 5 ∧ t.2.2.2 ≤ 5) (ξ : E3) :
    ∫ x : E3,
      ((l.map (fun t => t.1 * (2 * π * x 0 ^ 2) ^ t.2.1 * (2 * π * x 1 ^ 2) ^ t.2.2.1 *
        (2 * π * x 2 ^ 2) ^ t.2.2.2 * Real.exp (-π * ‖x‖ ^ 2))).sum : ℝ) *
      Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫ : ℂ)) =
    (((l.map (fun t =>
      t.1 * Rpoly t.2.1 (2 * π * ξ 0 ^ 2) * Rpoly t.2.2.1 (2 * π * ξ 1 ^ 2) *
        Rpoly t.2.2.2 (2 * π * ξ 2 ^ 2))).sum *
      Real.exp (-π * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    have hhd_deg := hl hd (by simp)
    have htl_deg : ∀ t ∈ tl, t.2.1 ≤ 5 ∧ t.2.2.1 ≤ 5 ∧ t.2.2.2 ≤ 5 :=
      fun t ht => hl t (by simp [ht])
    have hint_hd := integrable_E3_term_char hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 ξ
    have hint_tl : Integrable (fun x : E3 =>
        ((tl.map (fun t => t.1 * (2 * π * x 0 ^ 2) ^ t.2.1 * (2 * π * x 1 ^ 2) ^ t.2.2.1 *
          (2 * π * x 2 ^ 2) ^ t.2.2.2 * Real.exp (-π * ‖x‖ ^ 2))).sum : ℝ) *
        Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫ : ℂ))) := by
      clear ih hhd_deg hl htl_deg
      induction tl with
      | nil => simp
      | cons a b ihb =>
        simp only [List.map_cons, List.sum_cons, Complex.ofReal_add, add_mul]
        exact (integrable_E3_term_char a.1 a.2.1 a.2.2.1 a.2.2.2 ξ).add ihb
    simp only [List.map_cons, List.sum_cons, Complex.ofReal_add, add_mul]
    rw [integral_add hint_hd hint_tl,
      fourier_E3_term hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 hhd_deg.1 hhd_deg.2.1 hhd_deg.2.2 ξ,
      ih htl_deg]

lemma fourier_E3_norm_pow (m : ℕ) (hm : m ≤ 5) (ξ : E3) :
    ∫ x : E3, (((2 * π * ‖x‖ ^ 2) ^ m * Real.exp (-π * ‖x‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫ : ℂ)) =
      ((Mpoly m (2 * π * ‖ξ‖ ^ 2) * Real.exp (-π * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  have hcongr : (fun x : E3 => (((2 * π * ‖x‖ ^ 2) ^ m * Real.exp (-π * ‖x‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫ : ℂ))) =
      fun x : E3 =>
        (((multinomTerms m).map (fun t =>
          t.1 * (2 * π * x 0 ^ 2) ^ t.2.1 * (2 * π * x 1 ^ 2) ^ t.2.2.1 *
            (2 * π * x 2 ^ 2) ^ t.2.2.2 * Real.exp (-π * ‖x‖ ^ 2))).sum : ℝ) *
        Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫ : ℂ)) := by
    ext x
    congr 2
    rw [E3_norm_sq, show 2 * π * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) =
        2 * π * x 0 ^ 2 + 2 * π * x 1 ^ 2 + 2 * π * x 2 ^ 2 by ring,
      multinomTerms_expand m hm]
    induction (multinomTerms m) with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]
  rw [hcongr, fourier_E3_list_terms (multinomTerms m) (multinomTerms_deg m hm) ξ,
    multinomTerms_Mpoly m hm, E3_norm_sq]
  congr 3
  ring

/-! ### Section 3: Exact rational degree-5 magic polynomial & SOS certificates -/

noncomputable def u0 : ℝ := 59 / 10

noncomputable def magicP (u : ℝ) : ℝ :=
  -u ^ 5 + (1127 / 30) * u ^ 4 - (73703 / 180) * u ^ 3 +
    (647909 / 600) * u ^ 2 - (355079 / 150) * u + 39779983 / 1800

noncomputable def magicPh (v : ℝ) : ℝ :=
  v ^ 5 - (523 / 30) * v ^ 4 + (8471 / 180) * v ^ 3 -
    (49727 / 200) * v ^ 2 + (682969 / 150) * v + 11977397 / 900

lemma magicP_factor (u : ℝ) :
    magicP u = (59 / 10 - u) * (u - 17) ^ 2 * ((u + 7 / 6) ^ 2 + 58 / 5) := by
  unfold magicP; ring

lemma magicP_nonpos {u : ℝ} (hu : u0 ≤ u) : magicP u ≤ 0 := by
  rw [magicP_factor]
  unfold u0 at hu
  have h1 : 59 / 10 - u ≤ 0 := by linarith
  have h2 : 0 ≤ (u - 17) ^ 2 * ((u + 7 / 6) ^ 2 + 58 / 5) := by positivity
  nlinarith

lemma magicPh_sos (v : ℝ) :
    magicPh v = (v + 23 / 10) *
      ((v ^ 2 - (148 / 15) * v - 22) ^ 2 +
        (1 / (4 * (11729 / 300))) * (2 * (11729 / 300) * v - 1007323 / 1125) ^ 2 +
        (134470039 / 253125) / (4 * (11729 / 300))) + 14847611 / 37500 := by
  unfold magicPh; field_simp; ring

lemma magicPh_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ magicPh v := by
  rw [magicPh_sos]
  have h1 : 0 ≤ v + 23 / 10 := by linarith
  have h2 : 0 ≤ (v ^ 2 - (148 / 15) * v - 22) ^ 2 +
      (1 / (4 * (11729 / 300))) * (2 * (11729 / 300) * v - 1007323 / 1125) ^ 2 +
      (134470039 / 253125) / (4 * (11729 / 300)) := by positivity
  nlinarith

lemma magicP_zero_pos : 0 < magicP 0 := by unfold magicP; norm_num
lemma magicPh_zero_pos : 0 < magicPh 0 := by unfold magicPh; norm_num

noncomputable def gFn (x : E3) : ℝ := magicP (2 * π * ‖x‖ ^ 2) * Real.exp (-π * ‖x‖ ^ 2)
noncomputable def ghFn (ξ : E3) : ℝ := magicPh (2 * π * ‖ξ‖ ^ 2) * Real.exp (-π * ‖ξ‖ ^ 2)

lemma gFn_even (x : E3) : gFn (-x) = gFn x := by simp [gFn]
lemma ghFn_even (ξ : E3) : ghFn (-ξ) = ghFn ξ := by simp [ghFn]

lemma gFn_nonpos_of_norm {x : E3} (hx : u0 ≤ 2 * π * ‖x‖ ^ 2) : gFn x ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (magicP_nonpos hx) (Real.exp_pos _).le

lemma ghFn_nonneg (ξ : E3) : 0 ≤ ghFn ξ :=
  mul_nonneg (magicPh_nonneg (by positivity)) (Real.exp_pos _).le

lemma gFn_zero : gFn 0 = magicP 0 := by simp [gFn]
lemma ghFn_zero : ghFn 0 = magicPh 0 := by simp [ghFn]

lemma integrable_E3_poly_exp (a0 a1 a2 a3 a4 a5 : ℝ) :
    Integrable (fun x : E3 =>
      (a5 * (2 * π * ‖x‖ ^ 2) ^ 5 + a4 * (2 * π * ‖x‖ ^ 2) ^ 4 +
       a3 * (2 * π * ‖x‖ ^ 2) ^ 3 + a2 * (2 * π * ‖x‖ ^ 2) ^ 2 +
       a1 * (2 * π * ‖x‖ ^ 2) ^ 1 + a0 * (2 * π * ‖x‖ ^ 2) ^ 0) * Real.exp (-π * ‖x‖ ^ 2)) := by
  have h : ∀ m : ℕ, m ≤ 5 → ∀ a : ℝ,
      Integrable (fun x : E3 => a * ((2 * π * ‖x‖ ^ 2) ^ m * Real.exp (-π * ‖x‖ ^ 2))) :=
    fun m hm a => (integrable_E3_norm_pow m hm).const_mul a
  refine (((((h 5 (by norm_num) a5).add (h 4 (by norm_num) a4)).add
    (h 3 (by norm_num) a3)).add (h 2 (by norm_num) a2)).add
    (h 1 (by norm_num) a1)).add (h 0 (by norm_num) a0) |>.congr
    (Filter.Eventually.of_forall fun x => by dsimp only [Pi.add_apply]; ring)

lemma integrable_gFn : Integrable gFn :=
  (integrable_E3_poly_exp (39779983 / 1800) (-355079 / 150) (647909 / 600)
    (-73703 / 180) (1127 / 30) (-1)).congr
    (Filter.Eventually.of_forall fun x => by unfold gFn magicP; ring)

lemma integrable_ghFn : Integrable ghFn :=
  (integrable_E3_poly_exp (11977397 / 900) (682969 / 150) (-49727 / 200)
    (8471 / 180) (-523 / 30) 1).congr
    (Filter.Eventually.of_forall fun x => by unfold ghFn magicPh; ring)

lemma integrable_E3_norm_pow_char (m : ℕ) (hm : m ≤ 5) (ξ : E3) :
    Integrable (fun x : E3 => (((2 * π * ‖x‖ ^ 2) ^ m * Real.exp (-π * ‖x‖ ^ 2) : ℝ) : ℂ) *
      Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫ : ℂ))) := by
  refine (integrable_E3_norm_pow m hm).mono' (by fun_prop) ?_
  filter_upwards with x
  rw [norm_mul, Complex.norm_exp]
  have hre : (-2 * (π : ℂ) * Complex.I * (⟪x, ξ⟫ : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

lemma fourier_E3_poly_exp (a0 a1 a2 a3 a4 a5 : ℝ) (ξ : E3) :
    ∫ x : E3,
      (((a5 * (2 * π * ‖x‖ ^ 2) ^ 5 + a4 * (2 * π * ‖x‖ ^ 2) ^ 4 +
         a3 * (2 * π * ‖x‖ ^ 2) ^ 3 + a2 * (2 * π * ‖x‖ ^ 2) ^ 2 +
         a1 * (2 * π * ‖x‖ ^ 2) ^ 1 + a0 * (2 * π * ‖x‖ ^ 2) ^ 0) *
        Real.exp (-π * ‖x‖ ^ 2) : ℝ) : ℂ) *
      Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫ : ℂ)) =
    (((a5 * Mpoly 5 (2 * π * ‖ξ‖ ^ 2) + a4 * Mpoly 4 (2 * π * ‖ξ‖ ^ 2) +
       a3 * Mpoly 3 (2 * π * ‖ξ‖ ^ 2) + a2 * Mpoly 2 (2 * π * ‖ξ‖ ^ 2) +
       a1 * Mpoly 1 (2 * π * ‖ξ‖ ^ 2) + a0 * Mpoly 0 (2 * π * ‖ξ‖ ^ 2)) *
      Real.exp (-π * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  let f : ℕ → ℝ → E3 → ℂ := fun m a x =>
    (a : ℂ) * ((((2 * π * ‖x‖ ^ 2) ^ m * Real.exp (-π * ‖x‖ ^ 2) : ℝ) : ℂ) *
      Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫ : ℂ)))
  have hf : ∀ m hm a, Integrable (f m a) :=
    fun m hm a => (integrable_E3_norm_pow_char m hm ξ).const_mul (a : ℂ)
  have heq : (fun x : E3 =>
      (((a5 * (2 * π * ‖x‖ ^ 2) ^ 5 + a4 * (2 * π * ‖x‖ ^ 2) ^ 4 +
         a3 * (2 * π * ‖x‖ ^ 2) ^ 3 + a2 * (2 * π * ‖x‖ ^ 2) ^ 2 +
         a1 * (2 * π * ‖x‖ ^ 2) ^ 1 + a0 * (2 * π * ‖x‖ ^ 2) ^ 0) *
        Real.exp (-π * ‖x‖ ^ 2) : ℝ) : ℂ) *
      Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫ : ℂ))) =
      fun x : E3 => f 5 a5 x + f 4 a4 x + f 3 a3 x + f 2 a2 x + f 1 a1 x + f 0 a0 x := by
    ext x; dsimp only [f]; push_cast; ring
  rw [heq]
  have h1 := integral_add (((((hf 5 (by norm_num) a5).add (hf 4 (by norm_num) a4)).add
    (hf 3 (by norm_num) a3)).add (hf 2 (by norm_num) a2)).add (hf 1 (by norm_num) a1))
    (hf 0 (by norm_num) a0)
  have h2 := integral_add ((((hf 5 (by norm_num) a5).add (hf 4 (by norm_num) a4)).add
    (hf 3 (by norm_num) a3)).add (hf 2 (by norm_num) a2)) (hf 1 (by norm_num) a1)
  have h3 := integral_add (((hf 5 (by norm_num) a5).add (hf 4 (by norm_num) a4)).add
    (hf 3 (by norm_num) a3)) (hf 2 (by norm_num) a2)
  have h4 := integral_add ((hf 5 (by norm_num) a5).add (hf 4 (by norm_num) a4))
    (hf 3 (by norm_num) a3)
  have h5 := integral_add (hf 5 (by norm_num) a5) (hf 4 (by norm_num) a4)
  dsimp only [Pi.add_apply] at h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]
  dsimp only [f]
  simp_rw [integral_const_mul]
  rw [fourier_E3_norm_pow 5 (by norm_num) ξ, fourier_E3_norm_pow 4 (by norm_num) ξ,
      fourier_E3_norm_pow 3 (by norm_num) ξ, fourier_E3_norm_pow 2 (by norm_num) ξ,
      fourier_E3_norm_pow 1 (by norm_num) ξ, fourier_E3_norm_pow 0 (by norm_num) ξ]
  push_cast; ring

lemma fourier_gFn (ξ : E3) :
    ∫ x : E3, (gFn x : ℂ) * Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫ : ℂ)) = (ghFn ξ : ℂ) := by
  have h := fourier_E3_poly_exp (39779983 / 1800) (-355079 / 150) (647909 / 600)
    (-73703 / 180) (1127 / 30) (-1) ξ
  have hl : (fun x : E3 => (gFn x : ℂ) * Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫ : ℂ))) =
      fun x : E3 =>
        ((((-1) * (2 * π * ‖x‖ ^ 2) ^ 5 + (1127 / 30) * (2 * π * ‖x‖ ^ 2) ^ 4 +
           (-73703 / 180) * (2 * π * ‖x‖ ^ 2) ^ 3 + (647909 / 600) * (2 * π * ‖x‖ ^ 2) ^ 2 +
           (-355079 / 150) * (2 * π * ‖x‖ ^ 2) ^ 1 + (39779983 / 1800) * (2 * π * ‖x‖ ^ 2) ^ 0) *
          Real.exp (-π * ‖x‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫ : ℂ)) := by
    ext x; unfold gFn magicP; push_cast; ring
  rw [hl, h]
  unfold ghFn magicPh
  simp only [Mpoly]
  push_cast; ring

lemma fourier_ghFn_pos (z : E3) :
    ∫ ξ : E3, (ghFn ξ : ℂ) * Complex.exp (2 * π * Complex.I * (⟪ξ, z⟫ : ℂ)) = (gFn z : ℂ) := by
  have h := fourier_E3_poly_exp (11977397 / 900) (682969 / 150) (-49727 / 200)
    (8471 / 180) (-523 / 30) 1 (-z)
  have hl : (fun ξ : E3 => (ghFn ξ : ℂ) * Complex.exp (2 * π * Complex.I * (⟪ξ, z⟫ : ℂ))) =
      fun ξ : E3 =>
        ((((1) * (2 * π * ‖ξ‖ ^ 2) ^ 5 + (-523 / 30) * (2 * π * ‖ξ‖ ^ 2) ^ 4 +
           (8471 / 180) * (2 * π * ‖ξ‖ ^ 2) ^ 3 + (-49727 / 200) * (2 * π * ‖ξ‖ ^ 2) ^ 2 +
           (682969 / 150) * (2 * π * ‖ξ‖ ^ 2) ^ 1 + (11977397 / 900) * (2 * π * ‖ξ‖ ^ 2) ^ 0) *
          Real.exp (-π * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp (-2 * π * Complex.I * (⟪ξ, -z⟫ : ℂ)) := by
    ext ξ; unfold ghFn magicPh; simp only [inner_neg_right]; push_cast; ring
  rw [hl, h]
  unfold gFn magicP
  simp only [Mpoly, norm_neg]
  push_cast; ring

lemma integral_gFn_eq_ghFn_zero : ∫ x : E3, gFn x = ghFn 0 := by
  have h := fourier_gFn 0
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
  have hr : (∫ x : E3, (gFn x : ℂ)) = ((∫ x : E3, gFn x : ℝ) : ℂ) := integral_ofReal
  rw [hr] at h
  exact Complex.ofReal_injective h

/-- The exact packing density bound strictly beats the rock-salt density. -/
lemma magic_ratio_bound :
    (π / 6) * (u0 / (2 * π)) ^ (3 / 2 : ℝ) * (gFn 0 / ghFn 0) <
      (5 / 3 - Real.sqrt 2) * π := by
  have hpi : 0 < π := Real.pi_pos
  have hpi_gt : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hsq2 : Real.sqrt 2 < (1.4143 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlhs_pos : 0 < (π / 6) * (u0 / (2 * π)) ^ (3 / 2 : ℝ) * (gFn 0 / ghFn 0) := by
    have : 0 < gFn 0 / ghFn 0 := div_pos (by rw [gFn_zero]; exact magicP_zero_pos)
      (by rw [ghFn_zero]; exact magicPh_zero_pos)
    unfold u0; positivity
  have hrhs_pos : 0 < (5 / 3 - Real.sqrt 2) * π := by
    have : 0 < 5 / 3 - Real.sqrt 2 := by linarith
    positivity
  -- Compare squares: lhs^2 < rhs^2
  suffices hsq : ((π / 6) * (u0 / (2 * π)) ^ (3 / 2 : ℝ) * (gFn 0 / ghFn 0)) ^ 2 <
      ((5 / 3 - Real.sqrt 2) * π) ^ 2 by
    nlinarith
  have hpow : ((u0 / (2 * π)) ^ (3 / 2 : ℝ)) ^ 2 = (u0 / (2 * π)) ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by unfold u0; positivity)]
    norm_num
  rw [mul_pow, mul_pow, hpow]
  have hratio : gFn 0 / ghFn 0 = 39779983 / 23954794 := by
    rw [gFn_zero, ghFn_zero]; unfold magicP magicPh; norm_num
  rw [hratio]
  unfold u0
  have hpi3 : (3.1415 : ℝ) ^ 3 < π ^ 3 := pow_lt_pow_left₀ hpi_gt (by norm_num) (by norm_num)
  have hrsq : (5 / 3 - (1.4143 : ℝ)) ^ 2 < (5 / 3 - Real.sqrt 2) ^ 2 := by nlinarith
  have h1 : (π / 6) ^ 2 * ((59 / 10) / (2 * π)) ^ 3 * (39779983 / 23954794) ^ 2 =
      ((59 / 10) ^ 3 * (39779983 / 23954794) ^ 2) / (288 * π) := by
    field_simp; ring
  have h2 : ((5 / 3 - Real.sqrt 2) * π) ^ 2 =
      (288 * π ^ 3 * (5 / 3 - Real.sqrt 2) ^ 2) / (288 * π) := by
    field_simp
  rw [h1, h2]
  apply div_lt_div_of_pos_right _ (by positivity)
  nlinarith

/-! ### Section 4: Non-periodic Bochner positivity inequality -/

lemma integrable_ghFn_char (z : E3) :
    Integrable (fun ξ : E3 => (ghFn ξ : ℂ) * Complex.exp (2 * π * Complex.I * (⟪ξ, z⟫ : ℂ))) := by
  have hc : Continuous (fun ξ : E3 => (ghFn ξ : ℂ) * Complex.exp (2 * π * Complex.I * (⟪ξ, z⟫ : ℂ))) := by
    have hgh : Continuous (fun ξ : E3 => (ghFn ξ : ℂ)) := by unfold ghFn magicPh; fun_prop
    exact hgh.mul (by fun_prop)
  refine integrable_ghFn.mono' hc.aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [norm_mul, Complex.norm_exp]
  have hre : (2 * (π : ℂ) * Complex.I * (⟪ξ, z⟫ : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_of_nonneg (ghFn_nonneg ξ)]

lemma norm_char_eq_one (ξ z : E3) :
    ‖Complex.exp (2 * π * Complex.I * (⟪ξ, z⟫ : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * (π : ℂ) * Complex.I * (⟪ξ, z⟫ : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_zero]

lemma norm_neg_char_eq_one (ξ z : E3) :
    ‖Complex.exp (-2 * π * Complex.I * (⟪ξ, z⟫ : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-2 * (π : ℂ) * Complex.I * (⟪ξ, z⟫ : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_zero]

lemma pow_mul_exp_neg_half_le (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ m * Real.exp (-(t / 2)) ≤ ((2 : ℝ) * m) ^ m := by
  by_cases hm : m = 0
  · subst hm; simp; linarith [Real.exp_le_one_iff.mpr (by linarith : -(t / 2) ≤ 0)]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have h1 : t / (2 * m) ≤ Real.exp (t / (2 * m)) := by
    linarith [Real.add_one_le_exp (t / (2 * m))]
  have hpow : (t / (2 * m)) ^ m ≤ Real.exp (t / 2) := by
    calc (t / (2 * m)) ^ m
        ≤ (Real.exp (t / (2 * m))) ^ m := pow_le_pow_left₀ (by positivity) h1 m
      _ = Real.exp (m * (t / (2 * m))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (t / 2) := by congr 1; field_simp
  have hpos : 0 < (2 * (m : ℝ)) ^ m := by positivity
  have hmul : t ^ m ≤ ((2 : ℝ) * m) ^ m * Real.exp (t / 2) := by
    rw [div_pow, div_le_iff₀ hpos] at hpow
    linarith
  calc t ^ m * Real.exp (-(t / 2))
      ≤ ((2 : ℝ) * m) ^ m * Real.exp (t / 2) * Real.exp (-(t / 2)) := by gcongr
    _ = ((2 : ℝ) * m) ^ m * Real.exp (t / 2 + -(t / 2)) := by rw [mul_assoc, ← Real.exp_add]
    _ = ((2 : ℝ) * m) ^ m := by simp

lemma gFn_bounded : ∃ C : ℝ, ∀ z : E3, |gFn z| ≤ C := by
  let a : ℕ → ℝ := fun m => match m with
    | 0 => 39779983 / 1800 | 1 => 355079 / 150 | 2 => 647909 / 600
    | 3 => 73703 / 180 | 4 => 1127 / 30 | _ => 1
  refine ⟨∑ m ∈ Finset.range 6, a m * ((2 : ℝ) * m) ^ m, fun z => ?_⟩
  set t := 2 * π * ‖z‖ ^ 2
  have ht : 0 ≤ t := by positivity
  have hexp : Real.exp (-π * ‖z‖ ^ 2) = Real.exp (-(t / 2)) := by congr 1; ring
  have htri : |magicP t| ≤ ∑ m ∈ Finset.range 6, a m * t ^ m := by
    unfold magicP
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, a]
    have h0 := abs_add_le (-t ^ 5 + (1127 / 30) * t ^ 4 - (73703 / 180) * t ^ 3 +
      (647909 / 600) * t ^ 2 - (355079 / 150) * t) (39779983 / 1800)
    have h1 := abs_sub (-t ^ 5 + (1127 / 30) * t ^ 4 - (73703 / 180) * t ^ 3 +
      (647909 / 600) * t ^ 2) ((355079 / 150) * t)
    have h2 := abs_add_le (-t ^ 5 + (1127 / 30) * t ^ 4 - (73703 / 180) * t ^ 3)
      ((647909 / 600) * t ^ 2)
    have h3 := abs_sub (-t ^ 5 + (1127 / 30) * t ^ 4) ((73703 / 180) * t ^ 3)
    have h4 := abs_add_le (-t ^ 5) ((1127 / 30) * t ^ 4)
    simp only [abs_neg, abs_of_nonneg (by positivity : 0 ≤ t ^ 5),
      abs_of_nonneg (by positivity : 0 ≤ (1127 / 30 : ℝ) * t ^ 4),
      abs_of_nonneg (by positivity : 0 ≤ (73703 / 180 : ℝ) * t ^ 3),
      abs_of_nonneg (by positivity : 0 ≤ (647909 / 600 : ℝ) * t ^ 2),
      abs_of_nonneg (by positivity : 0 ≤ (355079 / 150 : ℝ) * t),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 39779983 / 1800)] at h0 h1 h2 h3 h4
    linarith
  unfold gFn
  rw [abs_mul, abs_of_pos (Real.exp_pos _), hexp]
  calc |magicP t| * Real.exp (-(t / 2))
      ≤ (∑ m ∈ Finset.range 6, a m * t ^ m) * Real.exp (-(t / 2)) := by gcongr
    _ = ∑ m ∈ Finset.range 6, a m * (t ^ m * Real.exp (-(t / 2))) := by
          rw [Finset.sum_mul]; congr 1 with m; ring
    _ ≤ ∑ m ∈ Finset.range 6, a m * ((2 : ℝ) * m) ^ m := by
          refine Finset.sum_le_sum fun m _ => ?_
          have ham : 0 ≤ a m := by
            dsimp only [a]
            split <;> norm_num
          exact mul_le_mul_of_nonneg_left (pow_mul_exp_neg_half_le m ht) ham

lemma continuous_gFn : Continuous gFn := by unfold gFn magicP; fun_prop

lemma continuous_ghFn : Continuous ghFn := by unfold ghFn magicPh; fun_prop

lemma mp_sub_left (p : E3) : MeasurePreserving (fun y : E3 => p - y) volume volume := by
  have h : (fun y : E3 => p - y) = (fun y => p + y) ∘ (fun y => -y) := by
    ext y; simp [sub_eq_add_neg]
  rw [h]
  exact (measurePreserving_add_left volume p).comp (Measure.measurePreserving_neg volume)

lemma integral_sub_left_eq (p : E3) (f : E3 → ℝ) :
    ∫ y : E3, f (p - y) = ∫ z : E3, f z := by
  have hmp : MeasurePreserving (MeasurableEquiv.subLeft p) volume volume := by
    have h : (MeasurableEquiv.subLeft p : E3 → E3) = (fun y => p + y) ∘ (fun y => -y) := by
      ext y i; change p.ofLp i - y.ofLp i = p.ofLp i + -y.ofLp i; ring
    exact h ▸ (measurePreserving_add_left volume p).comp (Measure.measurePreserving_neg volume)
  exact hmp.integral_comp' (g := f)

lemma bochner_ineq (S : Finset E3) (B : Set E3) (_hBm : MeasurableSet B)
    (hBfin : volume B ≠ ⊤) (lam : ℝ) :
    0 ≤ (∑ p ∈ S, ∑ q ∈ S, gFn (p - q))
        - 2 * lam * (∑ p ∈ S, ∫ y in B, gFn (p - y))
        + lam ^ 2 * ∫ x in B, ∫ y in B, gFn (x - y) := by
  let e : E3 → E3 → ℂ := fun ξ p => Complex.exp (-2 * π * Complex.I * (⟪ξ, p⟫ : ℂ))
  let ψ : E3 → ℂ := fun ξ => (∑ p ∈ S, e ξ p) - (lam : ℂ) * ∫ y in B, e ξ y
  have hBvol_fin : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hBfin.lt_top⟩
  have h_e_conj : ∀ ξ p : E3, starRingEnd ℂ (e ξ p) =
      Complex.exp (2 * π * Complex.I * (⟪ξ, p⟫ : ℂ)) := by
    intro ξ p
    dsimp only [e]
    rw [← Complex.exp_conj]
    congr 1; simp [map_mul, Complex.conj_I, map_ofNat]
  have h_e_mul : ∀ ξ p q : E3, e ξ p * starRingEnd ℂ (e ξ q) =
      Complex.exp (2 * π * Complex.I * (⟪ξ, q - p⟫ : ℂ)) := by
    intro ξ p q
    rw [h_e_conj]
    dsimp only [e]
    rw [← Complex.exp_add]
    congr 1; rw [inner_sub_right]; push_cast; ring
  have h_e_int : ∀ ξ : E3, Integrable (fun y : E3 => e ξ y) (volume.restrict B) := by
    intro ξ
    refine (integrable_const (1 : ℝ)).mono' (by dsimp only [e]; fun_prop) ?_
    filter_upwards with y
    exact le_of_eq (norm_neg_char_eq_one ξ y)
  have h_star_int : ∀ ξ : E3, Integrable (fun y : E3 => starRingEnd ℂ (e ξ y)) (volume.restrict B) := by
    intro ξ
    have hc : Continuous (fun y : E3 => starRingEnd ℂ (e ξ y)) := by
      simp_rw [h_e_conj]; fun_prop
    refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable ?_
    filter_upwards with y
    rw [h_e_conj]; exact le_of_eq (norm_char_eq_one ξ y)
  have h_int_bound : ∀ ξ : E3, ‖∫ y in B, e ξ y‖ ≤ volume.real B := by
    intro ξ
    calc ‖∫ y in B, e ξ y‖
        ≤ ∫ y in B, ‖e ξ y‖ := norm_integral_le_integral_norm _
      _ = ∫ _y in B, (1 : ℝ) := by
            congr 1 with y; exact norm_neg_char_eq_one ξ y
      _ = volume.real B := by simp [Measure.real]
  -- Nonnegativity of ∫ ghFn ξ * ‖ψ ξ‖² dξ
  have hnn_real : 0 ≤ ∫ ξ : E3, ghFn ξ * ‖ψ ξ‖ ^ 2 :=
    integral_nonneg (fun ξ => mul_nonneg (ghFn_nonneg ξ) (sq_nonneg _))
  -- Expand ghFn ξ * ‖ψ ξ‖² in ℂ
  have hterm1 : ∀ ξ : E3,
      (∑ p ∈ S, e ξ p) * (∑ q ∈ S, starRingEnd ℂ (e ξ q)) =
        ∑ p ∈ S, ∑ q ∈ S, Complex.exp (2 * π * Complex.I * (⟪ξ, q - p⟫ : ℂ)) := by
    intro ξ
    rw [Finset.sum_mul]
    congr 1 with p
    rw [Finset.mul_sum]
    congr 1 with q
    exact h_e_mul ξ p q
  have hterm2 : ∀ ξ : E3,
      (∑ p ∈ S, e ξ p) * ((lam : ℂ) * ∫ y in B, starRingEnd ℂ (e ξ y)) =
        (lam : ℂ) * ∑ p ∈ S, ∫ y in B, Complex.exp (2 * π * Complex.I * (⟪ξ, y - p⟫ : ℂ)) := by
    intro ξ
    rw [mul_left_comm, Finset.sum_mul]
    congr 1; congr 1 with p
    rw [← integral_const_mul]
    congr 1 with y
    exact h_e_mul ξ p y
  have hterm3 : ∀ ξ : E3,
      ((lam : ℂ) * ∫ x in B, e ξ x) * (∑ q ∈ S, starRingEnd ℂ (e ξ q)) =
        (lam : ℂ) * ∑ q ∈ S, ∫ x in B, Complex.exp (2 * π * Complex.I * (⟪ξ, q - x⟫ : ℂ)) := by
    intro ξ
    rw [mul_assoc, Finset.mul_sum]
    congr 1; congr 1 with q
    rw [← integral_mul_const]
    congr 1 with x
    exact h_e_mul ξ x q
  have hterm4 : ∀ ξ : E3,
      ((lam : ℂ) * ∫ x in B, e ξ x) * ((lam : ℂ) * ∫ y in B, starRingEnd ℂ (e ξ y)) =
        ((lam : ℂ) ^ 2) * ∫ x in B, ∫ y in B, Complex.exp (2 * π * Complex.I * (⟪ξ, y - x⟫ : ℂ)) := by
    intro ξ
    have hmul : (∫ x in B, e ξ x) * (∫ y in B, starRingEnd ℂ (e ξ y)) =
        ∫ x in B, ∫ y in B, Complex.exp (2 * π * Complex.I * (⟪ξ, y - x⟫ : ℂ)) := by
      rw [← integral_mul_const]
      congr 1 with x
      rw [← integral_const_mul]
      congr 1 with y
      exact h_e_mul ξ x y
    calc ((lam : ℂ) * ∫ x in B, e ξ x) * ((lam : ℂ) * ∫ y in B, starRingEnd ℂ (e ξ y))
        = (lam : ℂ) ^ 2 * ((∫ x in B, e ξ x) * (∫ y in B, starRingEnd ℂ (e ξ y))) := by ring
      _ = (lam : ℂ) ^ 2 * ∫ x in B, ∫ y in B,
            Complex.exp (2 * π * Complex.I * (⟪ξ, y - x⟫ : ℂ)) := by rw [hmul]
  -- Evaluate the four integrals via Fubini and fourier_ghFn_pos
  have hint_prod : ∀ (g : E3 → E3 → ℂ),
      (∀ ξ z, ‖g ξ z‖ = 1) → Continuous (Function.uncurry g) →
      Integrable (Function.uncurry fun ξ z => (ghFn ξ : ℂ) * g ξ z)
        (volume.prod (volume.restrict B)) := by
    intro g hnorm hcont
    have hdom : Integrable (Function.uncurry fun ξ (_z : E3) => ghFn ξ)
        (volume.prod (volume.restrict B)) :=
      (integrable_ghFn.mul_prod (integrable_const (1 : ℝ))).congr
        (Filter.Eventually.of_forall fun p => by dsimp only [Function.uncurry]; simp [mul_one])
    refine hdom.mono' ?_ ?_
    · have hc1 : Continuous (fun p : E3 × E3 => (ghFn p.1 : ℂ)) := by
        unfold ghFn magicPh; fun_prop
      exact (hc1.mul hcont).aestronglyMeasurable
    · filter_upwards with p
      rw [Function.uncurry_apply_pair, norm_mul, hnorm p.1 p.2, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (ghFn_nonneg p.1)]
      exact le_rfl
  have hI1 : ∫ ξ : E3, (ghFn ξ : ℂ) *
      (∑ p ∈ S, ∑ q ∈ S, Complex.exp (2 * π * Complex.I * (⟪ξ, q - p⟫ : ℂ))) =
      ((∑ p ∈ S, ∑ q ∈ S, gFn (p - q) : ℝ) : ℂ) := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => integrable_ghFn_char (q - p))]
    push_cast
    congr 1 with p
    rw [integral_finsetSum _ (fun q _ => integrable_ghFn_char (q - p))]
    congr 1 with q
    rw [fourier_ghFn_pos (q - p), show q - p = -(p - q) by abel, gFn_even]
  have hI2_inner : ∀ p : E3,
      ∫ ξ : E3, (ghFn ξ : ℂ) *
        ∫ y in B, Complex.exp (2 * π * Complex.I * (⟪ξ, y - p⟫ : ℂ)) =
      ((∫ y in B, gFn (p - y) : ℝ) : ℂ) := by
    intro p
    simp_rw [← integral_const_mul]
    rw [integral_integral_swap (hint_prod (fun ξ y => Complex.exp (2 * π * Complex.I * (⟪ξ, y - p⟫ : ℂ)))
      (fun ξ y => norm_char_eq_one ξ (y - p)) (by fun_prop))]
    have hint_g : IntegrableOn (fun y : E3 => gFn (p - y)) B :=
      ((mp_sub_left p).integrable_comp_of_integrable integrable_gFn).integrableOn
    rw [show ((∫ y in B, gFn (p - y) : ℝ) : ℂ) = ∫ y in B, (gFn (p - y) : ℂ) from
      (Complex.ofRealCLM.integral_comp_comm hint_g).symm]
    congr 1 with y
    rw [fourier_ghFn_pos (y - p), show y - p = -(p - y) by abel, gFn_even]
  have hI2 : ∫ ξ : E3, (ghFn ξ : ℂ) *
      ((lam : ℂ) * ∑ p ∈ S, ∫ y in B, Complex.exp (2 * π * Complex.I * (⟪ξ, y - p⟫ : ℂ))) =
      ((lam * ∑ p ∈ S, ∫ y in B, gFn (p - y) : ℝ) : ℂ) := by
    have hpull : (fun ξ : E3 => (ghFn ξ : ℂ) *
        ((lam : ℂ) * ∑ p ∈ S, ∫ y in B, Complex.exp (2 * π * Complex.I * (⟪ξ, y - p⟫ : ℂ)))) =
        fun ξ : E3 => (lam : ℂ) * ∑ p ∈ S,
          (ghFn ξ : ℂ) * ∫ y in B, Complex.exp (2 * π * Complex.I * (⟪ξ, y - p⟫ : ℂ)) := by
      ext ξ; rw [mul_left_comm, Finset.mul_sum]
    rw [hpull, integral_const_mul, integral_finsetSum]
    · simp_rw [hI2_inner]; push_cast; rfl
    · intro p _
      have hint_f := hint_prod (fun ξ y => Complex.exp (2 * π * Complex.I * (⟪ξ, y - p⟫ : ℂ)))
        (fun ξ y => norm_char_eq_one ξ (y - p)) (by fun_prop)
      refine (hint_f.integral_prod_left).congr (Filter.Eventually.of_forall fun ξ => ?_)
      simp [integral_const_mul]
  have hI3_inner : ∀ q : E3,
      ∫ ξ : E3, (ghFn ξ : ℂ) *
        ∫ x in B, Complex.exp (2 * π * Complex.I * (⟪ξ, q - x⟫ : ℂ)) =
      ((∫ x in B, gFn (q - x) : ℝ) : ℂ) := by
    intro q
    simp_rw [← integral_const_mul]
    rw [integral_integral_swap (hint_prod (fun ξ x => Complex.exp (2 * π * Complex.I * (⟪ξ, q - x⟫ : ℂ)))
      (fun ξ x => norm_char_eq_one ξ (q - x)) (by fun_prop))]
    have hint_g : IntegrableOn (fun x : E3 => gFn (q - x)) B :=
      ((mp_sub_left q).integrable_comp_of_integrable integrable_gFn).integrableOn
    rw [show ((∫ x in B, gFn (q - x) : ℝ) : ℂ) = ∫ x in B, (gFn (q - x) : ℂ) from
      (Complex.ofRealCLM.integral_comp_comm hint_g).symm]
    congr 1 with x
    exact fourier_ghFn_pos (q - x)
  have hI3 : ∫ ξ : E3, (ghFn ξ : ℂ) *
      ((lam : ℂ) * ∑ q ∈ S, ∫ x in B, Complex.exp (2 * π * Complex.I * (⟪ξ, q - x⟫ : ℂ))) =
      ((lam * ∑ q ∈ S, ∫ x in B, gFn (q - x) : ℝ) : ℂ) := by
    have hpull : (fun ξ : E3 => (ghFn ξ : ℂ) *
        ((lam : ℂ) * ∑ q ∈ S, ∫ x in B, Complex.exp (2 * π * Complex.I * (⟪ξ, q - x⟫ : ℂ)))) =
        fun ξ : E3 => (lam : ℂ) * ∑ q ∈ S,
          (ghFn ξ : ℂ) * ∫ x in B, Complex.exp (2 * π * Complex.I * (⟪ξ, q - x⟫ : ℂ)) := by
      ext ξ; rw [mul_left_comm, Finset.mul_sum]
    rw [hpull, integral_const_mul, integral_finsetSum]
    · simp_rw [hI3_inner]; push_cast; rfl
    · intro q _
      have hint_f := hint_prod (fun ξ x => Complex.exp (2 * π * Complex.I * (⟪ξ, q - x⟫ : ℂ)))
        (fun ξ x => norm_char_eq_one ξ (q - x)) (by fun_prop)
      refine (hint_f.integral_prod_left).congr (Filter.Eventually.of_forall fun ξ => ?_)
      simp [integral_const_mul]
  have hI4_triple : Integrable
      (Function.uncurry fun ξ (xy : E3 × E3) =>
        (ghFn ξ : ℂ) * Complex.exp (2 * π * Complex.I * (⟪ξ, xy.2 - xy.1⟫ : ℂ)))
      (volume.prod ((volume.restrict B).prod (volume.restrict B))) := by
    have hdom : Integrable (Function.uncurry fun ξ (_xy : E3 × E3) => ghFn ξ)
        (volume.prod ((volume.restrict B).prod (volume.restrict B))) :=
      (integrable_ghFn.mul_prod (integrable_const (1 : ℝ))).congr
        (Filter.Eventually.of_forall fun p => by dsimp only [Function.uncurry]; simp [mul_one])
    refine hdom.mono' ?_ ?_
    · have hc : Continuous (fun p : E3 × (E3 × E3) =>
          (ghFn p.1 : ℂ) * Complex.exp (2 * π * Complex.I * (⟪p.1, p.2.2 - p.2.1⟫ : ℂ))) := by
        unfold ghFn magicPh; fun_prop
      exact hc.aestronglyMeasurable
    · filter_upwards with p
      rw [Function.uncurry_apply_pair, norm_mul, norm_char_eq_one, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (ghFn_nonneg p.1)]
      exact le_rfl
  have hI4 : ∫ ξ : E3, (ghFn ξ : ℂ) *
      ((lam : ℂ) ^ 2 * ∫ x in B, ∫ y in B,
        Complex.exp (2 * π * Complex.I * (⟪ξ, y - x⟫ : ℂ))) =
      ((lam ^ 2 * ∫ x in B, ∫ y in B, gFn (x - y) : ℝ) : ℂ) := by
    have h_inner_prod : ∀ ξ : E3,
        ∫ x in B, ∫ y in B, Complex.exp (2 * π * Complex.I * (⟪ξ, y - x⟫ : ℂ)) =
        ∫ xy : E3 × E3, Complex.exp (2 * π * Complex.I * (⟪ξ, xy.2 - xy.1⟫ : ℂ))
          ∂((volume.restrict B).prod (volume.restrict B)) := by
      intro ξ
      rw [integral_prod]
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
      filter_upwards with xy
      exact le_of_eq (norm_char_eq_one ξ (xy.2 - xy.1))
    simp_rw [h_inner_prod, mul_left_comm (ghFn _ : ℂ) ((lam : ℂ) ^ 2)]
    rw [integral_const_mul, Complex.ofReal_mul, Complex.ofReal_pow]
    congr 1
    simp_rw [← integral_const_mul]
    rw [integral_integral_swap hI4_triple]
    have hswap : (fun xy : E3 × E3 => ∫ ξ : E3, (ghFn ξ : ℂ) *
          Complex.exp (2 * π * Complex.I * (⟪ξ, xy.2 - xy.1⟫ : ℂ))) =
        fun xy : E3 × E3 => ((gFn (xy.1 - xy.2) : ℝ) : ℂ) := by
      ext xy; rw [fourier_ghFn_pos (xy.2 - xy.1), show xy.2 - xy.1 = -(xy.1 - xy.2) by abel, gFn_even]
    have hg_prod_int : Integrable (fun xy : E3 × E3 => gFn (xy.1 - xy.2))
        ((volume.restrict B).prod (volume.restrict B)) := by
      obtain ⟨C, hC⟩ := gFn_bounded
      exact (integrable_const C).mono' (continuous_gFn.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun xy => by simpa [Real.norm_eq_abs] using hC (xy.1 - xy.2))
    rw [hswap, show (∫ xy : E3 × E3, ((gFn (xy.1 - xy.2) : ℝ) : ℂ)
        ∂((volume.restrict B).prod (volume.restrict B))) =
        ((∫ xy : E3 × E3, gFn (xy.1 - xy.2) ∂((volume.restrict B).prod (volume.restrict B)) : ℝ) : ℂ) from
      Complex.ofRealCLM.integral_comp_comm hg_prod_int]
    congr 1
    exact integral_prod _ hg_prod_int
  -- Combine all four terms
  have h1_int : Integrable (fun ξ : E3 => (ghFn ξ : ℂ) *
      (∑ p ∈ S, ∑ q ∈ S, Complex.exp (2 * π * Complex.I * (⟪ξ, q - p⟫ : ℂ)))) := by
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => integrable_ghFn_char (q - p)
  have h2_int : Integrable (fun ξ : E3 => (ghFn ξ : ℂ) *
      ((lam : ℂ) * ∑ p ∈ S, ∫ y in B, Complex.exp (2 * π * Complex.I * (⟪ξ, y - p⟫ : ℂ)))) := by
    have hpull : (fun ξ : E3 => (ghFn ξ : ℂ) *
        ((lam : ℂ) * ∑ p ∈ S, ∫ y in B, Complex.exp (2 * π * Complex.I * (⟪ξ, y - p⟫ : ℂ)))) =
        fun ξ : E3 => (lam : ℂ) * ∑ p ∈ S,
          (ghFn ξ : ℂ) * ∫ y in B, Complex.exp (2 * π * Complex.I * (⟪ξ, y - p⟫ : ℂ)) := by
      ext ξ; rw [mul_left_comm, Finset.mul_sum]
    rw [hpull]
    refine (integrable_finsetSum _ fun p _ => ?_).const_mul _
    refine ((hint_prod (fun ξ y => Complex.exp (2 * π * Complex.I * (⟪ξ, y - p⟫ : ℂ)))
      (fun ξ y => norm_char_eq_one ξ (y - p)) (by fun_prop)).integral_prod_left).congr
      (Filter.Eventually.of_forall fun ξ => by simp [integral_const_mul])
  have h3_int : Integrable (fun ξ : E3 => (ghFn ξ : ℂ) *
      ((lam : ℂ) * ∑ q ∈ S, ∫ x in B, Complex.exp (2 * π * Complex.I * (⟪ξ, q - x⟫ : ℂ)))) := by
    have hpull : (fun ξ : E3 => (ghFn ξ : ℂ) *
        ((lam : ℂ) * ∑ q ∈ S, ∫ x in B, Complex.exp (2 * π * Complex.I * (⟪ξ, q - x⟫ : ℂ)))) =
        fun ξ : E3 => (lam : ℂ) * ∑ q ∈ S,
          (ghFn ξ : ℂ) * ∫ x in B, Complex.exp (2 * π * Complex.I * (⟪ξ, q - x⟫ : ℂ)) := by
      ext ξ; rw [mul_left_comm, Finset.mul_sum]
    rw [hpull]
    refine (integrable_finsetSum _ fun q _ => ?_).const_mul _
    refine ((hint_prod (fun ξ x => Complex.exp (2 * π * Complex.I * (⟪ξ, q - x⟫ : ℂ)))
      (fun ξ x => norm_char_eq_one ξ (q - x)) (by fun_prop)).integral_prod_left).congr
      (Filter.Eventually.of_forall fun ξ => by simp [integral_const_mul])
  have h4_int : Integrable (fun ξ : E3 => (ghFn ξ : ℂ) *
      ((lam : ℂ) ^ 2 * ∫ x in B, ∫ y in B,
        Complex.exp (2 * π * Complex.I * (⟪ξ, y - x⟫ : ℂ)))) := by
    have h_inner_prod : ∀ ξ : E3,
        ∫ x in B, ∫ y in B, Complex.exp (2 * π * Complex.I * (⟪ξ, y - x⟫ : ℂ)) =
        ∫ xy : E3 × E3, Complex.exp (2 * π * Complex.I * (⟪ξ, xy.2 - xy.1⟫ : ℂ))
          ∂((volume.restrict B).prod (volume.restrict B)) := by
      intro ξ
      rw [integral_prod]
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
      filter_upwards with xy
      exact le_of_eq (norm_char_eq_one ξ (xy.2 - xy.1))
    simp_rw [h_inner_prod, mul_left_comm (ghFn _ : ℂ) ((lam : ℂ) ^ 2)]
    exact (hI4_triple.integral_prod_left.congr
      (Filter.Eventually.of_forall fun ξ => by simp [integral_const_mul])).const_mul _
  have h_expand : ∀ ξ : E3,
      ((ghFn ξ * ‖ψ ξ‖ ^ 2 : ℝ) : ℂ) =
      (ghFn ξ : ℂ) * (∑ p ∈ S, ∑ q ∈ S, Complex.exp (2 * π * Complex.I * (⟪ξ, q - p⟫ : ℂ)))
      - (ghFn ξ : ℂ) * ((lam : ℂ) * ∑ p ∈ S, ∫ y in B, Complex.exp (2 * π * Complex.I * (⟪ξ, y - p⟫ : ℂ)))
      - (ghFn ξ : ℂ) * ((lam : ℂ) * ∑ q ∈ S, ∫ x in B, Complex.exp (2 * π * Complex.I * (⟪ξ, q - x⟫ : ℂ)))
      + (ghFn ξ : ℂ) * ((lam : ℂ) ^ 2 * ∫ x in B, ∫ y in B, Complex.exp (2 * π * Complex.I * (⟪ξ, y - x⟫ : ℂ))) := by
    intro ξ
    have hnorm : ((‖ψ ξ‖ ^ 2 : ℝ) : ℂ) = ψ ξ * starRingEnd ℂ (ψ ξ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, hnorm]
    have hstar_ψ : starRingEnd ℂ (ψ ξ) =
        (∑ q ∈ S, starRingEnd ℂ (e ξ q)) - (lam : ℂ) * ∫ y in B, starRingEnd ℂ (e ξ y) := by
      dsimp only [ψ]
      rw [map_sub, map_sum, map_mul, Complex.conj_ofReal, ← integral_conj]
    rw [hstar_ψ]
    dsimp only [ψ]
    have hdist : ((∑ p ∈ S, e ξ p) - (lam : ℂ) * ∫ x in B, e ξ x) *
        ((∑ q ∈ S, starRingEnd ℂ (e ξ q)) - (lam : ℂ) * ∫ y in B, starRingEnd ℂ (e ξ y)) =
        (∑ p ∈ S, e ξ p) * (∑ q ∈ S, starRingEnd ℂ (e ξ q))
        - (∑ p ∈ S, e ξ p) * ((lam : ℂ) * ∫ y in B, starRingEnd ℂ (e ξ y))
        - ((lam : ℂ) * ∫ x in B, e ξ x) * (∑ q ∈ S, starRingEnd ℂ (e ξ q))
        + ((lam : ℂ) * ∫ x in B, e ξ x) * ((lam : ℂ) * ∫ y in B, starRingEnd ℂ (e ξ y)) := by ring
    rw [hdist, hterm1, hterm2, hterm3, hterm4]
    ring
  have htot : ((∫ ξ : E3, ghFn ξ * ‖ψ ξ‖ ^ 2 : ℝ) : ℂ) =
      (((∑ p ∈ S, ∑ q ∈ S, gFn (p - q))
        - 2 * lam * (∑ p ∈ S, ∫ y in B, gFn (p - y))
        + lam ^ 2 * ∫ x in B, ∫ y in B, gFn (x - y) : ℝ) : ℂ) := by
    have hreal_int : Integrable (fun ξ : E3 => ghFn ξ * ‖ψ ξ‖ ^ 2) := by
      have hC_int : Integrable (fun ξ : E3 => ((ghFn ξ * ‖ψ ξ‖ ^ 2 : ℝ) : ℂ)) := by
        refine (((h1_int.sub h2_int).sub h3_int).add h4_int).congr
          (Filter.Eventually.of_forall fun ξ => (h_expand ξ).symm)
      exact (Complex.reCLM.integrable_comp hC_int).congr (Filter.Eventually.of_forall fun _ => rfl)
    rw [show ((∫ ξ : E3, ghFn ξ * ‖ψ ξ‖ ^ 2 : ℝ) : ℂ) =
        ∫ ξ : E3, ((ghFn ξ * ‖ψ ξ‖ ^ 2 : ℝ) : ℂ) from
      (Complex.ofRealCLM.integral_comp_comm hreal_int).symm]
    simp_rw [h_expand]
    have ha1 := integral_add ((h1_int.sub h2_int).sub h3_int) h4_int
    have ha2 := integral_sub (h1_int.sub h2_int) h3_int
    have ha3 := integral_sub h1_int h2_int
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2 ha3
    rw [ha1, ha2, ha3, hI1, hI2, hI3, hI4]
    push_cast; ring
  have htot_r := Complex.ofReal_injective htot
  linarith

/-! ### Section 5: Ball volumes, scaling invariance, and packing density bound -/

lemma volume_E3_ball (x : E3) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal ((4 / 3) * π * r ^ 3) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hgam : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4) * Real.sqrt π := by
    rw [Real.Gamma_add_one (by norm_num)]
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hsq : Real.sqrt π ^ 3 = π * Real.sqrt π := by
    rw [pow_succ, Real.sq_sqrt Real.pi_pos.le, mul_comm]
  have hvol : Real.sqrt π ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1) = (4 / 3) * π := by
    rw [hsq, hgam]
    have hsp : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
  rw [hvol, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

lemma volume_E3_closedBall (x : E3) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal ((4 / 3) * π * r ^ 3) := by
  rw [Measure.addHaar_closedBall_eq_addHaar_ball, volume_E3_ball x hr]

lemma volume_E3_ball_real (x : E3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) = (4 / 3) * π * r ^ 3 := by
  rw [Measure.real, volume_E3_ball x hr, ENNReal.toReal_ofReal (by positivity)]

/-- Scaling a set in `ℝ³` by a positive constant preserves its asymptotic density. -/
lemma density_smul_eq (s : ℝ) (hs : 0 < s) (U : Set E3) :
    density (s • U) = density U := by
  unfold density
  have hratio : ∀ ρ : ℝ,
      volume (Metric.ball (0 : E3) (s * ρ) ∩ s • U) / volume (Metric.ball (0 : E3) (s * ρ)) =
      volume (Metric.ball (0 : E3) ρ ∩ U) / volume (Metric.ball (0 : E3) ρ) := by
    intro ρ
    have hball : Metric.ball (0 : E3) (s * ρ) = s • Metric.ball (0 : E3) ρ := by
      ext x
      simp only [Metric.mem_ball, dist_zero_right, Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne',
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      rw [inv_mul_lt_iff₀ hs]
    have hinter : Metric.ball (0 : E3) (s * ρ) ∩ s • U = s • (Metric.ball (0 : E3) ρ ∩ U) := by
      rw [hball, Set.smul_set_inter₀ hs.ne']
    rw [hinter, hball, Measure.addHaar_smul, Measure.addHaar_smul]
    simp only [finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (pow_pos hs 3)]
    have hc0 : ENNReal.ofReal (s ^ 3) ≠ 0 := by positivity
    have hct : ENNReal.ofReal (s ^ 3) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.mul_div_mul_left _ _ hc0 hct]
  have htend : Filter.Tendsto (fun ρ : ℝ => s * ρ) Filter.atTop Filter.atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos hs).mpr Filter.tendsto_id
  have hinv : Filter.Tendsto (fun ρ : ℝ => s⁻¹ * ρ) Filter.atTop Filter.atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos (inv_pos.mpr hs)).mpr Filter.tendsto_id
  have hev : ∀ a : ℝ≥0∞,
      (∀ᶠ ρ in Filter.atTop, volume (Metric.ball (0 : E3) ρ ∩ s • U) / volume (Metric.ball (0 : E3) ρ) ≤ a) ↔
      (∀ᶠ ρ in Filter.atTop, volume (Metric.ball (0 : E3) ρ ∩ U) / volume (Metric.ball (0 : E3) ρ) ≤ a) := by
    intro a
    constructor
    · intro h
      filter_upwards [htend.eventually h] with ρ hρ
      rwa [hratio ρ] at hρ
    · intro h
      filter_upwards [hinv.eventually h] with ρ hρ
      have := hratio (s⁻¹ * ρ)
      rw [mul_inv_cancel_left₀ hs.ne'] at this
      rwa [this]
  unfold OMA.S_rock_salt_densest_packing_of_two_sphere_sizes.density
  rw [Filter.limsup_eq, Filter.limsup_eq]
  congr 1
  ext a
  exact hev a

lemma density_image_smul (s : ℝ) (hs : 0 < s) (U : Set E3) :
    density ((fun y : E3 => s • y) '' U) = density U := by
  exact density_smul_eq s hs U

/-- Exact target radius corresponding to `u₀ = 59 / 10`. -/
noncomputable def r0 : ℝ := (1 / 2) * Real.sqrt (u0 / (2 * π))

lemma r0_pos : 0 < r0 := by unfold r0 u0; positivity

lemma dist_sq_ge_u0 {x y : E3} (h : 2 * r0 ≤ dist x y) : u0 ≤ 2 * π * ‖x - y‖ ^ 2 := by
  have hd : 2 * r0 = Real.sqrt (u0 / (2 * π)) := by unfold r0; ring
  rw [hd, dist_eq_norm] at h
  have hsq : u0 / (2 * π) ≤ ‖x - y‖ ^ 2 := by
    have := sq_le_sq' (by linarith [Real.sqrt_nonneg (u0 / (2 * π))]) h
    rwa [Real.sq_sqrt (by unfold u0; positivity)] at this
  have hpi : 0 < 2 * π := by positivity
  calc u0 = (2 * π) * (u0 / (2 * π)) := by field_simp
    _ ≤ (2 * π) * ‖x - y‖ ^ 2 := by gcongr

lemma vol_r0_ratio :
    (4 / 3) * π * r0 ^ 3 * (gFn 0 / ghFn 0) < (5 / 3 - Real.sqrt 2) * π := by
  have hvol : (4 / 3) * π * r0 ^ 3 = (π / 6) * (u0 / (2 * π)) ^ (3 / 2 : ℝ) := by
    unfold r0
    have hpos : 0 ≤ u0 / (2 * π) := by unfold u0; positivity
    have h3 : Real.sqrt (u0 / (2 * π)) ^ 3 = (u0 / (2 * π)) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos]
      norm_num
    rw [mul_pow, h3]
    ring
  rw [hvol]
  exact magic_ratio_bound

/-- Existence of a fixed radius `M` capturing all but `ε` of the `L¹` mass of `gFn`. -/
lemma exists_tail_radius {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, r0 < M ∧ ∫ z in (Metric.ball (0 : E3) (M - r0))ᶜ, |gFn z| < ε := by
  have hL1 : Integrable (fun z : E3 => |gFn z|) := integrable_gFn.norm
  have htend : Filter.Tendsto (fun n : ℕ => ∫ z in (Metric.ball (0 : E3) n)ᶜ, |gFn z|)
      Filter.atTop (nhds 0) := by
    have hdom : ∀ n : ℕ, ∀ z : E3,
        ‖((Metric.ball (0 : E3) n)ᶜ).indicator (fun w => |gFn w|) z‖ ≤ |gFn z| := by
      intro n z
      by_cases hz : z ∈ (Metric.ball (0 : E3) n)ᶜ
      · simp [Set.indicator_of_mem hz]
      · simp [Set.indicator_of_notMem hz, abs_nonneg]
    have hlim : ∀ z : E3, Filter.Tendsto
        (fun n : ℕ => ((Metric.ball (0 : E3) n)ᶜ).indicator (fun w => |gFn w|) z)
        Filter.atTop (nhds 0) := by
      intro z
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hz : z ∈ Metric.ball (0 : E3) n := by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      simp [Set.indicator_of_notMem (by simp [hz] : z ∉ (Metric.ball (0 : E3) n)ᶜ)]
    have h := tendsto_integral_of_dominated_convergence (fun z => |gFn z|)
      (fun n => (hL1.aestronglyMeasurable.indicator (measurableSet_ball.compl)))
      hL1 (fun n => Filter.Eventually.of_forall (hdom n))
      (Filter.Eventually.of_forall hlim)
    simpa [integral_indicator (measurableSet_ball.compl)] using h
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨(N : ℝ) + r0 + 1, by linarith, ?_⟩
  have hsub : (Metric.ball (0 : E3) ((N : ℝ) + r0 + 1 - r0))ᶜ ⊆ (Metric.ball (0 : E3) N)ᶜ := by
    intro z hz hzb
    apply hz
    rw [Metric.mem_ball, dist_zero_right] at hzb ⊢
    linarith
  have hle : ∫ z in (Metric.ball (0 : E3) ((N : ℝ) + r0 + 1 - r0))ᶜ, |gFn z| ≤
      ∫ z in (Metric.ball (0 : E3) N)ᶜ, |gFn z| :=
    setIntegral_mono_set hL1.integrableOn (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      hsub.eventuallyLE
  linarith

/-- Lower bound on `∫_{B} gFn (p - y) dy` when `ball p (M - r₀) ⊆ B`. -/
lemma integral_gFn_shift_ge {B : Set E3} {p : E3} {M : ℝ}
    (hBm : MeasurableSet B) (hsub : Metric.ball p (M - r0) ⊆ B) :
    ghFn 0 - ∫ z in (Metric.ball (0 : E3) (M - r0))ᶜ, |gFn z| ≤ ∫ y in B, gFn (p - y) := by
  have hshift : ∫ y in B, gFn (p - y) = ∫ z in (fun y => p - y) '' B, gFn z := by
    rw [← integral_indicator hBm, ← integral_indicator]
    · rw [← integral_sub_left_eq p (((fun y => p - y) '' B).indicator gFn)]
      congr 1 with y
      by_cases hy : y ∈ B
      · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (Set.mem_image_of_mem _ hy)]
      · have hny : p - y ∉ (fun y => p - y) '' B := by
          rintro ⟨y', hy', hEq⟩
          have : y' = y := by
            have := congr_arg (fun w => p - w) hEq
            simpa using this
          exact hy (this ▸ hy')
        simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hny]
    · have hinv : (fun y : E3 => p - y) '' B = (fun y : E3 => p - y) ⁻¹' B := by
        ext z; constructor
        · rintro ⟨y, hy, rfl⟩; simpa using hy
        · intro hz; exact ⟨p - z, hz, by abel⟩
      rw [hinv]
      exact hBm.preimage (by fun_prop)
  set S := (fun y : E3 => p - y) '' B
  have hSm : MeasurableSet S := by
    have hinv : S = (fun y : E3 => p - y) ⁻¹' B := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hz; exact ⟨p - z, hz, by abel⟩
    rw [hinv]; exact hBm.preimage (by fun_prop)
  have hSsub : Metric.ball (0 : E3) (M - r0) ⊆ S := by
    intro z hz
    refine ⟨p - z, hsub ?_, by abel⟩
    rw [Metric.mem_ball, dist_eq_norm, show p - z - p = -z by abel, norm_neg]
    simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [hshift]
  have hdecomp : ∫ z : E3, gFn z = (∫ z in S, gFn z) + ∫ z in Sᶜ, gFn z := by
    rw [← integral_add_compl hSm integrable_gFn]
  rw [← integral_gFn_eq_ghFn_zero, hdecomp]
  have htail : ∫ z in Sᶜ, gFn z ≤ ∫ z in (Metric.ball (0 : E3) (M - r0))ᶜ, |gFn z| := by
    calc ∫ z in Sᶜ, gFn z
        ≤ ∫ z in Sᶜ, |gFn z| := setIntegral_mono integrable_gFn.integrableOn
            integrable_gFn.norm.integrableOn (fun z => le_abs_self _)
      _ ≤ ∫ z in (Metric.ball (0 : E3) (M - r0))ᶜ, |gFn z| :=
            setIntegral_mono_set integrable_gFn.norm.integrableOn
              (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (Set.compl_subset_compl.mpr hSsub).eventuallyLE
  linarith

/-- Upper bound on `∫_{B} gFn (p - y) dy` when `ball p (M - r₀) ⊆ B`. -/
lemma integral_gFn_shift_le {B : Set E3} {p : E3} {M : ℝ}
    (hBm : MeasurableSet B) (hsub : Metric.ball p (M - r0) ⊆ B) :
    ∫ y in B, gFn (p - y) ≤ ghFn 0 + ∫ z in (Metric.ball (0 : E3) (M - r0))ᶜ, |gFn z| := by
  have hshift : ∫ y in B, gFn (p - y) = ∫ z in (fun y => p - y) '' B, gFn z := by
    have hinv : (fun y : E3 => p - y) '' B = (fun y : E3 => p - y) ⁻¹' B := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hz; exact ⟨p - z, hz, by abel⟩
    rw [← integral_indicator hBm, ← integral_indicator (by rw [hinv]; exact hBm.preimage (by fun_prop))]
    rw [← integral_sub_left_eq p (((fun y => p - y) '' B).indicator gFn)]
    congr 1 with y
    by_cases hy : y ∈ B
    · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (Set.mem_image_of_mem _ hy)]
    · have hny : p - y ∉ (fun y => p - y) '' B := by
        rw [hinv]; simpa using hy
      simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hny]
  set S := (fun y : E3 => p - y) '' B
  have hSm : MeasurableSet S := by
    have hinv : S = (fun y : E3 => p - y) ⁻¹' B := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hz; exact ⟨p - z, hz, by abel⟩
    rw [hinv]; exact hBm.preimage (by fun_prop)
  have hSsub : Metric.ball (0 : E3) (M - r0) ⊆ S := by
    intro z hz
    refine ⟨p - z, hsub ?_, by abel⟩
    rw [Metric.mem_ball, dist_eq_norm, show p - z - p = -z by abel, norm_neg]
    simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [hshift]
  have hdecomp : ∫ z : E3, gFn z = (∫ z in S, gFn z) + ∫ z in Sᶜ, gFn z := by
    rw [← integral_add_compl hSm integrable_gFn]
  rw [← integral_gFn_eq_ghFn_zero, hdecomp]
  have htail : -(∫ z in Sᶜ, gFn z) ≤ ∫ z in (Metric.ball (0 : E3) (M - r0))ᶜ, |gFn z| := by
    calc -(∫ z in Sᶜ, gFn z)
        = ∫ z in Sᶜ, -gFn z := (integral_neg _).symm
      _ ≤ ∫ z in Sᶜ, |gFn z| := setIntegral_mono integrable_gFn.neg.integrableOn
            integrable_gFn.norm.integrableOn (fun z => neg_le_abs _)
      _ ≤ ∫ z in (Metric.ball (0 : E3) (M - r0))ᶜ, |gFn z| :=
            setIntegral_mono_set integrable_gFn.norm.integrableOn
              (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (Set.compl_subset_compl.mpr hSsub).eventuallyLE
  linarith

/-- Trivial upper bound `∫_B gFn (p - y) dy ≤ ∫ |gFn|`. -/
lemma integral_gFn_shift_le_L1 (B : Set E3) (p : E3) :
    ∫ y in B, gFn (p - y) ≤ ∫ z : E3, |gFn z| := by
  have hmp := mp_sub_left p
  have hint : Integrable (fun y : E3 => gFn (p - y)) := hmp.integrable_comp_of_integrable integrable_gFn
  calc ∫ y in B, gFn (p - y)
      ≤ ∫ y in B, |gFn (p - y)| := setIntegral_mono hint.integrableOn hint.norm.integrableOn
          (fun y => le_abs_self _)
    _ ≤ ∫ y : E3, |gFn (p - y)| := setIntegral_le_integral hint.norm
          (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    _ = ∫ z : E3, |gFn z| := integral_sub_left_eq p (fun z => |gFn z|)

/-- Upper bound on the double integral `∫_B ∫_B gFn (x - y) dy dx` using an inner ball `ball 0 R`. -/
lemma double_integral_gFn_le {R M ε : ℝ} (hR : 0 < R) (hMgt : r0 < M)
    (htail : ∫ z in (Metric.ball (0 : E3) (M - r0))ᶜ, |gFn z| < ε) (hε : 0 < ε) :
    let B := Metric.ball (0 : E3) (R + M)
    ∫ x in B, ∫ y in B, gFn (x - y) ≤
      volume.real B * (ghFn 0 + ε) +
        (volume.real B - (4 / 3) * π * R ^ 3) * ∫ z : E3, |gFn z| := by
  intro B
  set L1 := ∫ z : E3, |gFn z|
  set Bin := Metric.ball (0 : E3) R
  have hRM_pos : 0 < R + M := by linarith [r0_pos]
  have hBfin : volume B ≠ ⊤ := by rw [volume_E3_ball 0 hRM_pos.le]; exact ENNReal.ofReal_ne_top
  have hBin_sub : Bin ⊆ B := Metric.ball_subset_ball (by linarith [r0_pos])
  have hB_diff_meas : MeasurableSet (B \ Bin) := measurableSet_ball.diff measurableSet_ball
  have hBvol_fin : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hBfin.lt_top⟩
  have hcont_inner : Continuous (fun x : E3 => ∫ y in B, gFn (x - y)) := by
    obtain ⟨C, hC⟩ := gFn_bounded
    refine continuous_of_dominated
      (fun x => (continuous_gFn.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (fun x => Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC (x - y))
      (integrable_const C)
      (Filter.Eventually.of_forall fun y => continuous_gFn.comp (continuous_id.sub continuous_const))
  have hint_inner_on : ∀ (s : Set E3), IsFiniteMeasure (volume.restrict s) →
      IntegrableOn (fun x : E3 => ∫ y in B, gFn (x - y)) s := by
    intro s hsfin
    refine (integrable_const L1).mono' hcont_inner.aestronglyMeasurable ?_
    filter_upwards with x
    have hmp := mp_sub_left x
    calc ‖∫ y in B, gFn (x - y)‖ ≤ ∫ y in B, |gFn (x - y)| := norm_integral_le_integral_norm _
      _ ≤ ∫ y : E3, |gFn (x - y)| := setIntegral_le_integral
            (hmp.integrable_comp_of_integrable integrable_gFn.norm)
            (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      _ = L1 := integral_sub_left_eq x (fun z => |gFn z|)
  have hBin_vol_fin : IsFiniteMeasure (volume.restrict Bin) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_E3_ball 0 hR.le]; exact ENNReal.ofReal_lt_top⟩
  have hBdiff_vol_fin : IsFiniteMeasure (volume.restrict (B \ Bin)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono Set.sdiff_subset) hBfin.lt_top⟩
  have hsplit : ∫ x in B, ∫ y in B, gFn (x - y) =
      (∫ x in Bin, ∫ y in B, gFn (x - y)) + (∫ x in B \ Bin, ∫ y in B, gFn (x - y)) := by
    have hunion : B = Bin ∪ (B \ Bin) := (Set.union_sdiff_cancel hBin_sub).symm
    have hdisj : Disjoint Bin (B \ Bin) := Set.disjoint_left.mpr fun _ hx hxd => hxd.2 hx
    have h := setIntegral_union (f := fun x : E3 => ∫ y in B, gFn (x - y))
      hdisj hB_diff_meas (hint_inner_on Bin hBin_vol_fin) (hint_inner_on (B \ Bin) hBdiff_vol_fin)
    rwa [← hunion] at h
  have h_in_bound : ∫ x in Bin, ∫ y in B, gFn (x - y) ≤ volume.real Bin * (ghFn 0 + ε) := by
    calc ∫ x in Bin, ∫ y in B, gFn (x - y)
        ≤ ∫ _x in Bin, (ghFn 0 + ε) := setIntegral_mono_on (hint_inner_on Bin hBin_vol_fin)
            (integrable_const _) measurableSet_ball
            fun x hx => by
              have hxnorm : ‖x‖ < R := by rw [Metric.mem_ball, dist_zero_right] at hx; exact hx
              have hsub : Metric.ball x (M - r0) ⊆ B := by
                intro y hy
                rw [Metric.mem_ball, dist_zero_right]
                rw [Metric.mem_ball, dist_eq_norm] at hy
                calc ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (y - x) x
                  _ < (M - r0) + R := by linarith
                  _ < R + M := by linarith [r0_pos]
              have := integral_gFn_shift_le measurableSet_ball hsub
              linarith
      _ = volume.real Bin * (ghFn 0 + ε) := by simp [Measure.real]
  have h_out_bound : ∫ x in B \ Bin, ∫ y in B, gFn (x - y) ≤ volume.real (B \ Bin) * L1 := by
    calc ∫ x in B \ Bin, ∫ y in B, gFn (x - y)
        ≤ ∫ _x in B \ Bin, L1 := setIntegral_mono_on (hint_inner_on (B \ Bin) hBdiff_vol_fin)
            (integrable_const _) hB_diff_meas
            fun x _ => integral_gFn_shift_le_L1 B x
      _ = volume.real (B \ Bin) * L1 := by simp [Measure.real]
  have hvol_diff : volume.real (B \ Bin) = volume.real B - (4 / 3) * π * R ^ 3 := by
    rw [Measure.real, measure_sdiff hBin_sub measurableSet_ball.nullMeasurableSet
      (by rw [volume_E3_ball 0 hR.le]; exact ENNReal.ofReal_ne_top),
      ENNReal.toReal_sub_of_le (measure_mono hBin_sub) hBfin,
      ← Measure.real, ← Measure.real, volume_E3_ball_real 0 hR.le]
  have hvol_in_le : volume.real Bin ≤ volume.real B :=
    ENNReal.toReal_mono hBfin (measure_mono hBin_sub)
  have hgh0_pos : 0 < ghFn 0 := by rw [ghFn_zero]; exact magicPh_zero_pos
  rw [hsplit]
  calc (∫ x in Bin, ∫ y in B, gFn (x - y)) + (∫ x in B \ Bin, ∫ y in B, gFn (x - y))
      ≤ volume.real Bin * (ghFn 0 + ε) + volume.real (B \ Bin) * L1 := add_le_add h_in_bound h_out_bound
    _ ≤ volume.real B * (ghFn 0 + ε) + (volume.real B - (4 / 3) * π * R ^ 3) * L1 := by
          rw [hvol_diff]
          linarith [mul_le_mul_of_nonneg_right hvol_in_le (by linarith : 0 ≤ ghFn 0 + ε)]

/-- Main density bound for any packing of spheres of radius `r₀` in `ℝ³`. -/
lemma density_le_of_r0_packing (Q : Set (E3 × ℝ))
    (hQrad : ∀ b ∈ Q, b.2 = r0)
    (hQsep : ∀ b ∈ Q, ∀ b' ∈ Q, b ≠ b' → b.2 + b'.2 ≤ dist b.1 b'.1) :
    density (⋃ b ∈ Q, Metric.closedBall b.1 b.2) ≤ ENNReal.ofReal ((5 / 3 - Real.sqrt 2) * π) := by
  set target := (5 / 3 - Real.sqrt 2) * π
  have hgap : (4 / 3) * π * r0 ^ 3 * (gFn 0 / ghFn 0) < target := vol_r0_ratio
  have hgh0 : 0 < ghFn 0 := by rw [ghFn_zero]; exact magicPh_zero_pos
  have hg0 : 0 < gFn 0 := by rw [gFn_zero]; exact magicP_zero_pos
  have hvol0 : 0 < (4 / 3) * π * r0 ^ 3 := by have := r0_pos; positivity
  -- Choose ε > 0 small enough that vol(B_r0) * g(0) / (gh(0) - 3ε) < target
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧ 3 * ε < ghFn 0 ∧
      (4 / 3) * π * r0 ^ 3 * (gFn 0 / (ghFn 0 - 3 * ε)) < target := by
    have htend : Filter.Tendsto
        (fun ε : ℝ => (4 / 3) * π * r0 ^ 3 * (gFn 0 / (ghFn 0 - 3 * ε)))
        (nhds 0) (nhds ((4 / 3) * π * r0 ^ 3 * (gFn 0 / ghFn 0))) := by
      have h1 : Filter.Tendsto (fun ε : ℝ => ghFn 0 - 3 * ε) (nhds 0) (nhds (ghFn 0)) := by
        have hid : Filter.Tendsto (fun ε : ℝ => ε) (nhds (0 : ℝ)) (nhds 0) := Filter.tendsto_id
        simpa using tendsto_const_nhds.sub (hid.const_mul (3 : ℝ))
      exact ((tendsto_const_nhds.div h1 hgh0.ne').const_mul _)
    have hev1 : ∀ᶠ ε in nhds (0 : ℝ), 3 * ε < ghFn 0 := by
      have hid : Filter.Tendsto (fun ε : ℝ => ε) (nhds (0 : ℝ)) (nhds 0) := Filter.tendsto_id
      have : Filter.Tendsto (fun ε : ℝ => 3 * ε) (nhds 0) (nhds 0) := by
        simpa using hid.const_mul (3 : ℝ)
      exact this.eventually (gt_mem_nhds hgh0)
    have hev2 := htend.eventually (gt_mem_nhds hgap)
    have hmem : ∀ᶠ ε in nhds (0 : ℝ), 3 * ε < ghFn 0 ∧
        (4 / 3) * π * r0 ^ 3 * (gFn 0 / (ghFn 0 - 3 * ε)) < target := hev1.and hev2
    rw [Metric.eventually_nhds_iff] at hmem
    obtain ⟨δ, hδ, hδp⟩ := hmem
    refine ⟨δ / 2, by linarith, (hδp (by simp [abs_of_pos hδ]; linarith)).1,
      (hδp (by simp [abs_of_pos hδ]; linarith)).2⟩
  obtain ⟨ε, hε, h3ε, hgap_ε⟩ := hε_exists
  obtain ⟨M, hMgt, htail⟩ := exists_tail_radius hε
  set L1 := ∫ z : E3, |gFn z|
  -- Choose R₀ large enough that for all R ≥ R₀, the finite-R density bound is ≤ target
  have hlim_R : Filter.Tendsto
      (fun R : ℝ => (4 / 3) * π * r0 ^ 3 * ((R + M) / R) ^ 3 *
        (gFn 0 / (ghFn 0 - 3 * ε - (1 - (R / (R + M)) ^ 3) * L1)))
      Filter.atTop
      (nhds ((4 / 3) * π * r0 ^ 3 * (gFn 0 / (ghFn 0 - 3 * ε)))) := by
    have hfrac1 : Filter.Tendsto (fun R : ℝ => (R + M) / R) Filter.atTop (nhds 1) := by
      have hMdiv : Filter.Tendsto (fun R : ℝ => M / R) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      have := (tendsto_const_nhds (x := (1 : ℝ))).add hMdiv
      refine (by simpa using this : Filter.Tendsto (fun R : ℝ => 1 + M / R) Filter.atTop (nhds 1)).congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      field_simp
    have hfrac2 : Filter.Tendsto (fun R : ℝ => R / (R + M)) Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun R : ℝ => ((R + M) / R)⁻¹) Filter.atTop (nhds 1) := by
        simpa using hfrac1.inv₀ one_ne_zero
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      simp
    have hden : Filter.Tendsto
        (fun R : ℝ => ghFn 0 - 3 * ε - (1 - (R / (R + M)) ^ 3) * L1)
        Filter.atTop (nhds (ghFn 0 - 3 * ε)) := by
      have hsub := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hfrac2.pow 3)).mul_const L1
      simpa using (tendsto_const_nhds (x := ghFn 0 - 3 * ε)).sub hsub
    have h1 := ((hfrac1.pow 3).const_mul ((4 / 3) * π * r0 ^ 3)).mul
      ((tendsto_const_nhds (x := gFn 0)).div hden (by linarith))
    simpa using h1
  have hden_ev : ∀ᶠ R : ℝ in Filter.atTop, 0 < ghFn 0 - 3 * ε - (1 - (R / (R + M)) ^ 3) * L1 := by
    have hfrac1 : Filter.Tendsto (fun R : ℝ => (R + M) / R) Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun R : ℝ => 1 + M / R) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop Filter.tendsto_id (a := M))
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      field_simp
    have hfrac2 : Filter.Tendsto (fun R : ℝ => R / (R + M)) Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun R : ℝ => ((R + M) / R)⁻¹) Filter.atTop (nhds 1) := by
        simpa using hfrac1.inv₀ one_ne_zero
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      simp
    have hden : Filter.Tendsto
        (fun R : ℝ => ghFn 0 - 3 * ε - (1 - (R / (R + M)) ^ 3) * L1)
        Filter.atTop (nhds (ghFn 0 - 3 * ε)) := by
      simpa using (tendsto_const_nhds (x := ghFn 0 - 3 * ε)).sub
        (((tendsto_const_nhds (x := (1 : ℝ))).sub (hfrac2.pow 3)).mul_const L1)
    exact hden.eventually (lt_mem_nhds (by linarith))
  have hev_bound : ∀ᶠ R : ℝ in Filter.atTop,
      volume (Metric.ball (0 : E3) R ∩ ⋃ b ∈ Q, Metric.closedBall b.1 b.2) /
        volume (Metric.ball (0 : E3) R) ≤ ENNReal.ofReal target := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hden_ev,
      hlim_R.eventually (gt_mem_nhds hgap_ε)] with R hR hden_pos hR_lt
    -- Consider centers of balls in Q intersecting ball 0 R
    let C : Set E3 := {p : E3 | (p, r0) ∈ Q ∧ ‖p‖ ≤ R + r0}
    have hC_sep : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → 2 * r0 ≤ dist p q := by
      intro p hp q hq hpq
      have := hQsep (p, r0) hp.1 (q, r0) hq.1 (fun h => hpq (congr_arg Prod.fst h))
      linarith
    -- Prove C is finite by disjoint open balls inside ball 0 (R + 2 * r0 + 1)
    have hC_fin : C.Finite := by
      by_contra hinf
      have hne_inf : Set.Infinite C := hinf
      set Vb := (4 / 3) * π * r0 ^ 3
      set Vbig := (4 / 3) * π * (R + 2 * r0 + 1) ^ 3
      obtain ⟨N, hN⟩ := exists_nat_gt (Vbig / Vb)
      obtain ⟨F, hFC, hFcard⟩ := hne_inf.exists_subset_card_eq N
      have hdisj : Set.PairwiseDisjoint (F : Set E3) (fun p => Metric.ball p r0) := by
        intro p hp q hq hpq
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        intro x hxp hxq
        rw [Metric.mem_ball] at hxp hxq
        have hd := hC_sep p (hFC hp) q (hFC hq) hpq
        linarith [dist_triangle_left p q x]
      have hsub_big : (⋃ p ∈ F, Metric.ball p r0) ⊆ Metric.ball (0 : E3) (R + 2 * r0 + 1) := by
        intro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
        rw [Metric.mem_ball, dist_zero_right]
        rw [Metric.mem_ball] at hxp
        have hpnorm := (hFC hp).2
        calc ‖x‖ ≤ ‖x - p‖ + ‖p‖ := by simpa [sub_add_cancel] using norm_add_le (x - p) p
          _ = dist x p + ‖p‖ := by rw [dist_eq_norm]
          _ < r0 + (R + r0) := by linarith
          _ < R + 2 * r0 + 1 := by linarith
      have hvol_le : volume (⋃ p ∈ F, Metric.ball p r0) ≤
          volume (Metric.ball (0 : E3) (R + 2 * r0 + 1)) := measure_mono hsub_big
      rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)] at hvol_le
      simp_rw [volume_E3_ball _ r0_pos.le] at hvol_le
      rw [Finset.sum_const, nsmul_eq_mul, hFcard, volume_E3_ball _ (by linarith [r0_pos])] at hvol_le
      have hreal : (N : ℝ) * Vb ≤ Vbig := by
        have hVbig_nn : 0 ≤ Vbig := by have := r0_pos; positivity
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
          ENNReal.toReal_ofReal hvol0.le, ENNReal.toReal_ofReal hVbig_nn] at h1
        exact h1
      have hgt : Vbig < (N : ℝ) * Vb := by
        rwa [div_lt_iff₀ hvol0] at hN
      linarith
    let S : Finset E3 := hC_fin.toFinset
    -- Cover ball 0 R ∩ ⋃ b ∈ Q, closedBall b.1 b.2 by ⋃ p ∈ S, closedBall p r0
    have hcov : Metric.ball (0 : E3) R ∩ (⋃ b ∈ Q, Metric.closedBall b.1 b.2) ⊆
        ⋃ p ∈ S, Metric.closedBall p r0 := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx.2 with ⟨b, hbQ, hxb⟩
      have hbr : b.2 = r0 := hQrad b hbQ
      rw [hbr] at hxb
      have hbn : ‖b.1‖ ≤ R + r0 := by
        have hxn : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
        have hdx : ‖b.1 - x‖ ≤ r0 := by
          rw [← dist_eq_norm, dist_comm]
          exact Metric.mem_closedBall.mp hxb
        calc ‖b.1‖ ≤ ‖b.1 - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (b.1 - x) x
          _ ≤ r0 + R := by linarith
          _ = R + r0 := by ring
      have hbmem : b.1 ∈ S := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨by rw [← hbr]; exact hbQ, hbn⟩
      exact Set.mem_iUnion₂.mpr ⟨b.1, hbmem, hxb⟩
    have hvol_num : volume (Metric.ball (0 : E3) R ∩ ⋃ b ∈ Q, Metric.closedBall b.1 b.2) ≤
        ENNReal.ofReal ((S.card : ℝ) * ((4 / 3) * π * r0 ^ 3)) := by
      calc volume (Metric.ball (0 : E3) R ∩ ⋃ b ∈ Q, Metric.closedBall b.1 b.2)
          ≤ volume (⋃ p ∈ S, Metric.closedBall p r0) := measure_mono hcov
        _ ≤ ∑ p ∈ S, volume (Metric.closedBall p r0) := measure_biUnion_finset_le _ _
        _ = ∑ _p ∈ S, ENNReal.ofReal ((4 / 3) * π * r0 ^ 3) := by
              congr 1 with p; exact volume_E3_closedBall p r0_pos.le
        _ = ENNReal.ofReal ((S.card : ℝ) * ((4 / 3) * π * r0 ^ 3)) := by
              rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ENNReal.ofReal_natCast]
    have hratio_card : volume (Metric.ball (0 : E3) R ∩ ⋃ b ∈ Q, Metric.closedBall b.1 b.2) /
          volume (Metric.ball (0 : E3) R) ≤
        ENNReal.ofReal ((S.card : ℝ) * ((4 / 3) * π * r0 ^ 3) / ((4 / 3) * π * R ^ 3)) := by
      rw [volume_E3_ball 0 hR.le]
      calc volume (Metric.ball (0 : E3) R ∩ ⋃ b ∈ Q, Metric.closedBall b.1 b.2) /
              ENNReal.ofReal ((4 / 3) * π * R ^ 3)
          ≤ ENNReal.ofReal ((S.card : ℝ) * ((4 / 3) * π * r0 ^ 3)) /
              ENNReal.ofReal ((4 / 3) * π * R ^ 3) := ENNReal.div_le_div_right hvol_num _
        _ = ENNReal.ofReal ((S.card : ℝ) * ((4 / 3) * π * r0 ^ 3) / ((4 / 3) * π * R ^ 3)) := by
              rw [ENNReal.ofReal_div_of_pos (by positivity)]
    refine hratio_card.trans (ENNReal.ofReal_le_ofReal ?_)
    by_cases hScard : S.card = 0
    · simp [hScard]
      unfold target
      have : 0 < 5 / 3 - Real.sqrt 2 := by
        have : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      positivity
    have hScard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hScard)
    -- Apply Bochner inequality on B = ball 0 (R + M)
    set B := Metric.ball (0 : E3) (R + M)
    set VB := volume.real B
    have hRM_pos : 0 < R + M := by linarith [r0_pos]
    have hVB_eq : VB = (4 / 3) * π * (R + M) ^ 3 := volume_E3_ball_real 0 hRM_pos.le
    have hVB_pos : 0 < VB := by rw [hVB_eq]; positivity
    have hBfin : volume B ≠ ⊤ := by rw [volume_E3_ball 0 hRM_pos.le]; exact ENNReal.ofReal_ne_top
    set lam := (S.card : ℝ) / VB
    have hlam_pos : 0 < lam := div_pos hScard_pos hVB_pos
    have hboch := bochner_ineq S B measurableSet_ball hBfin lam
    -- Term 1: double sum ≤ |S| * gFn 0
    have hS1 : ∑ p ∈ S, ∑ q ∈ S, gFn (p - q) ≤ (S.card : ℝ) * gFn 0 := by
      calc ∑ p ∈ S, ∑ q ∈ S, gFn (p - q)
          ≤ ∑ p ∈ S, gFn 0 := Finset.sum_le_sum fun p hp => by
              rw [← Finset.add_sum_erase S (fun q => gFn (p - q)) hp]
              have hrest : ∑ q ∈ S.erase p, gFn (p - q) ≤ 0 :=
                Finset.sum_nonpos fun q hq => by
                  have hqp : p ≠ q := (Finset.ne_of_mem_erase hq).symm
                  have hsep := hC_sep p (hC_fin.mem_toFinset.mp hp) q
                    (hC_fin.mem_toFinset.mp (Finset.mem_of_mem_erase hq)) hqp
                  exact gFn_nonpos_of_norm (dist_sq_ge_u0 hsep)
              simp only [sub_self]
              linarith
        _ = (S.card : ℝ) * gFn 0 := by simp
    -- Term 2: for every p ∈ S, ball p (M - r0) ⊆ B, so ∫_B gFn (p - y) dy ≥ ghFn 0 - ε
    have hS2 : (S.card : ℝ) * (ghFn 0 - ε) ≤ ∑ p ∈ S, ∫ y in B, gFn (p - y) := by
      calc (S.card : ℝ) * (ghFn 0 - ε)
          = ∑ _p ∈ S, (ghFn 0 - ε) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ S, ∫ y in B, gFn (p - y) := Finset.sum_le_sum fun p hp => by
              have hpnorm := (hC_fin.mem_toFinset.mp hp).2
              have hsub : Metric.ball p (M - r0) ⊆ B := by
                intro y hy
                rw [Metric.mem_ball, dist_zero_right]
                rw [Metric.mem_ball, dist_eq_norm] at hy
                calc ‖y‖ ≤ ‖y - p‖ + ‖p‖ := by simpa [sub_add_cancel] using norm_add_le (y - p) p
                  _ < (M - r0) + (R + r0) := by linarith
                  _ = R + M := by ring
              have := integral_gFn_shift_ge measurableSet_ball hsub
              linarith
    -- Term 3: split B into B_in = ball 0 R and B \ B_in (via extracted helper lemma)
    have hS3 : ∫ x in B, ∫ y in B, gFn (x - y) ≤
        VB * (ghFn 0 + ε) + (VB - (4 / 3) * π * R ^ 3) * L1 :=
      double_integral_gFn_le hR hMgt htail hε
    -- Combine hboch, hS1, hS2, hS3
    have hcomb : 0 ≤ (S.card : ℝ) * gFn 0 - 2 * lam * ((S.card : ℝ) * (ghFn 0 - ε)) +
        lam ^ 2 * (VB * (ghFn 0 + ε) + (VB - (4 / 3) * π * R ^ 3) * L1) := by
      have h1 := mul_le_mul_of_nonneg_left hS2 (by linarith : 0 ≤ 2 * lam)
      have h2 := mul_le_mul_of_nonneg_left hS3 (sq_nonneg lam)
      linarith
    have hVB_ratio : (VB - (4 / 3) * π * R ^ 3) / VB = 1 - (R / (R + M)) ^ 3 := by
      rw [hVB_eq]; field_simp
    have hcard_le : lam * (ghFn 0 - 3 * ε - (1 - (R / (R + M)) ^ 3) * L1) ≤ gFn 0 := by
      have hrew : (S.card : ℝ) * gFn 0 - 2 * lam * ((S.card : ℝ) * (ghFn 0 - ε)) +
          lam ^ 2 * (VB * (ghFn 0 + ε) + (VB - (4 / 3) * π * R ^ 3) * L1) =
          (S.card : ℝ) * (gFn 0 - lam * (ghFn 0 - 3 * ε - (1 - (R / (R + M)) ^ 3) * L1)) := by
        rw [← hVB_ratio]
        unfold lam
        field_simp
        ring
      rw [hrew] at hcomb
      have hpos_factor : 0 ≤ gFn 0 - lam * (ghFn 0 - 3 * ε - (1 - (R / (R + M)) ^ 3) * L1) :=
        nonneg_of_mul_nonneg_right hcomb hScard_pos
      linarith
    have hlam_bound : lam ≤ gFn 0 / (ghFn 0 - 3 * ε - (1 - (R / (R + M)) ^ 3) * L1) :=
      (le_div_iff₀ hden_pos).mpr hcard_le
    calc (S.card : ℝ) * ((4 / 3) * π * r0 ^ 3) / ((4 / 3) * π * R ^ 3)
        = (4 / 3) * π * r0 ^ 3 * ((R + M) / R) ^ 3 * lam := by
            unfold lam; rw [hVB_eq]; field_simp
      _ ≤ (4 / 3) * π * r0 ^ 3 * ((R + M) / R) ^ 3 *
            (gFn 0 / (ghFn 0 - 3 * ε - (1 - (R / (R + M)) ^ 3) * L1)) := by
              gcongr
      _ ≤ target := hR_lt.le
  exact Filter.limsup_le_of_le (by isBoundedDefault) hev_bound

end RockSaltH2

/-- Proof of `OMA.R_rock_salt_densest_packing_of_two_sphere_sizes_R1.H2`. -/
theorem OMA.solution :
    OMA.R_rock_salt_densest_packing_of_two_sphere_sizes_R1.H2 := by
  intro P hP hsmall
  have hs_pos : 0 < OMA.S_rock_salt_densest_packing_of_two_sphere_sizes.smallRadius :=
    OMA.R_rock_salt_densest_packing_of_two_sphere_sizes_R1.smallRadius_bounds.1
  set s : ℝ := RockSaltH2.r0 / OMA.S_rock_salt_densest_packing_of_two_sphere_sizes.smallRadius
  have hscale_pos : 0 < s := div_pos RockSaltH2.r0_pos hs_pos
  let Q : Set (RockSaltH2.E3 × ℝ) :=
    (fun b => (s • b.1, RockSaltH2.r0)) '' P
  have hQrad : ∀ b ∈ Q, b.2 = RockSaltH2.r0 := by
    rintro _ ⟨_, _, rfl⟩; rfl
  have hQsep : ∀ b ∈ Q, ∀ b' ∈ Q, b ≠ b' → b.2 + b'.2 ≤ dist b.1 b'.1 := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ hne
    have ha_ne : a ≠ a' := fun h => hne (by subst h; rfl)
    have hsep := hP.2 a ha a' ha' ha_ne
    rw [hsmall a ha, hsmall a' ha'] at hsep
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hscale_pos.le]
    calc RockSaltH2.r0 + RockSaltH2.r0
        = s * (OMA.S_rock_salt_densest_packing_of_two_sphere_sizes.smallRadius +
            OMA.S_rock_salt_densest_packing_of_two_sphere_sizes.smallRadius) := by
              dsimp only [s]; field_simp
      _ ≤ s * ‖a.1 - a'.1‖ := by
            rw [← dist_eq_norm]
            exact mul_le_mul_of_nonneg_left hsep hscale_pos.le
  have hU_eq : (⋃ b ∈ Q, Metric.closedBall b.1 b.2) =
      (fun y : RockSaltH2.E3 => s • y) '' (⋃ b ∈ P, Metric.closedBall b.1 b.2) := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion₂.mp hx with ⟨_, ⟨a, ha, rfl⟩, hxa⟩
      refine ⟨s⁻¹ • x, Set.mem_iUnion₂.mpr ⟨a, ha, ?_⟩, smul_inv_smul₀ hscale_pos.ne' x⟩
      rw [hsmall a ha, Metric.mem_closedBall, dist_eq_norm]
      rw [Metric.mem_closedBall, dist_eq_norm] at hxa
      have hsub : s⁻¹ • x - a.1 = s⁻¹ • (x - s • a.1) := by
        rw [smul_sub, inv_smul_smul₀ hscale_pos.ne']
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hscale_pos.le)]
      calc s⁻¹ * ‖x - s • a.1‖ ≤ s⁻¹ * RockSaltH2.r0 := by gcongr
        _ = OMA.S_rock_salt_densest_packing_of_two_sphere_sizes.smallRadius := by
              have hr0 : RockSaltH2.r0 ≠ 0 := RockSaltH2.r0_pos.ne'
              dsimp only [s]; field_simp [hr0]
    · rintro ⟨y, hy, rfl⟩
      rcases Set.mem_iUnion₂.mp hy with ⟨a, ha, hya⟩
      refine Set.mem_iUnion₂.mpr ⟨(s • a.1, RockSaltH2.r0), ⟨a, ha, rfl⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hscale_pos.le]
      rw [hsmall a ha, Metric.mem_closedBall, dist_eq_norm] at hya
      calc s * ‖y - a.1‖
          ≤ s * OMA.S_rock_salt_densest_packing_of_two_sphere_sizes.smallRadius := by gcongr
        _ = RockSaltH2.r0 := by dsimp only [s]; field_simp
  have h := RockSaltH2.density_le_of_r0_packing Q hQrad hQsep
  rw [hU_eq, RockSaltH2.density_image_smul s hscale_pos] at h
  exact h
