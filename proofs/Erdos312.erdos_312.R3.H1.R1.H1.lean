import OMAReductions.R_Erdos312_erdos_312_R3_H1_R1

/-!
# Linear mass bound for the low-mass prime band of Erdős Problem 312

We prove `OMA.R_Erdos312_erdos_312_R3_H1_R1.H1`: if `A` is a finite multiset of primes `p`
with `max t (t * log t) < p < exp t`, `log p < A.count p < p`, and `A.count p / p ≤ log p / t`,
and no sub-multiset `S ≤ A` has reciprocal sum in `(1 - exp (-t), 1]`, then the total
reciprocal mass of `A` is `O(t)`.

## Proof outline
1. For bounded `t ≤ T₀`, `p < exp t` and `A.count p < p` give an immediate `O(t)` bound.
2. For large `t ≥ T₀`, we prove a weighted frequency test via a Gaussian smoothing kernel
   `G_δ(x) = exp(-(x + 1/(2N))² / (2δ²))` (`N = exp t`, `δ = 1 / (8 N √t)`) and
   `fourierIntegral_gaussian`. Independent random multiplicities `Y_p ∈ {0, 1/p, …, r_p/p}`
   (modeled recursively on `List ℕ` without measure-theoretic probability spaces) have
   `E[G_δ(X - 1)] ≤ N⁻⁸`, contradicting the Gaussian main term `≥ δ √ℓ / 6` whenever the
   weighted frequency count in every window `[z - R, z + R]` (`R = 200 √(ℓ t)`) is at most `W / 2`.
3. Applying the frequency test at scale `L = B t` (with weights `m_p / p ≤ log p / t`) bounds
   the large-mass band `m_p / p ≥ 1 / L` by `O(t)` using `∑_{p ∣ q} log p ≤ log q ≤ 2 t`.
4. Splitting `m_p / p < 1 / L` into dyadic scales `ℓ = 2^j L < 2 N` and applying the frequency
   test with unit weights (bounding prime divisors `p ≥ 2 ℓ` of `q ≤ N²` by `2 t / log t`)
   sums geometrically over `j` to `O(t)`.
-/

namespace OMA.Proof_Erdos312_R3_H1_R1_H1

open Finset MeasureTheory Complex Real
open scoped BigOperators

/- ### Part 1: Elementary real and complex calculus bounds -/

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  let f : ℝ → ℝ := fun y => Real.cos y - (1 - y ^ 2 / 2)
  have hderiv : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt f (-Real.sin y + y) y := by
    intro y _
    have h1 := Real.hasDerivAt_cos y
    have h2 : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2) (-y) y := by
      have h : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2) (0 - ((2 : ℕ) : ℝ) * y ^ (2 - 1) / 2) y :=
        (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)
      convert h using 1
      norm_num
    have hsub : HasDerivAt f (-Real.sin y - (-y)) y := h1.sub h2
    convert hsub using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
    · intro y hy
      exact (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
      rw [(hderiv y hy0).deriv]
      have := Real.sin_le hy0
      linarith
  have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [f, Real.cos_zero, sq, mul_zero, zero_div, sub_zero, sub_self] at h0
  linarith

private lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun y => Real.sin y - (y - y ^ 3 / 6)
  have hderiv : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt f (Real.cos y - (1 - y ^ 2 / 2)) y := by
    intro y _
    have h1 := Real.hasDerivAt_sin y
    have h2 : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6) (1 - y ^ 2 / 2) y := by
      have h : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6) (1 - ((3 : ℕ) : ℝ) * y ^ (3 - 1) / 6) y :=
        (hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)
      convert h using 1
      push_cast; ring
    exact h1.sub h2
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
    · intro y hy
      exact (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
      rw [(hderiv y hy0).deriv]
      linarith [one_sub_sq_div_two_le_cos hy0]
  have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [f, Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at h0
  linarith

private lemma cos_le_one_sub_sq_div_two_add_pow_four {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y
  have hderiv : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt f (Real.sin y - (y - y ^ 3 / 6)) y := by
    intro y _
    have h1 := Real.hasDerivAt_cos y
    have h2 : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2 + z ^ 4 / 24) (-y + y ^ 3 / 6) y := by
      have h : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2 + z ^ 4 / 24)
          (0 - ((2 : ℕ) : ℝ) * y ^ (2 - 1) / 2 + ((4 : ℕ) : ℝ) * y ^ (4 - 1) / 24) y :=
        ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
          ((hasDerivAt_pow 4 y).div_const 24)
      convert h using 1
      push_cast; ring
    have hsub : HasDerivAt f ((-y + y ^ 3 / 6) - (-Real.sin y)) y := h2.sub h1
    convert hsub using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
        ((continuous_pow 4).div_const 24)).sub Real.continuous_cos).continuousOn
    · intro y hy
      exact (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
      rw [(hderiv y hy0).deriv]
      linarith [sub_cube_div_six_le_sin hy0]
  have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [f, Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
    zero_div, sub_zero, add_zero, sub_self] at h0
  linarith

private lemma one_sub_cos_ge_sq_div_twelve {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    x ^ 2 / 12 ≤ 1 - Real.cos x := by
  have hcos := cos_le_one_sub_sq_div_two_add_pow_four hx0
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hx2 : x ^ 2 ≤ 10 := by nlinarith
  have hx4 : x ^ 4 ≤ 10 * x ^ 2 := by nlinarith [sq_nonneg x]
  linarith

private lemma norm_cexp_I_mul_sub_quad {x : ℝ} (hx : |x| ≤ 1) :
    ‖Complex.exp (I * (x : ℂ)) - (1 + I * (x : ℂ) - (x : ℂ) ^ 2 / 2)‖ ≤ |x| ^ 3 / 4 := by
  have hre : |Real.cos x - (1 - x ^ 2 / 2)| ≤ |x| ^ 3 / 24 := by
    have hcos_abs : Real.cos x = Real.cos |x| := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.cos_neg]
    have hlb := one_sub_sq_div_two_le_cos (abs_nonneg x)
    have hub := cos_le_one_sub_sq_div_two_add_pow_four (abs_nonneg x)
    rw [← hcos_abs, sq_abs] at hlb hub
    have h4 : |x| ^ 4 ≤ |x| ^ 3 := by
      have : |x| ^ 4 = |x| ^ 3 * |x| := by ring
      rw [this]
      nlinarith [pow_nonneg (abs_nonneg x) 3]
    rw [abs_le]
    constructor <;> linarith
  have him : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
    rcases le_total 0 x with h | h
    · have h1 := Real.sin_le h
      have h2 := sub_cube_div_six_le_sin h
      rw [abs_of_nonneg h, abs_le]
      constructor <;> linarith
    · have h1 := Real.sin_le (neg_nonneg.mpr h)
      have h2 := sub_cube_div_six_le_sin (neg_nonneg.mpr h)
      rw [Real.sin_neg] at h1 h2
      rw [abs_of_nonpos h, abs_le]
      constructor <;> linarith
  let z : ℂ := Complex.exp (I * (x : ℂ)) - (1 + I * (x : ℂ) - (x : ℂ) ^ 2 / 2)
  have hz_re : z.re = Real.cos x - (1 - x ^ 2 / 2) := by
    have he : Complex.exp (I * (x : ℂ)) = Complex.exp ((x : ℂ) * I) := by ring_nf
    simp [z, he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_pow]
  have hz_im : z.im = Real.sin x - x := by
    have he : Complex.exp (I * (x : ℂ)) = Complex.exp ((x : ℂ) * I) := by ring_nf
    simp [z, he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_pow]
  have hnorm_le : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  rw [hz_re, hz_im] at hnorm_le
  change ‖z‖ ≤ |x| ^ 3 / 4
  linarith [pow_nonneg (abs_nonneg x) 3]

private lemma abs_exp_neg_sub_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) :
    |Real.exp (-u) - (1 - u)| ≤ u ^ 2 / 2 := by
  have hlb : 1 - u ≤ Real.exp (-u) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-u)
  have hub : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
    let f : ℝ → ℝ := fun y => (1 - y + y ^ 2 / 2) - Real.exp (-y)
    have hderiv : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt f (Real.exp (-y) - (1 - y)) y := by
      intro y _
      have h1 : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2) (-1 + y) y := by
        have h : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2)
            (0 - 1 + ((2 : ℕ) : ℝ) * y ^ (2 - 1) / 2) y :=
          ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add
            ((hasDerivAt_pow 2 y).div_const 2)
        convert h using 1
        push_cast; ring
      have h2 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-y)) y := by
        have hneg : HasDerivAt (fun z : ℝ => -z) (-1) y := (hasDerivAt_id y).neg
        have hexp : HasDerivAt (fun z : ℝ => Real.exp (-z)) (Real.exp (-y) * (-1)) y := hneg.exp
        convert hexp using 1
        ring
      have hsub : HasDerivAt f ((-1 + y) - (-Real.exp (-y))) y := h1.sub h2
      convert hsub using 1
      ring
    have hmono : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (((continuous_const.sub continuous_id).add ((continuous_pow 2).div_const 2)).sub
          (Real.continuous_exp.comp continuous_neg)).continuousOn
      · intro y hy
        exact (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
        rw [(hderiv y hy0).deriv]
        have := Real.add_one_le_exp (-y)
        linarith
    have h0 : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu0) hu0
    simp only [f, neg_zero, Real.exp_zero, sq, mul_zero, zero_div, sub_zero, add_zero, sub_self] at h0
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℂ) (M : ι → ℝ)
    (hM : ∀ i ∈ s, 0 ≤ M i) (ha : ∀ i ∈ s, ‖a i‖ ≤ M i) (hb : ∀ i ∈ s, ‖b i‖ ≤ M i) :
    ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖ ≤
      ∑ i ∈ s, ‖a i - b i‖ * ∏ j ∈ s.erase i, M j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hM_s : ∀ i ∈ s, 0 ≤ M i := fun i hi => hM i (Finset.mem_insert_of_mem hi)
    have ha_s : ∀ i ∈ s, ‖a i‖ ≤ M i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb_s : ∀ i ∈ s, ‖b i‖ ≤ M i := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i)) := by ring
    have h1 : ‖(a x - b x) * ∏ i ∈ s, a i‖ ≤ ‖a x - b x‖ * ∏ j ∈ s, M j := by
      rw [norm_mul, norm_prod]
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod (fun i _ => norm_nonneg _) ha_s) (norm_nonneg _)
    have h2 : ‖b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))‖ ≤
        M x * ∑ i ∈ s, ‖a i - b i‖ * ∏ j ∈ s.erase i, M j := by
      rw [norm_mul]
      calc ‖b x‖ * ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖
          ≤ M x * ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖ :=
            mul_le_mul_of_nonneg_right (hb x (Finset.mem_insert_self x s)) (norm_nonneg _)
        _ ≤ M x * ∑ i ∈ s, ‖a i - b i‖ * ∏ j ∈ s.erase i, M j :=
            mul_le_mul_of_nonneg_left (ih hM_s ha_s hb_s) (hM x (Finset.mem_insert_self x s))
    have hsum_eq : M x * ∑ i ∈ s, ‖a i - b i‖ * ∏ j ∈ s.erase i, M j =
        ∑ i ∈ s, ‖a i - b i‖ * ∏ j ∈ (insert x s).erase i, M j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hix : x ≠ i := fun h => hx (h ▸ hi)
      rw [Finset.erase_insert_of_ne hix, Finset.prod_insert (by simp [hx])]
      ring
    have herase_x : (insert x s).erase x = s := Finset.erase_insert hx
    rw [herase_x, ← hsum_eq]
    calc ‖a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i‖
        = ‖(a x - b x) * ∏ i ∈ s, a i + b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))‖ := by rw [hsplit]
      _ ≤ ‖(a x - b x) * ∏ i ∈ s, a i‖ + ‖b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))‖ :=
          norm_add_le _ _
      _ ≤ ‖a x - b x‖ * ∏ j ∈ s, M j + M x * ∑ i ∈ s, ‖a i - b i‖ * ∏ j ∈ s.erase i, M j :=
          add_le_add h1 h2

private lemma integral_abs_cube_mul_exp_neg_le {a : ℝ} (ha : 0 < a) :
    ∫ s : ℝ, |s| ^ 3 * Real.exp (-a * s ^ 2) ≤ 27 / a ^ 2 := by
  have hpt : ∀ s : ℝ, |s| ^ 3 * Real.exp (-a * s ^ 2) ≤
      (9 / (a * Real.sqrt a)) * Real.exp (-(a / 2) * s ^ 2) := by
    intro s
    set y : ℝ := Real.sqrt a * |s|
    have hy0 : 0 ≤ y := by positivity
    have hy2 : y ^ 2 = a * s ^ 2 := by
      dsimp only [y]
      rw [mul_pow, Real.sq_sqrt ha.le, sq_abs]
    have hy3_le : y ^ 3 ≤ 9 * Real.exp (y ^ 2 / 2) := by
      have hexp1 : (1 : ℝ) ≤ Real.exp (y ^ 2 / 2) := Real.one_le_exp (by positivity)
      by_cases hy1 : y ≤ 1
      · have : y ^ 3 ≤ 1 := pow_le_one₀ hy0 hy1
        linarith
      · push Not at hy1
        have hy4 : y ^ 3 ≤ y ^ 4 := by
          have : y ^ 4 = y ^ 3 * y := by ring
          rw [this]
          nlinarith [pow_nonneg hy0 3]
        have hfac := Real.pow_div_factorial_le_exp (y ^ 2 / 2) (by positivity) 2
        have hy4' : y ^ 4 ≤ 8 * Real.exp (y ^ 2 / 2) := by
          norm_num [Nat.factorial] at hfac
          linarith
        linarith
    have ha_sqrt_pos : 0 < a * Real.sqrt a := by positivity
    have hys3 : y ^ 3 = (a * Real.sqrt a) * |s| ^ 3 := by
      dsimp only [y]
      rw [mul_pow]
      have : Real.sqrt a ^ 3 = a * Real.sqrt a := by
        rw [pow_succ, Real.sq_sqrt ha.le]
      rw [this]
    have hs3 : |s| ^ 3 ≤ (9 / (a * Real.sqrt a)) * Real.exp (a * s ^ 2 / 2) := by
      rw [← hy2]
      have : (a * Real.sqrt a) * |s| ^ 3 ≤ 9 * Real.exp (y ^ 2 / 2) := by rwa [← hys3]
      rw [div_mul_eq_mul_div, le_div_iff₀ ha_sqrt_pos]
      linarith
    have hexp_mul : Real.exp (a * s ^ 2 / 2) * Real.exp (-a * s ^ 2) = Real.exp (-(a / 2) * s ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc |s| ^ 3 * Real.exp (-a * s ^ 2)
        ≤ (9 / (a * Real.sqrt a)) * Real.exp (a * s ^ 2 / 2) * Real.exp (-a * s ^ 2) :=
          mul_le_mul_of_nonneg_right hs3 (Real.exp_pos _).le
      _ = (9 / (a * Real.sqrt a)) * (Real.exp (a * s ^ 2 / 2) * Real.exp (-a * s ^ 2)) := by ring
      _ = (9 / (a * Real.sqrt a)) * Real.exp (-(a / 2) * s ^ 2) := by rw [hexp_mul]
  have hdom : Integrable (fun s : ℝ => (9 / (a * Real.sqrt a)) * Real.exp (-(a / 2) * s ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).const_mul _
  have hint : Integrable (fun s : ℝ => |s| ^ 3 * Real.exp (-a * s ^ 2)) := by
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun s => ?_)
    · exact (((continuous_abs.pow 3).mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_pow 2)))))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpt s
  have hmono := MeasureTheory.integral_mono hint hdom hpt
  rw [MeasureTheory.integral_const_mul, integral_gaussian (a / 2)] at hmono
  have hpi : Real.sqrt (2 * Real.pi) ≤ 3 := by
    have h1 : 2 * Real.pi ≤ 9 := by linarith [Real.pi_lt_d2]
    calc Real.sqrt (2 * Real.pi) ≤ Real.sqrt 9 := Real.sqrt_le_sqrt h1
      _ = 3 := by norm_num
  have hsqrt_eq : (9 / (a * Real.sqrt a)) * Real.sqrt (Real.pi / (a / 2)) =
      (9 * Real.sqrt (2 * Real.pi)) / a ^ 2 := by
    have h1 : Real.pi / (a / 2) = (2 * Real.pi) / a := by field_simp
    rw [h1, Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi)]
    have ha_ne : a ≠ 0 := ha.ne'
    have hsq_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    field_simp [ha_ne, hsq_ne]
    rw [sq, Real.mul_self_sqrt ha.le]
  rw [hsqrt_eq] at hmono
  have hle : (9 * Real.sqrt (2 * Real.pi)) / a ^ 2 ≤ 27 / a ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  exact hmono.trans hle

private lemma real_gaussian_fourier {b : ℝ} (hb : 0 < b) (y : ℝ) :
    ∫ s : ℝ, Complex.exp (I * (y : ℂ) * (s : ℂ)) * Complex.exp (-(b : ℂ) * (s : ℂ) ^ 2) =
      ((Real.sqrt (Real.pi / b) * Real.exp (-y ^ 2 / (4 * b)) : ℝ) : ℂ) := by
  have hbre : (0 : ℝ) < (b : ℂ).re := by simpa using hb
  have h := fourierIntegral_gaussian hbre (y : ℂ)
  rw [h]
  have h1 : ((Real.pi : ℂ) / (b : ℂ)) ^ ((1 : ℂ) / 2) = ((Real.sqrt (Real.pi / b) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, Real.sqrt_eq_rpow]
    have hnn : 0 ≤ Real.pi / b := by positivity
    rw [Complex.ofReal_cpow hnn]
    norm_num
  have h2 : Complex.exp (-(y : ℂ) ^ 2 / (4 * (b : ℂ))) =
      ((Real.exp (-y ^ 2 / (4 * b)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [h1, h2, Complex.ofReal_mul]

private lemma gaussian_kernel_integral {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    ((δ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
      ∫ s : ℝ, Complex.exp (I * (y : ℂ) * (s : ℂ)) *
        Complex.exp (-(((δ ^ 2 / 2 : ℝ) : ℂ)) * (s : ℂ) ^ 2) =
      ((Real.exp (-y ^ 2 / (2 * δ ^ 2)) : ℝ) : ℂ) := by
  have hb : 0 < δ ^ 2 / 2 := by positivity
  rw [real_gaussian_fourier hb y, ← Complex.ofReal_mul]
  congr 1
  have hsqrt : Real.sqrt (Real.pi / (δ ^ 2 / 2)) = Real.sqrt (2 * Real.pi) / δ := by
    have h1 : Real.pi / (δ ^ 2 / 2) = (2 * Real.pi) / δ ^ 2 := by field_simp
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hδ.le]
  rw [hsqrt]
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have hfrac : -y ^ 2 / (4 * (δ ^ 2 / 2)) = -y ^ 2 / (2 * δ ^ 2) := by ring
  rw [hfrac]
  field_simp [hpi_ne, hδ_ne]

/- ### Part 2: Characteristic function bounds for a single prime factor -/

private noncomputable def dirAvg (r p : ℕ) (s : ℝ) : ℂ :=
  ((1 / ((r : ℝ) + 1) : ℝ) : ℂ) *
    ∑ j ∈ Finset.range (r + 1), Complex.exp (I * (((j : ℝ) / (p : ℝ)) : ℂ) * (s : ℂ))

private noncomputable def factorChar (r p : ℕ) (θ : ℝ) (s : ℝ) : ℂ :=
  ((1 - θ : ℝ) : ℂ) + (θ : ℂ) * dirAvg r p s

private lemma norm_dirAvg_le_one (r p : ℕ) (s : ℝ) : ‖dirAvg r p s‖ ≤ 1 := by
  unfold dirAvg
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hsum : ‖∑ j ∈ Finset.range (r + 1),
      Complex.exp (I * (((j : ℝ) / (p : ℝ)) : ℂ) * (s : ℂ))‖ ≤ (r : ℝ) + 1 := by
    calc ‖∑ j ∈ Finset.range (r + 1), Complex.exp (I * (((j : ℝ) / (p : ℝ)) : ℂ) * (s : ℂ))‖
        ≤ ∑ j ∈ Finset.range (r + 1), ‖Complex.exp (I * (((j : ℝ) / (p : ℝ)) : ℂ) * (s : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ _j ∈ Finset.range (r + 1), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have heq : I * (((j : ℝ) / (p : ℝ)) : ℂ) * (s : ℂ) = (((j : ℝ) / (p : ℝ) * s : ℝ) : ℂ) * I := by
            push_cast; ring
          rw [heq, Complex.norm_exp_ofReal_mul_I]
      _ = (r : ℝ) + 1 := by simp
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  simpa using hsum

private lemma norm_factorChar_le_one {r p : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (s : ℝ) :
    ‖factorChar r p θ s‖ ≤ 1 := by
  unfold factorChar
  calc ‖((1 - θ : ℝ) : ℂ) + (θ : ℂ) * dirAvg r p s‖
      ≤ ‖((1 - θ : ℝ) : ℂ)‖ + ‖(θ : ℂ) * dirAvg r p s‖ := norm_add_le _ _
    _ = (1 - θ) + θ * ‖dirAvg r p s‖ := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
    _ ≤ (1 - θ) + θ * 1 := by nlinarith [norm_dirAvg_le_one r p s]
    _ = 1 := by ring

private lemma norm_sq_factorChar_le_exp {r p : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθhalf : θ ≤ 1 / 2)
    (s : ℝ) :
    ‖factorChar r p θ s‖ ^ 2 ≤ Real.exp (-θ * (1 - (dirAvg r p s).re)) := by
  have hF1 : ‖dirAvg r p s‖ ≤ 1 := norm_dirAvg_le_one r p s
  have hF_re : (dirAvg r p s).re ≤ 1 := (Complex.re_le_norm _).trans hF1
  have hsq : ‖factorChar r p θ s‖ ^ 2 =
      (1 - θ) ^ 2 + 2 * (1 - θ) * θ * (dirAvg r p s).re + θ ^ 2 * ‖dirAvg r p s‖ ^ 2 := by
    unfold factorChar
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hle1 : ‖factorChar r p θ s‖ ^ 2 ≤ 1 - θ * (1 - (dirAvg r p s).re) := by
    rw [hsq]
    have hFsq : ‖dirAvg r p s‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (dirAvg r p s)]
    have h1 : (1 - θ) ^ 2 + 2 * (1 - θ) * θ * (dirAvg r p s).re + θ ^ 2 * ‖dirAvg r p s‖ ^ 2 ≤
        (1 - θ) ^ 2 + 2 * (1 - θ) * θ * (dirAvg r p s).re + θ ^ 2 := by nlinarith
    have h2 : (1 - θ) ^ 2 + 2 * (1 - θ) * θ * (dirAvg r p s).re + θ ^ 2 =
        1 - 2 * θ * (1 - θ) * (1 - (dirAvg r p s).re) := by ring
    nlinarith [mul_nonneg hθ0 (by linarith : 0 ≤ 1 - (dirAvg r p s).re)]
  have hexp : 1 - θ * (1 - (dirAvg r p s).re) ≤ Real.exp (-θ * (1 - (dirAvg r p s).re)) := by
    have := Real.add_one_le_exp (-θ * (1 - (dirAvg r p s).re))
    linarith
  exact hle1.trans hexp

private lemma one_sub_re_dirAvg_ge {r p : ℕ} {ℓ R s : ℝ}
    (hp : 0 < p) (hr2 : 2 ≤ r) (hℓ : 0 < ℓ) (hR0 : 0 < R) (hRℓ : R ≤ ℓ)
    (hr_lb : (p : ℝ) / (2 * ℓ) ≤ (r : ℝ))
    (hdist : ∀ m : ℤ, R < |s / (2 * Real.pi) - (m : ℝ) * (p : ℝ)|) :
    R ^ 2 / (216 * ℓ ^ 2) ≤ 1 - (dirAvg r p s).re := by
  let z : ℝ := s / (2 * Real.pi)
  let m : ℤ := round (z / (p : ℝ))
  let d : ℝ := |z - (m : ℝ) * (p : ℝ)|
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hd_gt : R < d := hdist m
  have hd_le : d ≤ (p : ℝ) / 2 := by
    have hround : |z / (p : ℝ) - (m : ℝ)| ≤ 1 / 2 := abs_sub_round (z / (p : ℝ))
    have hEq : z - (m : ℝ) * (p : ℝ) = (z / (p : ℝ) - (m : ℝ)) * (p : ℝ) := by
      field_simp [hp_pos.ne']
    rw [show d = |z - (m : ℝ) * (p : ℝ)| from rfl, hEq, abs_mul, abs_of_pos hp_pos]
    nlinarith
  let α : ℝ := 2 * Real.pi * d / (p : ℝ)
  have hα_pos : 0 < α := by
    have : 0 < d := hR0.trans hd_gt
    positivity
  have hα_le_pi : α ≤ Real.pi := by
    dsimp only [α]
    rw [div_le_iff₀ hp_pos]
    nlinarith [Real.pi_pos]
  have hcos_eq : ∀ j : ℕ, Real.cos ((j : ℝ) / (p : ℝ) * s) = Real.cos ((j : ℝ) * α) := by
    intro j
    have hs_eq : s = 2 * Real.pi * z := by dsimp only [z]; field_simp [Real.pi_pos.ne']
    have hdiff : (j : ℝ) / (p : ℝ) * s =
        (j : ℝ) * (2 * Real.pi * (z - (m : ℝ) * (p : ℝ)) / (p : ℝ)) +
          ((j * m : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hs_eq]
      push_cast
      field_simp [hp_pos.ne']
      ring
    rw [hdiff, Real.cos_add_int_mul_two_pi]
    have hval : 2 * Real.pi * (z - (m : ℝ) * (p : ℝ)) / (p : ℝ) =
        α ∨ 2 * Real.pi * (z - (m : ℝ) * (p : ℝ)) / (p : ℝ) = -α := by
      rcases abs_cases (z - (m : ℝ) * (p : ℝ)) with ⟨h, _⟩ | ⟨h, _⟩
      · left; dsimp only [α, d]; rw [h]
      · right; dsimp only [α, d]; rw [h]; ring
    rcases hval with h | h
    · rw [h]
    · rw [h, mul_neg, Real.cos_neg]
  have hre_dir : (dirAvg r p s).re =
      (1 / ((r : ℝ) + 1)) * ∑ j ∈ Finset.range (r + 1), Real.cos ((j : ℝ) * α) := by
    unfold dirAvg
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : I * (((j : ℝ) / (p : ℝ)) : ℂ) * (s : ℂ) = (((j : ℝ) / (p : ℝ) * s : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [heq, Complex.exp_ofReal_mul_I_re, hcos_eq j]
  have h1sub : 1 - (dirAvg r p s).re =
      (1 / ((r : ℝ) + 1)) * ∑ j ∈ Finset.range (r + 1), (1 - Real.cos ((j : ℝ) * α)) := by
    rw [hre_dir, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    rw [mul_sub, one_div_mul_cancel hr1]
  by_cases hsmall : (r : ℝ) * α ≤ 2 * Real.pi
  · -- Small r * α: use 1 - cos(j α) ≥ (j α)² / 12 on 0 ≤ j ≤ r / 2
    let m₀ : ℕ := r / 2
    have hm₀_le : m₀ ≤ r := Nat.div_le_self r 2
    have hm₀_sub : Finset.range (m₀ + 1) ⊆ Finset.range (r + 1) :=
      Finset.range_mono (Nat.succ_le_succ hm₀_le)
    have hterm_nn : ∀ j ∈ Finset.range (r + 1), 0 ≤ 1 - Real.cos ((j : ℝ) * α) :=
      fun j _ => by linarith [Real.cos_le_one ((j : ℝ) * α)]
    have hsum_ge :
        ∑ j ∈ Finset.range (m₀ + 1), ((j : ℝ) * α) ^ 2 / 12 ≤
          ∑ j ∈ Finset.range (r + 1), (1 - Real.cos ((j : ℝ) * α)) := by
      calc ∑ j ∈ Finset.range (m₀ + 1), ((j : ℝ) * α) ^ 2 / 12
          ≤ ∑ j ∈ Finset.range (m₀ + 1), (1 - Real.cos ((j : ℝ) * α)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjm : j ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hj2 : 2 * (j : ℝ) ≤ (r : ℝ) := by
              have : 2 * j ≤ r := by omega
              exact_mod_cast this
            have hjα_le : (j : ℝ) * α ≤ Real.pi := by nlinarith
            exact one_sub_cos_ge_sq_div_twelve (by positivity) hjα_le
        _ ≤ ∑ j ∈ Finset.range (r + 1), (1 - Real.cos ((j : ℝ) * α)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hm₀_sub fun j hj _ => hterm_nn j hj
    have hsum_sq : (m₀ : ℝ) ^ 3 / 3 ≤ ∑ j ∈ Finset.range (m₀ + 1), (j : ℝ) ^ 2 := by
      have hind : ∀ n : ℕ, (n : ℝ) ^ 3 / 3 ≤ ∑ j ∈ Finset.range (n + 1), (j : ℝ) ^ 2 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ]
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact hind m₀
    have hm₀_lb : (r : ℝ) / 3 ≤ (m₀ : ℝ) := by
      have : r ≤ 3 * m₀ := by omega
      have : (r : ℝ) ≤ 3 * (m₀ : ℝ) := by exact_mod_cast this
      linarith
    have hr1_le : (r : ℝ) + 1 ≤ 3 / 2 * (r : ℝ) := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      linarith
    have hfactor : ∑ j ∈ Finset.range (m₀ + 1), ((j : ℝ) * α) ^ 2 / 12 =
        (α ^ 2 / 12) * ∑ j ∈ Finset.range (m₀ + 1), (j : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hrα_lb : 3 * R / ℓ ≤ (r : ℝ) * α := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hα_lb : 2 * Real.pi * R / (p : ℝ) ≤ α := by
        dsimp only [α]
        apply div_le_div_of_nonneg_right _ hp_pos.le
        nlinarith
      calc 3 * R / ℓ = ((p : ℝ) / (2 * ℓ)) * (6 * R / (p : ℝ)) := by field_simp [hp_pos.ne', hℓ.ne']; ring
        _ ≤ (r : ℝ) * (2 * Real.pi * R / (p : ℝ)) := by
            apply mul_le_mul hr_lb _ (by positivity) (by positivity)
            apply div_le_div_of_nonneg_right _ hp_pos.le
            nlinarith
        _ ≤ (r : ℝ) * α := mul_le_mul_of_nonneg_left hα_lb (by positivity)
    rw [h1sub]
    rw [hfactor] at hsum_ge
    have hstep1 : (α ^ 2 / 36) * (m₀ : ℝ) ^ 3 ≤
        ∑ j ∈ Finset.range (r + 1), (1 - Real.cos ((j : ℝ) * α)) := by
      nlinarith [sq_nonneg α]
    have hstep2 : (r : ℝ) ^ 3 / 27 ≤ (m₀ : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (r : ℝ) / 3) hm₀_lb 3
      linarith [show ((r : ℝ) / 3) ^ 3 = (r : ℝ) ^ 3 / 27 by ring]
    have hstep3 : ((r : ℝ) * α) ^ 2 * (r : ℝ) / (36 * 27) ≤
        ∑ j ∈ Finset.range (r + 1), (1 - Real.cos ((j : ℝ) * α)) := by
      nlinarith [sq_nonneg α]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hstep4 : ((r : ℝ) * α) ^ 2 / (36 * 27 * (3 / 2)) ≤
        (1 / ((r : ℝ) + 1)) * ∑ j ∈ Finset.range (r + 1), (1 - Real.cos ((j : ℝ) * α)) := by
      rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [sq_nonneg ((r : ℝ) * α)]
    have hstep5 : (3 * R / ℓ) ^ 2 ≤ ((r : ℝ) * α) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hrα_lb 2
    have hstep6 : R ^ 2 / (216 * ℓ ^ 2) ≤ (3 * R / ℓ) ^ 2 / (36 * 27 * (3 / 2)) := by
      have : (3 * R / ℓ) ^ 2 / (36 * 27 * (3 / 2)) = R ^ 2 / (162 * ℓ ^ 2) := by ring
      rw [this]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [sq_nonneg ℓ]
    linarith [div_le_div_of_nonneg_right hstep5 (by norm_num : (0 : ℝ) ≤ 36 * 27 * (3 / 2))]
  · -- Large r * α > 2 π: geometric series bound ‖dirAvg‖ ≤ 1 / 2
    push Not at hsmall
    have hsum_norm : ‖∑ j ∈ Finset.range (r + 1), Complex.exp (I * ((j : ℝ) * α : ℂ))‖ ≤
        Real.pi / α := by
      let ω : ℂ := Complex.exp (I * (α : ℂ))
      have hgeom : (∑ j ∈ Finset.range (r + 1), ω ^ j) * (ω - 1) = ω ^ (r + 1) - 1 :=
        geom_sum_mul ω (r + 1)
      have hsum_eq : ∑ j ∈ Finset.range (r + 1), Complex.exp (I * ((j : ℝ) * α : ℂ)) =
          ∑ j ∈ Finset.range (r + 1), ω ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [ω]
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      have hω_sub_norm : ‖ω - 1‖ = 2 * Real.sin (α / 2) := by
        have h1 : ω - 1 = Complex.exp (I * ((α / 2 : ℝ) : ℂ)) *
            (Complex.exp (I * ((α / 2 : ℝ) : ℂ)) - Complex.exp (-(I * ((α / 2 : ℝ) : ℂ)))) := by
          dsimp only [ω]
          rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
          congr 2
          push_cast
          ring
        have h2 : Complex.exp (I * ((α / 2 : ℝ) : ℂ)) - Complex.exp (-(I * ((α / 2 : ℝ) : ℂ))) =
            2 * I * ((Real.sin (α / 2) : ℝ) : ℂ) := by
          rw [show I * ((α / 2 : ℝ) : ℂ) = ((α / 2 : ℝ) : ℂ) * I by ring,
            show -(((α / 2 : ℝ) : ℂ) * I) = ((-(α / 2) : ℝ) : ℂ) * I by push_cast; ring,
            Complex.exp_mul_I, Complex.exp_mul_I]
          simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
          push_cast
          ring
        rw [h1, h2, norm_mul,
          show I * ((α / 2 : ℝ) : ℂ) = ((α / 2 : ℝ) : ℂ) * I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
        norm_num
      have hsin_lb : α / Real.pi ≤ Real.sin (α / 2) := by
        have := Real.mul_le_sin (by linarith : (0 : ℝ) ≤ α / 2) (by linarith : α / 2 ≤ Real.pi / 2)
        linarith [show 2 / Real.pi * (α / 2) = α / Real.pi by field_simp [Real.pi_pos.ne']]
      have hsin_pos : 0 < Real.sin (α / 2) := lt_of_lt_of_le (by positivity) hsin_lb
      have hω1_norm : ‖ω ^ (r + 1) - 1‖ ≤ 2 := by
        have hωn : ‖ω ^ (r + 1)‖ = 1 := by
          dsimp only [ω]
          rw [norm_pow, show I * (α : ℂ) = (α : ℂ) * I by ring,
            Complex.norm_exp_ofReal_mul_I, one_pow]
        calc ‖ω ^ (r + 1) - 1‖ ≤ ‖ω ^ (r + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [hωn, norm_one]; norm_num
      have hmul_norm := congrArg norm hgeom
      rw [norm_mul, hω_sub_norm] at hmul_norm
      rw [hsum_eq]
      have hle1 : ‖∑ j ∈ Finset.range (r + 1), ω ^ j‖ * (2 * Real.sin (α / 2)) ≤ 2 :=
        hmul_norm ▸ hω1_norm
      have hle2 : ‖∑ j ∈ Finset.range (r + 1), ω ^ j‖ ≤ 1 / Real.sin (α / 2) := by
        rw [le_div_iff₀ hsin_pos]
        linarith
      calc ‖∑ j ∈ Finset.range (r + 1), ω ^ j‖ ≤ 1 / Real.sin (α / 2) := hle2
        _ ≤ 1 / (α / Real.pi) := one_div_le_one_div_of_le (by positivity) hsin_lb
        _ = Real.pi / α := by rw [one_div_div]
    have hre_le : (dirAvg r p s).re ≤ 1 / 2 := by
      have hsum_re : (∑ j ∈ Finset.range (r + 1), Complex.exp (I * ((j : ℝ) * α : ℂ))).re =
          ∑ j ∈ Finset.range (r + 1), Real.cos ((j : ℝ) * α) := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show I * ((j : ℝ) * α : ℂ) = (((j : ℝ) * α : ℝ) : ℂ) * I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re]
      rw [hre_dir, ← hsum_re]
      have h1 : (∑ j ∈ Finset.range (r + 1), Complex.exp (I * ((j : ℝ) * α : ℂ))).re ≤
          Real.pi / α := (Complex.re_le_norm _).trans hsum_norm
      have h2 : (1 / ((r : ℝ) + 1)) * (Real.pi / α) ≤ 1 / 2 := by
        rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ hα_pos]
        nlinarith [Real.pi_pos]
      calc (1 / ((r : ℝ) + 1)) * (∑ j ∈ Finset.range (r + 1), Complex.exp (I * ((j : ℝ) * α : ℂ))).re
          ≤ (1 / ((r : ℝ) + 1)) * (Real.pi / α) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 1 / 2 := h2
    have hR2 : R ^ 2 / (216 * ℓ ^ 2) ≤ 1 / 2 := by
      have : R ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ hR0.le hRℓ 2
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ℓ]
    linarith

/- ### Part 3: Small-frequency Taylor bound for a centered prime factor -/

private lemma sum_range_nat (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), (j : ℝ) = (r : ℝ) * ((r : ℝ) + 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_sq_range_nat (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), (j : ℝ) ^ 2 =
      (r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) / 6 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private noncomputable def factorMean (r p : ℕ) (θ : ℝ) : ℝ :=
  θ * (r : ℝ) / (2 * (p : ℝ))

private noncomputable def factorVar (r p : ℕ) (θ : ℝ) : ℝ :=
  (1 - θ) * (factorMean r p θ) ^ 2 +
    (θ / ((r : ℝ) + 1)) * ∑ j ∈ Finset.range (r + 1), ((j : ℝ) / (p : ℝ) - factorMean r p θ) ^ 2

private lemma factorVar_bounds {r p : ℕ} {θ ℓ : ℝ}
    (hp : 0 < p) (hr2 : 2 ≤ r) (hℓ : 0 < ℓ) (hθ0 : 0 ≤ θ) (hθhalf : θ ≤ 1 / 2)
    (hu_lb : 1 / (2 * ℓ) ≤ (r : ℝ) / (p : ℝ)) (hu_ub : (r : ℝ) / (p : ℝ) ≤ 1 / ℓ) :
    θ / (24 * ℓ ^ 2) ≤ factorVar r p θ ∧ factorVar r p θ ≤ θ / (2 * ℓ ^ 2) := by
  set u : ℝ := (r : ℝ) / (p : ℝ)
  set μ : ℝ := factorMean r p θ
  have hμ : μ = θ * u / 2 := by dsimp only [μ, factorMean, u]; ring
  have hp_ne : (p : ℝ) ≠ 0 := by positivity
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  have hsum_expand :
      ∑ j ∈ Finset.range (r + 1), ((j : ℝ) / (p : ℝ) - μ) ^ 2 =
        ((r : ℝ) + 1) * (u ^ 2 * (2 * (r : ℝ) + 1) / (6 * (r : ℝ)) - μ * u + μ ^ 2) := by
    have hterm : ∀ j ∈ Finset.range (r + 1),
        ((j : ℝ) / (p : ℝ) - μ) ^ 2 =
          (1 / (p : ℝ) ^ 2) * (j : ℝ) ^ 2 - (2 * μ / (p : ℝ)) * (j : ℝ) + μ ^ 2 := by
      intro j _; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_sq_range_nat, sum_range_nat]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    dsimp only [u]
    field_simp [hp_ne, hr_ne]
  have hvar_eq : factorVar r p θ = θ * u ^ 2 * ((2 * (r : ℝ) + 1) / (6 * (r : ℝ)) - θ / 4) := by
    unfold factorVar
    change (1 - θ) * μ ^ 2 + (θ / ((r : ℝ) + 1)) * _ = _
    rw [hsum_expand, hμ]
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    field_simp [hr1_ne, hr_ne]
    ring
  rw [hvar_eq]
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hfrac_lb : 1 / 3 ≤ (2 * (r : ℝ) + 1) / (6 * (r : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hfrac_ub : (2 * (r : ℝ) + 1) / (6 * (r : ℝ)) ≤ 5 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hu2_lb : 1 / (4 * ℓ ^ 2) ≤ u ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hu_lb 2
    linarith [show (1 / (2 * ℓ)) ^ 2 = 1 / (4 * ℓ ^ 2) by ring]
  have hu2_ub : u ^ 2 ≤ 1 / ℓ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hu_ub 2
    linarith [show (1 / ℓ) ^ 2 = 1 / ℓ ^ 2 by ring]
  constructor
  · have h1 : 1 / 6 ≤ (2 * (r : ℝ) + 1) / (6 * (r : ℝ)) - θ / 4 := by linarith
    have h2 : θ / (24 * ℓ ^ 2) = θ * (1 / (4 * ℓ ^ 2)) * (1 / 6) := by ring
    rw [h2]
    nlinarith [mul_nonneg hθ0 (by positivity : (0 : ℝ) ≤ u ^ 2)]
  · have h1 : (2 * (r : ℝ) + 1) / (6 * (r : ℝ)) - θ / 4 ≤ 1 / 2 := by linarith
    have h2 : θ / (2 * ℓ ^ 2) = θ * (1 / ℓ ^ 2) * (1 / 2) := by ring
    rw [h2]
    nlinarith [mul_nonneg hθ0 (by positivity : (0 : ℝ) ≤ u ^ 2)]

private lemma centered_factor_taylor {r p : ℕ} {θ ℓ s : ℝ}
    (hp : 0 < p) (hr2 : 2 ≤ r) (hℓ : 0 < ℓ) (hθ0 : 0 ≤ θ) (hθhalf : θ ≤ 1 / 2)
    (hu_lb : 1 / (2 * ℓ) ≤ (r : ℝ) / (p : ℝ)) (hu_ub : (r : ℝ) / (p : ℝ) ≤ 1 / ℓ)
    (hs : |s| ≤ ℓ / 16) :
    let ψp := Complex.exp (-(I * (factorMean r p θ : ℂ) * (s : ℂ))) * factorChar r p θ s
    let vp := factorVar r p θ
    ‖ψp - Complex.exp (-(vp * s ^ 2 / 2 : ℝ))‖ ≤ vp * |s| ^ 3 / (3 * ℓ) ∧
    ‖ψp‖ ≤ Real.exp (-(vp * s ^ 2 / 4)) := by
  intro ψp vp
  set μ : ℝ := factorMean r p θ
  have hμ_nn : 0 ≤ μ := by dsimp only [μ, factorMean]; positivity
  have hμ_le : μ ≤ 1 / ℓ := by
    dsimp only [μ, factorMean]
    have : (r : ℝ) / (p : ℝ) ≤ 1 / ℓ := hu_ub
    calc θ * (r : ℝ) / (2 * (p : ℝ)) = (θ / 2) * ((r : ℝ) / (p : ℝ)) := by ring
      _ ≤ 1 * (1 / ℓ) := by
          nlinarith [show (0 : ℝ) ≤ (r : ℝ) / (p : ℝ) by positivity, show (0 : ℝ) ≤ 1 / ℓ by positivity]
      _ = 1 / ℓ := one_mul _
  have hψ_expand : ψp =
      ((1 - θ : ℝ) : ℂ) * Complex.exp (I * ((-μ * s : ℝ) : ℂ)) +
      ((θ / ((r : ℝ) + 1) : ℝ) : ℂ) *
        ∑ j ∈ Finset.range (r + 1),
          Complex.exp (I * ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ)) := by
    dsimp only [ψp, factorChar, dirAvg]
    rw [mul_add]
    congr 1
    · rw [mul_comm]
      congr 1
      congr 1
      push_cast
      ring
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have he : Complex.exp (-(I * (μ : ℂ) * (s : ℂ))) *
          Complex.exp (I * (((j : ℝ) / (p : ℝ)) : ℂ) * (s : ℂ)) =
          Complex.exp (I * ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc Complex.exp (-(I * (μ : ℂ) * (s : ℂ))) *
            ((θ : ℂ) * (((1 / ((r : ℝ) + 1) : ℝ) : ℂ) *
              Complex.exp (I * (((j : ℝ) / (p : ℝ)) : ℂ) * (s : ℂ))))
          = ((θ / ((r : ℝ) + 1) : ℝ) : ℂ) *
              (Complex.exp (-(I * (μ : ℂ) * (s : ℂ))) *
                Complex.exp (I * (((j : ℝ) / (p : ℝ)) : ℂ) * (s : ℂ))) := by push_cast; ring
        _ = _ := by rw [he]
  have hlin_zero : (1 - θ) * (-μ) + (θ / ((r : ℝ) + 1)) *
      ∑ j ∈ Finset.range (r + 1), ((j : ℝ) / (p : ℝ) - μ) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, sum_range_nat]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
    have hp_ne : (p : ℝ) ≠ 0 := by positivity
    dsimp only [μ, factorMean]
    field_simp [hr1_ne, hp_ne]
    ring
  have hquad_sum :
      ((1 - θ : ℝ) : ℂ) * (1 + I * ((-μ * s : ℝ) : ℂ) - ((-μ * s : ℝ) : ℂ) ^ 2 / 2) +
      ((θ / ((r : ℝ) + 1) : ℝ) : ℂ) *
        ∑ j ∈ Finset.range (r + 1),
          (1 + I * ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ) -
            ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ) ^ 2 / 2) =
      ((1 - vp * s ^ 2 / 2 : ℝ) : ℂ) := by
    have hS0 : (∑ _j ∈ Finset.range (r + 1), (1 : ℂ)) = (((r : ℝ) + 1 : ℝ) : ℂ) := by
      simp
    have hS1 :
        ∑ j ∈ Finset.range (r + 1), I * ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ) =
          I * (s : ℂ) * ((∑ j ∈ Finset.range (r + 1), ((j : ℝ) / (p : ℝ) - μ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    have hS2 :
        ∑ j ∈ Finset.range (r + 1), ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ) ^ 2 / 2 =
          ((s ^ 2 / 2 : ℝ) : ℂ) *
            ((∑ j ∈ Finset.range (r + 1), ((j : ℝ) / (p : ℝ) - μ) ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hS0, hS1, hS2]
    have hr1_ne : ((r : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (r : ℝ) + 1 ≠ 0)
    have hlinC : (((1 - θ) * (-μ) + (θ / ((r : ℝ) + 1)) *
        ∑ j ∈ Finset.range (r + 1), ((j : ℝ) / (p : ℝ) - μ) : ℝ) : ℂ) = 0 := by
      rw [hlin_zero, Complex.ofReal_zero]
    have hvarC : (vp : ℂ) = ((1 - θ : ℝ) : ℂ) * (μ : ℂ) ^ 2 +
        ((θ / ((r : ℝ) + 1) : ℝ) : ℂ) *
          ((∑ j ∈ Finset.range (r + 1), ((j : ℝ) / (p : ℝ) - μ) ^ 2 : ℝ) : ℂ) := by
      dsimp only [vp, factorVar, μ]
      push_cast
      rfl
    have htr : ((θ / ((r : ℝ) + 1) : ℝ) : ℂ) * (((r : ℝ) + 1 : ℝ) : ℂ) = (θ : ℂ) := by
      push_cast
      field_simp [hr1_ne]
    push_cast at hlinC ⊢
    rw [hvarC]
    push_cast at htr ⊢
    linear_combination htr + I * (s : ℂ) * hlinC
  have hdiff_quad : ‖ψp - ((1 - vp * s ^ 2 / 2 : ℝ) : ℂ)‖ ≤ vp * |s| ^ 3 / (4 * ℓ) := by
    rw [hψ_expand, ← hquad_sum]
    have hrearr :
        (((1 - θ : ℝ) : ℂ) * Complex.exp (I * ((-μ * s : ℝ) : ℂ)) +
          ((θ / ((r : ℝ) + 1) : ℝ) : ℂ) *
            ∑ j ∈ Finset.range (r + 1),
              Complex.exp (I * ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ))) -
        (((1 - θ : ℝ) : ℂ) * (1 + I * ((-μ * s : ℝ) : ℂ) - ((-μ * s : ℝ) : ℂ) ^ 2 / 2) +
          ((θ / ((r : ℝ) + 1) : ℝ) : ℂ) *
            ∑ j ∈ Finset.range (r + 1),
              (1 + I * ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ) -
                ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ) ^ 2 / 2)) =
        ((1 - θ : ℝ) : ℂ) *
          (Complex.exp (I * ((-μ * s : ℝ) : ℂ)) -
            (1 + I * ((-μ * s : ℝ) : ℂ) - ((-μ * s : ℝ) : ℂ) ^ 2 / 2)) +
        ((θ / ((r : ℝ) + 1) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range (r + 1),
            (Complex.exp (I * ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ)) -
              (1 + I * ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ) -
                ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ) ^ 2 / 2)) := by
      have hS := (Finset.sum_sub_distrib (s := Finset.range (r + 1))
        (f := fun j => Complex.exp (I * ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ)))
        (g := fun j => (1 + I * ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ) -
          ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ) ^ 2 / 2))).symm
      linear_combination ((θ / ((r : ℝ) + 1) : ℝ) : ℂ) * hS
    rw [hrearr]
    have hμs : |-μ * s| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_nonneg hμ_nn]
      calc μ * |s| ≤ (1 / ℓ) * (ℓ / 16) := mul_le_mul hμ_le hs (abs_nonneg s) (by positivity)
        _ = 1 / 16 := by field_simp [hℓ.ne']
        _ ≤ 1 := by norm_num
    have ht1 : ‖((1 - θ : ℝ) : ℂ) *
        (Complex.exp (I * ((-μ * s : ℝ) : ℂ)) -
          (1 + I * ((-μ * s : ℝ) : ℂ) - ((-μ * s : ℝ) : ℂ) ^ 2 / 2))‖ ≤
        (1 - θ) * μ ^ 2 * |s| ^ 3 / (4 * ℓ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have h := norm_cexp_I_mul_sub_quad hμs
      have hcube : |-μ * s| ^ 3 ≤ μ ^ 2 * |s| ^ 3 / ℓ := by
        rw [abs_mul, abs_neg, abs_of_nonneg hμ_nn, mul_pow]
        have : μ ^ 3 = μ ^ 2 * μ := by ring
        rw [this]
        calc μ ^ 2 * μ * |s| ^ 3 ≤ μ ^ 2 * (1 / ℓ) * |s| ^ 3 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ_le (sq_nonneg μ))
                (pow_nonneg (abs_nonneg s) 3)
          _ = μ ^ 2 * |s| ^ 3 / ℓ := by ring
      calc (1 - θ) * ‖Complex.exp (I * ((-μ * s : ℝ) : ℂ)) -
              (1 + I * ((-μ * s : ℝ) : ℂ) - ((-μ * s : ℝ) : ℂ) ^ 2 / 2)‖
          ≤ (1 - θ) * (|-μ * s| ^ 3 / 4) := mul_le_mul_of_nonneg_left h (by linarith)
        _ ≤ (1 - θ) * (μ ^ 2 * |s| ^ 3 / ℓ / 4) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcube (by norm_num)) (by linarith)
        _ = (1 - θ) * μ ^ 2 * |s| ^ 3 / (4 * ℓ) := by ring
    have ht2 : ‖((θ / ((r : ℝ) + 1) : ℝ) : ℂ) *
        ∑ j ∈ Finset.range (r + 1),
          (Complex.exp (I * ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ)) -
            (1 + I * ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ) -
              ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ) ^ 2 / 2))‖ ≤
        (θ / ((r : ℝ) + 1)) * (∑ j ∈ Finset.range (r + 1), ((j : ℝ) / (p : ℝ) - μ) ^ 2) *
          |s| ^ 3 / (4 * ℓ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsum_le :
          ‖∑ j ∈ Finset.range (r + 1),
            (Complex.exp (I * ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ)) -
              (1 + I * ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ) -
                ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ) ^ 2 / 2))‖ ≤
          ∑ j ∈ Finset.range (r + 1),
            ((j : ℝ) / (p : ℝ) - μ) ^ 2 * |s| ^ 3 / (4 * ℓ) := by
        calc ‖∑ j ∈ Finset.range (r + 1), _‖
            ≤ ∑ j ∈ Finset.range (r + 1), ‖_‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range (r + 1), ((j : ℝ) / (p : ℝ) - μ) ^ 2 * |s| ^ 3 / (4 * ℓ) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjr : (j : ℝ) ≤ (r : ℝ) := by
                exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hj_le : (j : ℝ) / (p : ℝ) ≤ 1 / ℓ := by
                calc (j : ℝ) / (p : ℝ) ≤ (r : ℝ) / (p : ℝ) :=
                      div_le_div_of_nonneg_right hjr (by positivity)
                  _ ≤ 1 / ℓ := hu_ub
              have hdev_le : |(j : ℝ) / (p : ℝ) - μ| ≤ 1 / ℓ := by
                rw [abs_le]
                constructor <;> linarith [show (0 : ℝ) ≤ (j : ℝ) / (p : ℝ) by positivity]
              have harg : |((j : ℝ) / (p : ℝ) - μ) * s| ≤ 1 := by
                rw [abs_mul]
                calc |(j : ℝ) / (p : ℝ) - μ| * |s| ≤ (1 / ℓ) * (ℓ / 16) :=
                      mul_le_mul hdev_le hs (abs_nonneg s) (by positivity)
                  _ = 1 / 16 := by field_simp [hℓ.ne']
                  _ ≤ 1 := by norm_num
              have h := norm_cexp_I_mul_sub_quad harg
              have hcube : |((j : ℝ) / (p : ℝ) - μ) * s| ^ 3 ≤
                  ((j : ℝ) / (p : ℝ) - μ) ^ 2 * |s| ^ 3 / ℓ := by
                rw [abs_mul, mul_pow]
                have : |(j : ℝ) / (p : ℝ) - μ| ^ 3 =
                    ((j : ℝ) / (p : ℝ) - μ) ^ 2 * |(j : ℝ) / (p : ℝ) - μ| := by
                  rw [pow_succ, sq_abs]
                rw [this]
                calc ((j : ℝ) / (p : ℝ) - μ) ^ 2 * |(j : ℝ) / (p : ℝ) - μ| * |s| ^ 3
                    ≤ ((j : ℝ) / (p : ℝ) - μ) ^ 2 * (1 / ℓ) * |s| ^ 3 :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hdev_le (sq_nonneg ((j : ℝ) / (p : ℝ) - μ)))
                        (pow_nonneg (abs_nonneg s) 3)
                  _ = ((j : ℝ) / (p : ℝ) - μ) ^ 2 * |s| ^ 3 / ℓ := by ring
              calc ‖Complex.exp (I * ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ)) -
                      (1 + I * ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ) -
                        ((((j : ℝ) / (p : ℝ) - μ) * s : ℝ) : ℂ) ^ 2 / 2)‖
                  ≤ |((j : ℝ) / (p : ℝ) - μ) * s| ^ 3 / 4 := h
                _ ≤ (((j : ℝ) / (p : ℝ) - μ) ^ 2 * |s| ^ 3 / ℓ) / 4 :=
                    div_le_div_of_nonneg_right hcube (by norm_num)
                _ = ((j : ℝ) / (p : ℝ) - μ) ^ 2 * |s| ^ 3 / (4 * ℓ) := by ring
      calc (θ / ((r : ℝ) + 1)) * ‖∑ j ∈ Finset.range (r + 1), _‖
          ≤ (θ / ((r : ℝ) + 1)) * ∑ j ∈ Finset.range (r + 1),
              ((j : ℝ) / (p : ℝ) - μ) ^ 2 * |s| ^ 3 / (4 * ℓ) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (θ / ((r : ℝ) + 1)) * (∑ j ∈ Finset.range (r + 1), ((j : ℝ) / (p : ℝ) - μ) ^ 2) *
              |s| ^ 3 / (4 * ℓ) := by
            rw [← Finset.sum_div, ← Finset.sum_mul]
            ring
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (1 - θ) * μ ^ 2 * |s| ^ 3 / (4 * ℓ) +
            (θ / ((r : ℝ) + 1)) * (∑ j ∈ Finset.range (r + 1), ((j : ℝ) / (p : ℝ) - μ) ^ 2) *
              |s| ^ 3 / (4 * ℓ) := add_le_add ht1 ht2
      _ = vp * |s| ^ 3 / (4 * ℓ) := by dsimp only [vp, factorVar, μ]; ring
  obtain ⟨hvp_lb, hvp_ub⟩ := factorVar_bounds hp hr2 hℓ hθ0 hθhalf hu_lb hu_ub
  have hvp_nn : 0 ≤ vp := le_trans (by positivity) hvp_lb
  have hvp_le : vp ≤ 1 / (4 * ℓ ^ 2) := by
    calc vp ≤ θ / (2 * ℓ ^ 2) := hvp_ub
      _ ≤ (1 / 2) / (2 * ℓ ^ 2) := div_le_div_of_nonneg_right hθhalf (by positivity)
      _ = 1 / (4 * ℓ ^ 2) := by ring
  have hvps2_le : vp * s ^ 2 / 2 ≤ 1 / 2 := by
    have hs2 : s ^ 2 ≤ ℓ ^ 2 / 256 := by
      have := pow_le_pow_left₀ (abs_nonneg s) hs 2
      rw [sq_abs] at this
      linarith [show (ℓ / 16) ^ 2 = ℓ ^ 2 / 256 by ring]
    calc vp * s ^ 2 / 2 ≤ (1 / (4 * ℓ ^ 2)) * (ℓ ^ 2 / 256) / 2 := by nlinarith
      _ = 1 / 2048 := by field_simp [hℓ.ne']; ring
      _ ≤ 1 / 2 := by norm_num
  constructor
  · have hexp_err : ‖((1 - vp * s ^ 2 / 2 : ℝ) : ℂ) - Complex.exp (-(vp * s ^ 2 / 2 : ℝ))‖ ≤
        vp * |s| ^ 3 / (12 * ℓ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm]
      have h1 := abs_exp_neg_sub_one_sub_le (by positivity : 0 ≤ vp * s ^ 2 / 2)
      have h2 : (vp * s ^ 2 / 2) ^ 2 / 2 ≤ vp * |s| ^ 3 / (12 * ℓ) := by
        have hs4 : s ^ 4 = |s| ^ 3 * |s| := by
          rw [show s ^ 4 = |s| ^ 4 by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring,
            show |s| ^ 4 = (|s| ^ 2) ^ 2 by ring, sq_abs]]
          ring
        have h3 : (vp * s ^ 2 / 2) ^ 2 / 2 = vp * vp * |s| ^ 3 * |s| / 8 := by
          calc (vp * s ^ 2 / 2) ^ 2 / 2 = vp * vp * s ^ 4 / 8 := by ring
            _ = vp * vp * (|s| ^ 3 * |s|) / 8 := by rw [hs4]
            _ = vp * vp * |s| ^ 3 * |s| / 8 := by ring
        rw [h3]
        calc vp * vp * |s| ^ 3 * |s| / 8
            ≤ vp * (1 / (4 * ℓ ^ 2)) * |s| ^ 3 * (ℓ / 16) / 8 := by
              have hnn1 : 0 ≤ vp * |s| ^ 3 := by positivity
              have hStepA : vp * vp * |s| ^ 3 ≤ vp * (1 / (4 * ℓ ^ 2)) * |s| ^ 3 := by nlinarith
              have hStepB : vp * vp * |s| ^ 3 * |s| ≤
                  vp * (1 / (4 * ℓ ^ 2)) * |s| ^ 3 * (ℓ / 16) :=
                mul_le_mul hStepA hs (abs_nonneg s) (by positivity)
              linarith
          _ = vp * |s| ^ 3 / (512 * ℓ) := by field_simp [hℓ.ne']; ring
          _ ≤ vp * |s| ^ 3 / (12 * ℓ) := by
              apply div_le_div_of_nonneg_left (by positivity) (by positivity)
              linarith
      exact h1.trans h2
    calc ‖ψp - Complex.exp (-(vp * s ^ 2 / 2 : ℝ))‖
        = ‖(ψp - ((1 - vp * s ^ 2 / 2 : ℝ) : ℂ)) +
            (((1 - vp * s ^ 2 / 2 : ℝ) : ℂ) - Complex.exp (-(vp * s ^ 2 / 2 : ℝ)))‖ := by ring_nf
      _ ≤ ‖ψp - ((1 - vp * s ^ 2 / 2 : ℝ) : ℂ)‖ +
            ‖((1 - vp * s ^ 2 / 2 : ℝ) : ℂ) - Complex.exp (-(vp * s ^ 2 / 2 : ℝ))‖ :=
          norm_add_le _ _
      _ ≤ vp * |s| ^ 3 / (4 * ℓ) + vp * |s| ^ 3 / (12 * ℓ) := add_le_add hdiff_quad hexp_err
      _ = vp * |s| ^ 3 / (3 * ℓ) := by ring
  · have hnorm_tri : ‖ψp‖ ≤ 1 - vp * s ^ 2 / 2 + vp * |s| ^ 3 / (4 * ℓ) := by
      have h1 : ‖ψp‖ ≤ ‖((1 - vp * s ^ 2 / 2 : ℝ) : ℂ)‖ + ‖ψp - ((1 - vp * s ^ 2 / 2 : ℝ) : ℂ)‖ := by
        have hsplit : ψp = ((1 - vp * s ^ 2 / 2 : ℝ) : ℂ) + (ψp - ((1 - vp * s ^ 2 / 2 : ℝ) : ℂ)) := by ring
        calc ‖ψp‖ = ‖((1 - vp * s ^ 2 / 2 : ℝ) : ℂ) + (ψp - ((1 - vp * s ^ 2 / 2 : ℝ) : ℂ))‖ := by
              rw [← hsplit]
          _ ≤ ‖((1 - vp * s ^ 2 / 2 : ℝ) : ℂ)‖ + ‖ψp - ((1 - vp * s ^ 2 / 2 : ℝ) : ℂ)‖ :=
              norm_add_le _ _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h1
      linarith
    have hcube_le : vp * |s| ^ 3 / (4 * ℓ) ≤ vp * s ^ 2 / 4 := by
      have hs3 : |s| ^ 3 = s ^ 2 * |s| := by rw [pow_succ, sq_abs]
      rw [hs3]
      calc vp * (s ^ 2 * |s|) / (4 * ℓ) ≤ vp * (s ^ 2 * (ℓ / 16)) / (4 * ℓ) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            nlinarith [mul_nonneg hvp_nn (sq_nonneg s)]
        _ = vp * s ^ 2 / 64 := by field_simp [hℓ.ne']; ring
        _ ≤ vp * s ^ 2 / 4 := by nlinarith [mul_nonneg hvp_nn (sq_nonneg s)]
    have hexp : 1 - vp * s ^ 2 / 4 ≤ Real.exp (-(vp * s ^ 2 / 4)) := by
      have := Real.add_one_le_exp (-(vp * s ^ 2 / 4))
      linarith
    linarith

/- ### Part 4: Recursive finite expectation over a list of distinct primes -/

private noncomputable def evalExp (r : ℕ → ℕ) (θ : ℕ → ℝ) (F : ℝ → ℂ) : List ℕ → ℝ → ℂ
  | [], shift => F shift
  | p :: ps, shift =>
      ((1 - θ p : ℝ) : ℂ) * evalExp r θ F ps shift +
      ((θ p / ((r p : ℝ) + 1) : ℝ) : ℂ) *
        ∑ j ∈ Finset.range (r p + 1), evalExp r θ F ps (shift + (j : ℝ) / (p : ℝ))

private lemma evalExp_cexp (r : ℕ → ℕ) (θ : ℕ → ℝ) (s : ℝ) :
    ∀ (L : List ℕ) (shift : ℝ),
      evalExp r θ (fun x => Complex.exp (I * (x : ℂ) * (s : ℂ))) L shift =
        Complex.exp (I * (shift : ℂ) * (s : ℂ)) *
          (L.map fun p => factorChar (r p) p (θ p) s).prod
  | [], shift => by simp [evalExp]
  | p :: ps, shift => by
    simp only [evalExp, List.map_cons, List.prod_cons]
    rw [evalExp_cexp r θ s ps shift]
    have hsum :
        ∑ j ∈ Finset.range (r p + 1),
          evalExp r θ (fun x => Complex.exp (I * (x : ℂ) * (s : ℂ))) ps
            (shift + (j : ℝ) / (p : ℝ)) =
        Complex.exp (I * (shift : ℂ) * (s : ℂ)) *
          (ps.map fun q => factorChar (r q) q (θ q) s).prod *
          ∑ j ∈ Finset.range (r p + 1),
            Complex.exp (I * (((j : ℝ) / (p : ℝ)) : ℂ) * (s : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [evalExp_cexp r θ s ps (shift + (j : ℝ) / (p : ℝ))]
      have he : Complex.exp (I * ((shift + (j : ℝ) / (p : ℝ) : ℝ) : ℂ) * (s : ℂ)) =
          Complex.exp (I * (shift : ℂ) * (s : ℂ)) *
            Complex.exp (I * (((j : ℝ) / (p : ℝ)) : ℂ) * (s : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [he]
      ring
    rw [hsum]
    unfold factorChar dirAvg
    push_cast
    ring

private lemma evalExp_integral (r : ℕ → ℕ) (θ : ℕ → ℝ) (K : ℝ → ℂ)
    (hK : ∀ x : ℝ, Integrable (fun s : ℝ => K s * Complex.exp (I * (x : ℂ) * (s : ℂ)))) :
    ∀ (L : List ℕ) (shift : ℝ),
      evalExp r θ (fun x => ∫ s : ℝ, K s * Complex.exp (I * (x : ℂ) * (s : ℂ))) L shift =
        ∫ s : ℝ, K s * evalExp r θ (fun x => Complex.exp (I * (x : ℂ) * (s : ℂ))) L shift
  | [], shift => rfl
  | p :: ps, shift => by
    simp only [evalExp]
    rw [evalExp_integral r θ K hK ps shift]
    have hsum_eq :
        ∑ j ∈ Finset.range (r p + 1),
          evalExp r θ (fun x => ∫ s : ℝ, K s * Complex.exp (I * (x : ℂ) * (s : ℂ))) ps
            (shift + (j : ℝ) / (p : ℝ)) =
        ∑ j ∈ Finset.range (r p + 1),
          ∫ s : ℝ, K s * evalExp r θ (fun x => Complex.exp (I * (x : ℂ) * (s : ℂ))) ps
            (shift + (j : ℝ) / (p : ℝ)) :=
      Finset.sum_congr rfl fun j _ => evalExp_integral r θ K hK ps (shift + (j : ℝ) / (p : ℝ))
    have hint_branch : ∀ sh : ℝ,
        Integrable (fun s : ℝ => K s *
          evalExp r θ (fun x => Complex.exp (I * (x : ℂ) * (s : ℂ))) ps sh) := by
      intro sh
      have hrew : (fun s : ℝ => K s *
          evalExp r θ (fun x => Complex.exp (I * (x : ℂ) * (s : ℂ))) ps sh) =
        fun s : ℝ => (K s * Complex.exp (I * (sh : ℂ) * (s : ℂ))) *
          (ps.map fun q => factorChar (r q) q (θ q) s).prod := by
        ext s; rw [evalExp_cexp]; ring
      rw [hrew]
      have hcont : Continuous (fun s : ℝ => (ps.map fun q => factorChar (r q) q (θ q) s).prod) := by
        refine continuous_list_prod _ fun q _ => ?_
        unfold factorChar dirAvg
        refine continuous_const.add (continuous_const.mul (continuous_const.mul ?_))
        refine continuous_finsetSum _ fun j _ => ?_
        exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hbd_gen : ∀ (L' : List ℕ) (s : ℝ),
          ‖(L'.map fun q => factorChar (r q) q (θ q) s).prod‖ ≤
            (L'.map fun q => |1 - θ q| + |θ q|).prod := by
        intro L' s
        induction L' with
        | nil => simp
        | cons q qs ihq =>
          simp only [List.map_cons, List.prod_cons, norm_mul]
          have hq : ‖factorChar (r q) q (θ q) s‖ ≤ |1 - θ q| + |θ q| := by
            unfold factorChar
            calc ‖((1 - θ q : ℝ) : ℂ) + (θ q : ℂ) * dirAvg (r q) q s‖
                ≤ ‖((1 - θ q : ℝ) : ℂ)‖ + ‖(θ q : ℂ) * dirAvg (r q) q s‖ := norm_add_le _ _
              _ = |1 - θ q| + |θ q| * ‖dirAvg (r q) q s‖ := by
                  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                    Real.norm_eq_abs]
              _ ≤ |1 - θ q| + |θ q| * 1 := by nlinarith [norm_dirAvg_le_one (r q) q s, abs_nonneg (θ q)]
              _ = |1 - θ q| + |θ q| := by ring
          exact mul_le_mul hq ihq (norm_nonneg _) (by positivity)
      have hbd : ∃ C : ℝ, ∀ s : ℝ, ‖(ps.map fun q => factorChar (r q) q (θ q) s).prod‖ ≤ C :=
        ⟨(ps.map fun q => |1 - θ q| + |θ q|).prod, hbd_gen ps⟩
      obtain ⟨C, hC⟩ := hbd
      exact ((hK sh).norm.const_mul C).mono'
        ((hK sh).aestronglyMeasurable.mul hcont.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun s => by
          rw [norm_mul, mul_comm C]
          exact mul_le_mul_of_nonneg_left (hC s) (norm_nonneg _))
    rw [hsum_eq, ← MeasureTheory.integral_finsetSum _ (fun j _ => hint_branch _),
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add ((hint_branch shift).const_mul _)
        ((MeasureTheory.integrable_finsetSum _ fun j _ => hint_branch _).const_mul _)]
    congr 1
    ext s
    simp only [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => by ring

private lemma evalExp_real_le (r : ℕ → ℕ) (θ : ℕ → ℝ) (f : ℝ → ℝ) (M : ℝ) (A : Multiset ℕ)
    (hθ : ∀ p, 0 ≤ θ p ∧ θ p ≤ 1)
    (hf : ∀ S ≤ A, f ((S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum - 1) ≤ M) :
    ∀ (L : List ℕ) (S₀ : Multiset ℕ),
      L.Nodup → (∀ p ∈ L, p ∉ S₀ ∧ r p ≤ A.count p) → S₀ ≤ A →
      (evalExp r θ (fun x => (f x : ℂ)) L ((S₀.map (fun n : ℕ => (n : ℝ)⁻¹)).sum - 1)).re ≤ M
  | [], S₀, _, _, hS₀ => by
    simp only [evalExp, Complex.ofReal_re]
    exact hf S₀ hS₀
  | p :: ps, S₀, hnd, hL, hS₀ => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hp_not_ps, hps_nd⟩ := hnd
    obtain ⟨hp_not_S₀, hrp⟩ := hL p List.mem_cons_self
    have hps_L : ∀ q ∈ ps, q ∉ S₀ ∧ r q ≤ A.count q :=
      fun q hq => hL q (List.mem_cons_of_mem p hq)
    have h1 := evalExp_real_le r θ f M A hθ hf ps S₀ hps_nd hps_L hS₀
    have h2 : ∀ j ∈ Finset.range (r p + 1),
        (evalExp r θ (fun x => (f x : ℂ)) ps
          ((S₀.map (fun n : ℕ => (n : ℝ)⁻¹)).sum - 1 + (j : ℝ) / (p : ℝ))).re ≤ M := by
      intro j hj
      have hjr : j ≤ r p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      let S₁ : Multiset ℕ := S₀ + Multiset.replicate j p
      have hS₁_le : S₁ ≤ A := by
        rw [Multiset.le_iff_count]
        intro q
        dsimp only [S₁]
        rw [Multiset.count_add, Multiset.count_replicate]
        by_cases hqp : p = q
        · subst hqp
          rw [if_pos rfl, Multiset.count_eq_zero_of_notMem hp_not_S₀, zero_add]
          exact hjr.trans hrp
        · rw [if_neg hqp, add_zero]
          exact Multiset.le_iff_count.mp hS₀ q
      have hps_L1 : ∀ q ∈ ps, q ∉ S₁ ∧ r q ≤ A.count q := by
        intro q hq
        obtain ⟨hqS₀, hrc⟩ := hps_L q hq
        refine ⟨?_, hrc⟩
        dsimp only [S₁]
        rw [Multiset.mem_add, not_or]
        refine ⟨hqS₀, ?_⟩
        rw [Multiset.mem_replicate]
        rintro ⟨_, rfl⟩
        exact hp_not_ps hq
      have hsum_eq : (S₁.map (fun n : ℕ => (n : ℝ)⁻¹)).sum - 1 =
          (S₀.map (fun n : ℕ => (n : ℝ)⁻¹)).sum - 1 + (j : ℝ) / (p : ℝ) := by
        dsimp only [S₁]
        rw [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
          nsmul_eq_mul, div_eq_mul_inv]
        ring
      rw [← hsum_eq]
      exact evalExp_real_le r θ f M A hθ hf ps S₁ hps_nd hps_L1 hS₁_le
    simp only [evalExp, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_sum]
    have hsum_le :
        ∑ j ∈ Finset.range (r p + 1),
          (evalExp r θ (fun x => (f x : ℂ)) ps
            ((S₀.map (fun n : ℕ => (n : ℝ)⁻¹)).sum - 1 + (j : ℝ) / (p : ℝ))).re ≤
        ((r p : ℝ) + 1) * M := by
      calc ∑ j ∈ Finset.range (r p + 1), _ ≤ ∑ _j ∈ Finset.range (r p + 1), M :=
            Finset.sum_le_sum h2
        _ = ((r p : ℝ) + 1) * M := by simp
    have hθ0 := (hθ p).1
    have hθ1 := (hθ p).2
    have hr1_pos : (0 : ℝ) < (r p : ℝ) + 1 := by positivity
    calc (1 - θ p) * _ + (θ p / ((r p : ℝ) + 1)) * ∑ j ∈ Finset.range (r p + 1), _
        ≤ (1 - θ p) * M + (θ p / ((r p : ℝ) + 1)) * (((r p : ℝ) + 1) * M) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left h1 (by linarith)
          · exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = M := by field_simp [hr1_pos.ne']; ring

/- ### Part 5: Weighted frequency test via Gaussian kernel -/

private lemma exp_ge_linear_sq {t : ℝ} (ht : 120 ≤ t) :
    Real.exp t ≥ t ^ 4 := by
  have h5 := Real.pow_div_factorial_le_exp t (by linarith) 5
  have : t ^ 4 ≤ t ^ 5 / (Nat.factorial 5 : ℝ) := by
    norm_num [Nat.factorial]
    have hpow : t ^ 5 = t ^ 4 * t := by ring
    rw [hpow]
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 4]
  linarith

private lemma small_freq_bound {ℓ σ2 s : ℝ} {E : Finset ℕ} {r : ℕ → ℕ} {θ : ℕ → ℝ}
    (hℓ_pos : 0 < ℓ)
    (hE2 : ∀ p ∈ E, 0 < p)
    (hr_props : ∀ p ∈ E, 2 ≤ r p ∧ 1 / (2 * ℓ) ≤ (r p : ℝ) / (p : ℝ) ∧ (r p : ℝ) / (p : ℝ) ≤ 1 / ℓ)
    (hθ_bounds : ∀ p ∈ E, 0 ≤ θ p ∧ θ p ≤ 1 / 2)
    (hmean_sum : ∑ p ∈ E, factorMean (r p) p (θ p) = 1)
    (hσ2_eq : σ2 = ∑ p ∈ E, factorVar (r p) p (θ p))
    (hs : |s| ≤ ℓ / 16) :
    ‖Complex.exp (-(I * (s : ℂ))) * (∏ p ∈ E, factorChar (r p) p (θ p) s) -
        Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))‖ ≤
      (2 * σ2 / (3 * ℓ)) * |s| ^ 3 * Real.exp (-(σ2 / 4) * s ^ 2) := by
  classical
  let a : ℕ → ℂ := fun p =>
    Complex.exp (-(I * (factorMean (r p) p (θ p) : ℂ) * (s : ℂ))) *
      factorChar (r p) p (θ p) s
  let b : ℕ → ℂ := fun p => Complex.exp (-(factorVar (r p) p (θ p) * s ^ 2 / 2 : ℝ))
  let Mf : ℕ → ℝ := fun p => Real.exp (-(factorVar (r p) p (θ p) * s ^ 2 / 4))
  have hψ_prod : Complex.exp (-(I * (s : ℂ))) * (∏ p ∈ E, factorChar (r p) p (θ p) s) =
      ∏ p ∈ E, a p := by
    dsimp only [a]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum,
      hmean_sum, Complex.ofReal_one]
    ring
  have hexp_prod : Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ)) = ∏ p ∈ E, b p := by
    dsimp only [b]
    rw [hσ2_eq, ← Complex.exp_sum]
    congr 1
    rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← Finset.sum_div, ← Finset.sum_mul]
  rw [hψ_prod, hexp_prod]
  have hprops : ∀ p ∈ E,
      ‖a p - b p‖ ≤ factorVar (r p) p (θ p) * |s| ^ 3 / (3 * ℓ) ∧
      ‖a p‖ ≤ Mf p ∧ ‖b p‖ ≤ Mf p ∧ 0 ≤ Mf p := by
    intro p hp
    obtain ⟨hr2, hul, huu⟩ := hr_props p hp
    have hθ0 := (hθ_bounds p hp).1
    have hct := centered_factor_taylor (hE2 p hp) hr2 hℓ_pos hθ0 (hθ_bounds p hp).2 hul huu hs
    have hvp_nn : 0 ≤ factorVar (r p) p (θ p) := le_trans (by positivity)
      (factorVar_bounds (hE2 p hp) hr2 hℓ_pos hθ0 (hθ_bounds p hp).2 hul huu).1
    refine ⟨hct.1, hct.2, ?_, Real.exp_nonneg _⟩
    dsimp only [b, Mf]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s])
  have htele := norm_prod_sub_prod_le E a b Mf
    (fun p hp => (hprops p hp).2.2.2) (fun p hp => (hprops p hp).2.1) (fun p hp => (hprops p hp).2.2.1)
  have hprod_erase : ∀ p ∈ E, ∏ q ∈ E.erase p, Mf q ≤ 2 * Real.exp (-(σ2 / 4) * s ^ 2) := by
    intro p hp
    have hmul : Mf p * ∏ q ∈ E.erase p, Mf q = ∏ q ∈ E, Mf q := Finset.mul_prod_erase E Mf hp
    have hall : ∏ q ∈ E, Mf q = Real.exp (-(σ2 / 4) * s ^ 2) := by
      dsimp only [Mf]
      rw [hσ2_eq, ← Real.exp_sum]
      congr 1
      rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]
      ring
    have hvp_ub : factorVar (r p) p (θ p) ≤ 1 / (4 * ℓ ^ 2) := by
      obtain ⟨hr2, hul, huu⟩ := hr_props p hp
      have h1 := (factorVar_bounds (hE2 p hp) hr2 hℓ_pos (hθ_bounds p hp).1 (hθ_bounds p hp).2 hul huu).2
      calc factorVar (r p) p (θ p) ≤ θ p / (2 * ℓ ^ 2) := h1
        _ ≤ (1 / 2) / (2 * ℓ ^ 2) := div_le_div_of_nonneg_right (hθ_bounds p hp).2 (by positivity)
        _ = 1 / (4 * ℓ ^ 2) := by ring
    have hMf_lb : 1 / 2 ≤ Mf p := by
      dsimp only [Mf]
      have hs2 : s ^ 2 ≤ ℓ ^ 2 / 256 := by
        have := pow_le_pow_left₀ (abs_nonneg s) hs 2
        rw [sq_abs] at this
        linarith [show (ℓ / 16) ^ 2 = ℓ ^ 2 / 256 by ring]
      have hexp_arg : -1 / 2 ≤ -(factorVar (r p) p (θ p) * s ^ 2 / 4) := by
        have hvp_mul : factorVar (r p) p (θ p) * s ^ 2 ≤ (1 / (4 * ℓ ^ 2)) * (ℓ ^ 2 / 256) :=
          mul_le_mul hvp_ub hs2 (sq_nonneg s) (by positivity)
        have hdiv4 : factorVar (r p) p (θ p) * s ^ 2 / 4 ≤ (1 / (4 * ℓ ^ 2)) * (ℓ ^ 2 / 256) / 4 :=
          div_le_div_of_nonneg_right hvp_mul (by norm_num)
        have hval : (1 / (4 * ℓ ^ 2)) * (ℓ ^ 2 / 256) / 4 = 1 / 4096 := by
          field_simp [hℓ_pos.ne']; ring
        linarith
      have h1 : 1 / 2 ≤ Real.exp (-1 / 2) := by
        have := Real.add_one_le_exp (-1 / 2 : ℝ)
        linarith
      exact h1.trans (Real.exp_le_exp.mpr hexp_arg)
    have hnn : 0 ≤ ∏ q ∈ E.erase p, Mf q := Finset.prod_nonneg fun q _ => Real.exp_nonneg _
    have hhalf : (1 / 2 : ℝ) * ∏ q ∈ E.erase p, Mf q ≤ Mf p * ∏ q ∈ E.erase p, Mf q :=
      mul_le_mul_of_nonneg_right hMf_lb hnn
    linarith
  calc ‖(∏ p ∈ E, a p) - (∏ p ∈ E, b p)‖
      ≤ ∑ p ∈ E, ‖a p - b p‖ * ∏ q ∈ E.erase p, Mf q := htele
    _ ≤ ∑ p ∈ E, (factorVar (r p) p (θ p) * |s| ^ 3 / (3 * ℓ)) *
          (2 * Real.exp (-(σ2 / 4) * s ^ 2)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hr2, hul, huu⟩ := hr_props p hp
        have hθ0 := (hθ_bounds p hp).1
        have hvp0 : 0 ≤ factorVar (r p) p (θ p) := le_trans (by positivity)
          (factorVar_bounds (hE2 p hp) hr2 hℓ_pos hθ0 (hθ_bounds p hp).2 hul huu).1
        exact mul_le_mul (hprops p hp).1 (hprod_erase p hp)
          (Finset.prod_nonneg fun q _ => Real.exp_nonneg _) (by positivity)
    _ = (2 * σ2 / (3 * ℓ)) * |s| ^ 3 * Real.exp (-(σ2 / 4) * s ^ 2) := by
        rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul, ← hσ2_eq]
        ring

open Classical in
private lemma med_freq_bound {t ℓ K G W s : ℝ} {E : Finset ℕ} {r : ℕ → ℕ} {w θ : ℕ → ℝ}
    (ht : 10000 ≤ t)
    (hℓ_lb : (10 ^ 10 : ℝ) * t ≤ ℓ)
    (hE2 : ∀ p ∈ E, 0 < p)
    (hr_props : ∀ p ∈ E, 2 ≤ r p ∧ 1 / (2 * ℓ) ≤ (r p : ℝ) / (p : ℝ))
    (hθ_bounds : ∀ p ∈ E, 0 ≤ θ p ∧ θ p ≤ 1 / 2)
    (hθ_def : ∀ p ∈ E, θ p = 2 * w p / G)
    (hG_pos : 0 < G)
    (hG_ub : G ≤ W / ℓ)
    (hW_def : W = ∑ p ∈ E, w p)
    (hW_gt_2K : 2 * K < W)
    (hwin : ∀ z : ℝ, ℓ / (32 * Real.pi) ≤ z → z ≤ Real.exp t ^ 2 / (2 * Real.pi) →
      (∑ p ∈ E.filter (fun (p : ℕ) => ∃ m : ℤ, |z - (m : ℝ) * (p : ℝ)| ≤ 200 * Real.sqrt (ℓ * t)),
        w p) ≤ K)
    (hs_lb : ℓ / 16 < |s|) (hs_ub : |s| ≤ Real.exp t ^ 2) :
    ‖Complex.exp (-(I * (s : ℂ))) * ∏ p ∈ E, factorChar (r p) p (θ p) s‖ ≤
      (Real.exp t) ^ (-6 : ℤ) := by
  set N : ℝ := Real.exp t
  set R : ℝ := 200 * Real.sqrt (ℓ * t)
  have hℓ_pos : 0 < ℓ := by linarith
  have hN_pos : 0 < N := Real.exp_pos t
  set z : ℝ := |s| / (2 * Real.pi)
  have hz_lb : ℓ / (32 * Real.pi) ≤ z := by
    dsimp only [z]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ℓ ≤ 16 * |s| := by linarith
    calc ℓ * (2 * Real.pi) ≤ (16 * |s|) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = |s| * (32 * Real.pi) := by ring
  have hz_ub : z ≤ N ^ 2 / (2 * Real.pi) :=
    div_le_div_of_nonneg_right hs_ub (by positivity)
  let E_near : Finset ℕ := E.filter fun (p : ℕ) => ∃ m : ℤ, |z - (m : ℝ) * (p : ℝ)| ≤ R
  let E_far : Finset ℕ := E.filter fun (p : ℕ) => ∀ m : ℤ, R < |z - (m : ℝ) * (p : ℝ)|
  have hE_split : W = (∑ p ∈ E_near, w p) + (∑ p ∈ E_far, w p) := by
    have hdisj : Disjoint E_near E_far := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      obtain ⟨m, hm⟩ := (Finset.mem_filter.mp h1).2
      linarith [(Finset.mem_filter.mp h2).2 m]
    have hunion : E_near ∪ E_far = E := by
      ext p
      simp only [E_near, E_far, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        by_cases h : ∃ m : ℤ, |z - (m : ℝ) * (p : ℝ)| ≤ R
        · exact Or.inl ⟨hp, h⟩
        · push Not at h; exact Or.inr ⟨hp, h⟩
    rw [hW_def, ← hunion, Finset.sum_union hdisj]
  have hnear_le : ∑ p ∈ E_near, w p ≤ K := hwin z hz_lb hz_ub
  have hfar_w : W / 2 ≤ ∑ p ∈ E_far, w p := by linarith
  have hfar_θ : ℓ ≤ ∑ p ∈ E_far, θ p := by
    have heq : ∑ p ∈ E_far, θ p = 2 * (∑ p ∈ E_far, w p) / G := by
      have : ∑ p ∈ E_far, θ p = ∑ p ∈ E_far, 2 * w p / G :=
        Finset.sum_congr rfl fun p hp => hθ_def p (Finset.mem_filter.mp hp).1
      rw [this, ← Finset.sum_div, ← Finset.mul_sum]
    rw [heq, le_div_iff₀ hG_pos]
    have : G * ℓ ≤ W := by rwa [le_div_iff₀ hℓ_pos] at hG_ub
    linarith
  have hR_le_ℓ : R ≤ ℓ := by
    dsimp only [R]
    have h1 : (200 * Real.sqrt (ℓ * t)) ^ 2 ≤ ℓ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    nlinarith [Real.sqrt_nonneg (ℓ * t)]
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hψ_sq : ‖Complex.exp (-(I * (s : ℂ))) * ∏ p ∈ E, factorChar (r p) p (θ p) s‖ ^ 2 ≤
      Real.exp (-(R ^ 2 / (216 * ℓ ^ 2)) * ∑ p ∈ E_far, θ p) := by
    rw [norm_mul, show -(I * (s : ℂ)) = ((-s : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod, ← Finset.prod_pow]
    have hsub : E_far ⊆ E := Finset.filter_subset _ E
    have hprod_le : ∏ p ∈ E, ‖factorChar (r p) p (θ p) s‖ ^ 2 ≤
        ∏ p ∈ E_far, ‖factorChar (r p) p (θ p) s‖ ^ 2 := by
      have hsplit := Finset.prod_sdiff hsub (f := fun p => ‖factorChar (r p) p (θ p) s‖ ^ 2)
      rw [← hsplit]
      have h1 : ∏ p ∈ E \ E_far, ‖factorChar (r p) p (θ p) s‖ ^ 2 ≤ 1 :=
        Finset.prod_le_one (fun p _ => sq_nonneg _) (fun p hp => by
          have hpE : p ∈ E := (Finset.mem_sdiff.mp hp).1
          have := norm_factorChar_le_one (r := r p) (p := p)
            (hθ_bounds p hpE).1 (by linarith [(hθ_bounds p hpE).2]) s
          nlinarith [norm_nonneg (factorChar (r p) p (θ p) s)])
      have h2 : 0 ≤ ∏ p ∈ E_far, ‖factorChar (r p) p (θ p) s‖ ^ 2 :=
        Finset.prod_nonneg fun p _ => sq_nonneg _
      nlinarith
    have hfar_prod : ∏ p ∈ E_far, ‖factorChar (r p) p (θ p) s‖ ^ 2 ≤
        ∏ p ∈ E_far, Real.exp (-(R ^ 2 / (216 * ℓ ^ 2)) * θ p) := by
      refine Finset.prod_le_prod (fun p _ => sq_nonneg _) fun p hp => ?_
      have hpE : p ∈ E := (Finset.mem_filter.mp hp).1
      have hdist_z := (Finset.mem_filter.mp hp).2
      have hdist_s : ∀ m : ℤ, R < |s / (2 * Real.pi) - (m : ℝ) * (p : ℝ)| := by
        intro m
        rcases le_total 0 s with hs0 | hs0
        · have : z = s / (2 * Real.pi) := by dsimp only [z]; rw [abs_of_nonneg hs0]
          rw [← this]; exact hdist_z m
        · have : z = -s / (2 * Real.pi) := by dsimp only [z]; rw [abs_of_nonpos hs0]
          have hneg := hdist_z (-m)
          rw [this] at hneg
          have heq : |-s / (2 * Real.pi) - ((-m : ℤ) : ℝ) * (p : ℝ)| =
              |s / (2 * Real.pi) - (m : ℝ) * (p : ℝ)| := by
            rw [← abs_neg]; congr 1; push_cast; ring
          rwa [← heq]
      obtain ⟨hr2, hul⟩ := hr_props p hpE
      have hp_pos : 0 < p := hE2 p hpE
      have hr_lb : (p : ℝ) / (2 * ℓ) ≤ (r p : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)] at hul
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hre := one_sub_re_dirAvg_ge hp_pos hr2 hℓ_pos hR_pos hR_le_ℓ hr_lb hdist_s
      have hsq := norm_sq_factorChar_le_exp (r := r p) (p := p)
        (hθ_bounds p hpE).1 (hθ_bounds p hpE).2 s
      exact hsq.trans (Real.exp_le_exp.mpr (by nlinarith [(hθ_bounds p hpE).1]))
    rw [← Real.exp_sum, ← Finset.mul_sum] at hfar_prod
    exact hprod_le.trans hfar_prod
  have hexp_le : -(R ^ 2 / (216 * ℓ ^ 2)) * ∑ p ∈ E_far, θ p ≤ -12 * t := by
    have hR2 : R ^ 2 = 40000 * (ℓ * t) := by
      dsimp only [R]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h1 : (R ^ 2 / (216 * ℓ ^ 2)) * ∑ p ∈ E_far, θ p ≥ (R ^ 2 / (216 * ℓ ^ 2)) * ℓ :=
      mul_le_mul_of_nonneg_left hfar_θ (by positivity)
    have h2 : (R ^ 2 / (216 * ℓ ^ 2)) * ℓ = 40000 / 216 * t := by
      rw [hR2]; field_simp [hℓ_pos.ne']
    linarith
  have hsq_le : ‖Complex.exp (-(I * (s : ℂ))) * ∏ p ∈ E, factorChar (r p) p (θ p) s‖ ^ 2 ≤
      (N ^ (-6 : ℤ)) ^ 2 := by
    have hN12 : Real.exp (-12 * t) = (N ^ (-6 : ℤ)) ^ 2 := by
      dsimp only [N]
      rw [zpow_neg, zpow_ofNat, inv_pow, ← pow_mul, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1; ring
    rw [← hN12]
    exact hψ_sq.trans (Real.exp_le_exp.mpr hexp_le)
  nlinarith [norm_nonneg (Complex.exp (-(I * (s : ℂ))) * ∏ p ∈ E, factorChar (r p) p (θ p) s),
    zpow_nonneg hN_pos.le (-6 : ℤ)]

private lemma err_integrals_bound {t ℓ σ2 δ : ℝ}
    (ht : 10000 ≤ t) (hℓ_lb : (10 ^ 10 : ℝ) * t ≤ ℓ)
    (hσ2_lb : 1 / (12 * ℓ) ≤ σ2) (hδ_eq : δ = 1 / (8 * Real.exp t * Real.sqrt t)) :
    let N : ℝ := Real.exp t
    Integrable (fun s : ℝ => (δ / Real.sqrt (2 * Real.pi)) * (2 * σ2 / (3 * ℓ)) * |s| ^ 3 *
        Real.exp (-(σ2 / 4) * s ^ 2)) ∧
    Integrable (fun s : ℝ => if |s| ≤ N ^ 2 then (δ / Real.sqrt (2 * Real.pi)) * N ^ (-6 : ℤ) else 0) ∧
    Integrable (fun s : ℝ => 2 * (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 * N ^ 4 / 4)) *
        Real.exp (-(δ ^ 2 / 4) * s ^ 2)) ∧
    Integrable (fun s : ℝ => (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(σ2 * (ℓ / 16) ^ 2 / 2)) *
        Real.exp (-(δ ^ 2 / 2) * s ^ 2)) ∧
    (∫ s : ℝ, (δ / Real.sqrt (2 * Real.pi)) * (2 * σ2 / (3 * ℓ)) * |s| ^ 3 *
        Real.exp (-(σ2 / 4) * s ^ 2)) ≤ 2000 * δ ∧
    (∫ s : ℝ, if |s| ≤ N ^ 2 then (δ / Real.sqrt (2 * Real.pi)) * N ^ (-6 : ℤ) else 0) ≤
        δ * N ^ (-4 : ℤ) ∧
    (∫ s : ℝ, 2 * (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 * N ^ 4 / 4)) *
        Real.exp (-(δ ^ 2 / 4) * s ^ 2)) ≤ 4 * N ^ (-10 : ℤ) ∧
    (∫ s : ℝ, (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(σ2 * (ℓ / 16) ^ 2 / 2)) *
        Real.exp (-(δ ^ 2 / 2) * s ^ 2)) ≤ N ^ (-10 : ℤ) := by
  intro N
  have hℓ_pos : 0 < ℓ := by linarith
  have hN_pos : 0 < N := Real.exp_pos t
  have hN_big : t ^ 4 ≤ N := exp_ge_linear_sq (by linarith)
  have hσ2_pos : 0 < σ2 := lt_of_lt_of_le (by positivity) hσ2_lb
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have hI1_int : Integrable (fun s : ℝ =>
      (δ / Real.sqrt (2 * Real.pi)) * (2 * σ2 / (3 * ℓ)) * |s| ^ 3 *
        Real.exp (-(σ2 / 4) * s ^ 2)) := by
    have hdom : Integrable (fun s : ℝ =>
        (9 / ((σ2 / 4) * Real.sqrt (σ2 / 4))) * Real.exp (-((σ2 / 4) / 2) * s ^ 2)) :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < (σ2 / 4) / 2)).const_mul _
    have hcore : Integrable (fun s : ℝ => |s| ^ 3 * Real.exp (-(σ2 / 4) * s ^ 2)) := by
      have ha : 0 < σ2 / 4 := by positivity
      refine hdom.mono' (((continuous_abs.pow 3).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun s => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      set a := σ2 / 4
      set y := Real.sqrt a * |s|
      have hy0 : 0 ≤ y := by positivity
      have hy2 : y ^ 2 = a * s ^ 2 := by dsimp only [y]; rw [mul_pow, Real.sq_sqrt ha.le, sq_abs]
      have hy3 : y ^ 3 ≤ 9 * Real.exp (y ^ 2 / 2) := by
        have h1 : (1 : ℝ) ≤ Real.exp (y ^ 2 / 2) := Real.one_le_exp (by positivity)
        by_cases hy1 : y ≤ 1
        · have : y ^ 3 ≤ 1 := pow_le_one₀ hy0 hy1
          linarith
        · push Not at hy1
          have hy4 : y ^ 3 ≤ y ^ 4 := by
            have : y ^ 4 = y ^ 3 * y := by ring
            rw [this]
            nlinarith [pow_nonneg hy0 3]
          have hfac := Real.pow_div_factorial_le_exp (y ^ 2 / 2) (by positivity) 2
          norm_num [Nat.factorial] at hfac
          linarith
      have hys3 : y ^ 3 = (a * Real.sqrt a) * |s| ^ 3 := by
        dsimp only [y]
        have : Real.sqrt a ^ 3 = a * Real.sqrt a := by rw [pow_succ, Real.sq_sqrt ha.le]
        rw [mul_pow, this]
      have hs3 : |s| ^ 3 ≤ (9 / (a * Real.sqrt a)) * Real.exp (a * s ^ 2 / 2) := by
        rw [← hy2, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      have hexp_mul : Real.exp (a * s ^ 2 / 2) * Real.exp (-a * s ^ 2) = Real.exp (-(a / 2) * s ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc |s| ^ 3 * Real.exp (-a * s ^ 2)
          ≤ (9 / (a * Real.sqrt a)) * Real.exp (a * s ^ 2 / 2) * Real.exp (-a * s ^ 2) :=
            mul_le_mul_of_nonneg_right hs3 (Real.exp_pos _).le
        _ = (9 / (a * Real.sqrt a)) * Real.exp (-(a / 2) * s ^ 2) := by rw [mul_assoc, hexp_mul]
    have hrew : (fun s : ℝ =>
        (δ / Real.sqrt (2 * Real.pi)) * (2 * σ2 / (3 * ℓ)) * |s| ^ 3 *
          Real.exp (-(σ2 / 4) * s ^ 2)) =
      fun s : ℝ => ((δ / Real.sqrt (2 * Real.pi)) * (2 * σ2 / (3 * ℓ))) *
        (|s| ^ 3 * Real.exp (-(σ2 / 4) * s ^ 2)) := by ext s; ring
    rw [hrew]
    exact hcore.const_mul _
  have hI2_int : Integrable (fun s : ℝ =>
      if |s| ≤ N ^ 2 then (δ / Real.sqrt (2 * Real.pi)) * N ^ (-6 : ℤ) else 0) := by
    have hrew : (fun s : ℝ =>
        if |s| ≤ N ^ 2 then (δ / Real.sqrt (2 * Real.pi)) * N ^ (-6 : ℤ) else 0) =
      Set.indicator (Set.Icc (-(N ^ 2)) (N ^ 2))
        (fun _ => (δ / Real.sqrt (2 * Real.pi)) * N ^ (-6 : ℤ)) := by
      ext s; simp [Set.indicator, Set.mem_Icc, abs_le]
    rw [hrew]
    exact integrableOn_const (hs := measure_Icc_lt_top.ne) |>.integrable_indicator measurableSet_Icc
  have hI3_int : Integrable (fun s : ℝ =>
      2 * (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 * N ^ 4 / 4)) *
        Real.exp (-(δ ^ 2 / 4) * s ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < δ ^ 2 / 4)).const_mul _
  have hI4_int : Integrable (fun s : ℝ =>
      (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(σ2 * (ℓ / 16) ^ 2 / 2)) *
        Real.exp (-(δ ^ 2 / 2) * s ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < δ ^ 2 / 2)).const_mul _
  have hE1_val :
      ∫ s : ℝ, (δ / Real.sqrt (2 * Real.pi)) * (2 * σ2 / (3 * ℓ)) * |s| ^ 3 *
        Real.exp (-(σ2 / 4) * s ^ 2) ≤ 2000 * δ := by
    have hrew : (fun s : ℝ =>
        (δ / Real.sqrt (2 * Real.pi)) * (2 * σ2 / (3 * ℓ)) * |s| ^ 3 *
          Real.exp (-(σ2 / 4) * s ^ 2)) =
      fun s : ℝ => ((δ / Real.sqrt (2 * Real.pi)) * (2 * σ2 / (3 * ℓ))) *
        (|s| ^ 3 * Real.exp (-(σ2 / 4) * s ^ 2)) := by ext s; ring
    rw [hrew, MeasureTheory.integral_const_mul]
    have hcube := integral_abs_cube_mul_exp_neg_le (by positivity : 0 < σ2 / 4)
    have hpi2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      have : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      calc (2 : ℝ) = Real.sqrt 4 := by norm_num
        _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt this
    have hprod_le : (δ / Real.sqrt (2 * Real.pi)) * (2 * σ2 / (3 * ℓ)) * (27 / (σ2 / 4) ^ 2) ≤
        2000 * δ := by
      have h1 : (2 * σ2 / (3 * ℓ)) * (27 / (σ2 / 4) ^ 2) = 288 / (ℓ * σ2) := by
        field_simp [hℓ_pos.ne', hσ2_pos.ne']; ring
      rw [mul_assoc, h1]
      have h2 : 1 / 12 ≤ ℓ * σ2 := by
        have := mul_le_mul_of_nonneg_left hσ2_lb hℓ_pos.le
        have h3 : ℓ * (1 / (12 * ℓ)) = 1 / 12 := by field_simp [hℓ_pos.ne']
        linarith
      have h3 : 288 / (ℓ * σ2) ≤ 3456 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have h4 : δ / Real.sqrt (2 * Real.pi) ≤ δ / 2 :=
        div_le_div_of_nonneg_left hδ_pos.le (by norm_num) hpi2
      calc (δ / Real.sqrt (2 * Real.pi)) * (288 / (ℓ * σ2))
          ≤ (δ / 2) * 3456 := mul_le_mul h4 h3 (by positivity) (by positivity)
        _ ≤ 2000 * δ := by linarith
    exact (mul_le_mul_of_nonneg_left hcube (by positivity)).trans hprod_le
  have hE2_val :
      ∫ s : ℝ, (if |s| ≤ N ^ 2 then (δ / Real.sqrt (2 * Real.pi)) * N ^ (-6 : ℤ) else 0) ≤
        δ * N ^ (-4 : ℤ) := by
    have hrew : (fun s : ℝ =>
        if |s| ≤ N ^ 2 then (δ / Real.sqrt (2 * Real.pi)) * N ^ (-6 : ℤ) else 0) =
      Set.indicator (Set.Icc (-(N ^ 2)) (N ^ 2))
        (fun _ => (δ / Real.sqrt (2 * Real.pi)) * N ^ (-6 : ℤ)) := by
      ext s; simp [Set.indicator, Set.mem_Icc, abs_le]
    rw [hrew, MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by nlinarith [sq_nonneg N])]
    have hpi2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      have : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      calc (2 : ℝ) = Real.sqrt 4 := by norm_num
        _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt this
    have hNpow : N ^ 2 * N ^ (-6 : ℤ) = N ^ (-4 : ℤ) := by
      have hN_ne : N ≠ 0 := hN_pos.ne'
      rw [← zpow_ofNat N 2, ← zpow_add₀ hN_ne]
      norm_num
    have h1 : N ^ 2 - -(N ^ 2) = 2 * N ^ 2 := by ring
    rw [h1]
    calc 2 * N ^ 2 * (δ / Real.sqrt (2 * Real.pi) * N ^ (-6 : ℤ))
        = (2 / Real.sqrt (2 * Real.pi)) * (δ * (N ^ 2 * N ^ (-6 : ℤ))) := by ring
      _ ≤ 1 * (δ * N ^ (-4 : ℤ)) := by
          rw [hNpow]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_one (by positivity)]
          exact hpi2
      _ = δ * N ^ (-4 : ℤ) := one_mul _
  have hE3_val :
      ∫ s : ℝ, 2 * (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 * N ^ 4 / 4)) *
        Real.exp (-(δ ^ 2 / 4) * s ^ 2) ≤ 4 * N ^ (-10 : ℤ) := by
    rw [MeasureTheory.integral_const_mul, integral_gaussian (δ ^ 2 / 4)]
    have hsqrt : Real.sqrt (Real.pi / (δ ^ 2 / 4)) = 2 * Real.sqrt Real.pi / δ := by
      have h1 : Real.pi / (δ ^ 2 / 4) = 4 * Real.pi / δ ^ 2 := by field_simp
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by norm_num, Real.sqrt_sq hδ_pos.le]
    rw [hsqrt]
    have hcoeff : 2 * (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 * N ^ 4 / 4)) *
        (2 * Real.sqrt Real.pi / δ) ≤ 4 * Real.exp (-(δ ^ 2 * N ^ 4 / 4)) := by
      have h1 : 2 * (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 * N ^ 4 / 4)) *
          (2 * Real.sqrt Real.pi / δ) =
          (4 * Real.sqrt Real.pi / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 * N ^ 4 / 4)) := by
        field_simp [hδ_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
        ring
      rw [h1]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have hsq : Real.sqrt Real.pi ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith [Real.pi_pos])
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      linarith
    have hexp_tail : Real.exp (-(δ ^ 2 * N ^ 4 / 4)) ≤ N ^ (-10 : ℤ) := by
      have harg : δ ^ 2 * N ^ 4 / 4 = N ^ 2 / (256 * t) := by
        rw [hδ_eq]
        have hN_ne : N ≠ 0 := hN_pos.ne'
        rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
        field_simp [hN_ne, (by linarith : t ≠ 0)]
        ring
      have h10t : 10 * t ≤ N ^ 2 / (256 * t) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 2560 * t ^ 2 ≤ t ^ 4 := by
          have : (2560 : ℝ) ≤ t ^ 2 := by nlinarith
          nlinarith [sq_nonneg t]
        have h2 : (1 : ℝ) ≤ N := by
          have ha : (1 : ℝ) ≤ t ^ 2 := by nlinarith
          have hb : (1 : ℝ) ≤ t ^ 4 := by nlinarith [sq_nonneg t]
          linarith
        have h3 : N ≤ N ^ 2 := by nlinarith
        linarith [show 10 * t * (256 * t) = 2560 * t ^ 2 by ring]
      have hN10 : Real.exp (-10 * t) = N ^ (-10 : ℤ) := by
        dsimp only [N]
        rw [zpow_neg, zpow_ofNat, ← Real.exp_nat_mul, ← Real.exp_neg]
        congr 1; ring
      rw [harg, ← hN10]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_left hexp_tail (by norm_num : (0 : ℝ) ≤ 4)]
  have hE4_val :
      ∫ s : ℝ, (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(σ2 * (ℓ / 16) ^ 2 / 2)) *
        Real.exp (-(δ ^ 2 / 2) * s ^ 2) ≤ N ^ (-10 : ℤ) := by
    rw [MeasureTheory.integral_const_mul, integral_gaussian (δ ^ 2 / 2)]
    have hsqrt : Real.sqrt (Real.pi / (δ ^ 2 / 2)) = Real.sqrt (2 * Real.pi) / δ := by
      have h1 : Real.pi / (δ ^ 2 / 2) = 2 * Real.pi / δ ^ 2 := by field_simp
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hδ_pos.le]
    rw [hsqrt]
    have hcancel : (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(σ2 * (ℓ / 16) ^ 2 / 2)) *
        (Real.sqrt (2 * Real.pi) / δ) = Real.exp (-(σ2 * (ℓ / 16) ^ 2 / 2)) := by
      field_simp [hδ_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
    rw [hcancel]
    have harg : 10 * t ≤ σ2 * (ℓ / 16) ^ 2 / 2 := by
      have h1 : (1 / (12 * ℓ)) * (ℓ / 16) ^ 2 / 2 = ℓ / 6144 := by field_simp [hℓ_pos.ne']; ring
      have h2 : (1 / (12 * ℓ)) * (ℓ / 16) ^ 2 / 2 ≤ σ2 * (ℓ / 16) ^ 2 / 2 := by
        nlinarith [sq_nonneg (ℓ / 16)]
      linarith
    have hN10 : Real.exp (-10 * t) = N ^ (-10 : ℤ) := by
      dsimp only [N]
      rw [zpow_neg, zpow_ofNat, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1; ring
    rw [← hN10]
    exact Real.exp_le_exp.mpr (by linarith)
  exact ⟨hI1_int, hI2_int, hI3_int, hI4_int, hE1_val, hE2_val, hE3_val, hE4_val⟩

private lemma main_term_bound {t ℓ σ2 δ : ℝ}
    (ht : 10000 ≤ t) (hℓ_pos : 0 < ℓ) (hℓ_ub : ℓ ≤ 2 * Real.exp t)
    (hσ2_lb : 1 / (12 * ℓ) ≤ σ2) (hσ2_ub : σ2 ≤ 2 / ℓ)
    (hδ_eq : δ = 1 / (8 * Real.exp t * Real.sqrt t)) :
    let N : ℝ := Real.exp t
    let K : ℝ → ℂ := fun s =>
      ((δ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (I * ((1 / (2 * N) : ℝ) : ℂ) * (s : ℂ)) *
        Complex.exp (-(((δ ^ 2 / 2 : ℝ) : ℂ)) * (s : ℂ) ^ 2)
    (∫ s : ℝ, K s * Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))) =
      ((δ / Real.sqrt (δ ^ 2 + σ2) *
        Real.exp (-1 / (8 * N ^ 2 * (δ ^ 2 + σ2))) : ℝ) : ℂ) ∧
    δ * Real.sqrt ℓ / 6 ≤
      δ / Real.sqrt (δ ^ 2 + σ2) * Real.exp (-1 / (8 * N ^ 2 * (δ ^ 2 + σ2))) := by
  intro N K
  have hN_pos : 0 < N := Real.exp_pos t
  have hN_big : t ^ 4 ≤ N := exp_ge_linear_sq (by linarith)
  have hσ2_pos : 0 < σ2 := lt_of_lt_of_le (by positivity) hσ2_lb
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  constructor
  · have hrew : (fun s : ℝ => K s * Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))) =
        fun s : ℝ => ((δ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          (Complex.exp (I * ((1 / (2 * N) : ℝ) : ℂ) * (s : ℂ)) *
            Complex.exp (-((((δ ^ 2 + σ2) / 2 : ℝ) : ℂ)) * (s : ℂ) ^ 2)) := by
      ext s
      dsimp only [K]
      have he : Complex.exp (-(((δ ^ 2 / 2 : ℝ) : ℂ)) * (s : ℂ) ^ 2) *
          Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ)) =
          Complex.exp (-((((δ ^ 2 + σ2) / 2 : ℝ) : ℂ)) * (s : ℂ) ^ 2) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [mul_assoc, mul_assoc, he]
    rw [hrew, MeasureTheory.integral_const_mul,
      real_gaussian_fourier (by positivity : 0 < (δ ^ 2 + σ2) / 2) (1 / (2 * N)),
      ← Complex.ofReal_mul]
    congr 1
    have hsqrt : Real.sqrt (Real.pi / ((δ ^ 2 + σ2) / 2)) =
        Real.sqrt (2 * Real.pi) / Real.sqrt (δ ^ 2 + σ2) := by
      have h1 : Real.pi / ((δ ^ 2 + σ2) / 2) = (2 * Real.pi) / (δ ^ 2 + σ2) := by field_simp
      rw [h1, Real.sqrt_div (by positivity)]
    rw [hsqrt]
    have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hexp_arg : -(1 / (2 * N)) ^ 2 / (4 * ((δ ^ 2 + σ2) / 2)) =
        -1 / (8 * N ^ 2 * (δ ^ 2 + σ2)) := by
      field_simp [hN_pos.ne', (by positivity : δ ^ 2 + σ2 ≠ 0)]
      ring
    rw [hexp_arg]
    field_simp [hpi_ne]
  · have hδ2_le_σ2 : δ ^ 2 ≤ σ2 := by
      have h1 : δ ^ 2 = 1 / (64 * N ^ 2 * t) := by
        rw [hδ_eq, div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
        ring
      rw [h1]
      have h2 : 1 / (24 * N) ≤ σ2 := by
        calc 1 / (24 * N) = 1 / (12 * (2 * N)) := by ring
          _ ≤ 1 / (12 * ℓ) := one_div_le_one_div_of_le (by positivity) (by linarith)
          _ ≤ σ2 := hσ2_lb
      have h3 : 1 / (64 * N ^ 2 * t) ≤ 1 / (24 * N) := by
        apply one_div_le_one_div_of_le (by positivity)
        have hN1 : (1 : ℝ) ≤ N := by
          calc (1 : ℝ) ≤ t := by linarith
            _ = t ^ 1 := (pow_one t).symm
            _ ≤ t ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
            _ ≤ N := hN_big
        have hNt : 1 ≤ N * t := by nlinarith
        nlinarith [mul_nonneg hN_pos.le (by linarith : (0 : ℝ) ≤ N * t)]
      linarith
    have hdenom : Real.sqrt (δ ^ 2 + σ2) ≤ 2 / Real.sqrt ℓ := by
      have h1 : δ ^ 2 + σ2 ≤ 4 / ℓ := by
        linarith [show 2 / ℓ + 2 / ℓ = 4 / ℓ by ring]
      calc Real.sqrt (δ ^ 2 + σ2) ≤ Real.sqrt (4 / ℓ) := Real.sqrt_le_sqrt h1
        _ = 2 / Real.sqrt ℓ := by
            rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    have hquot : δ * Real.sqrt ℓ / 2 ≤ δ / Real.sqrt (δ ^ 2 + σ2) := by
      rw [div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by positivity))]
      have hsq_pos : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ_pos
      calc δ * Real.sqrt ℓ * Real.sqrt (δ ^ 2 + σ2)
          ≤ δ * Real.sqrt ℓ * (2 / Real.sqrt ℓ) := mul_le_mul_of_nonneg_left hdenom (by positivity)
        _ = δ * 2 := by field_simp [hsq_pos.ne']
    have hexp_lb : 1 / 3 ≤ Real.exp (-1 / (8 * N ^ 2 * (δ ^ 2 + σ2))) := by
      have harg : -1 ≤ -1 / (8 * N ^ 2 * (δ ^ 2 + σ2)) := by
        rw [neg_div, neg_le_neg_iff, div_le_one (by positivity)]
        have h1 : 1 / (24 * N) ≤ δ ^ 2 + σ2 := by
          have : 1 / (24 * N) ≤ σ2 := by
            calc 1 / (24 * N) = 1 / (12 * (2 * N)) := by ring
              _ ≤ 1 / (12 * ℓ) := one_div_le_one_div_of_le (by positivity) (by linarith)
              _ ≤ σ2 := hσ2_lb
          nlinarith [sq_nonneg δ]
        have h2 : N / 3 ≤ 8 * N ^ 2 * (δ ^ 2 + σ2) := by
          calc N / 3 = 8 * N ^ 2 * (1 / (24 * N)) := by field_simp [hN_pos.ne']; ring
            _ ≤ 8 * N ^ 2 * (δ ^ 2 + σ2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        have hN3 : (3 : ℝ) ≤ N := by
          calc (3 : ℝ) ≤ t := by linarith
            _ = t ^ 1 := (pow_one t).symm
            _ ≤ t ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
            _ ≤ N := hN_big
        linarith
      have h3 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        have := Real.exp_one_lt_d9
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) (by linarith)
      exact h3.trans (Real.exp_le_exp.mpr harg)
    calc δ * Real.sqrt ℓ / 6 = (δ * Real.sqrt ℓ / 2) * (1 / 3) := by ring
      _ ≤ (δ / Real.sqrt (δ ^ 2 + σ2)) * Real.exp (-1 / (8 * N ^ 2 * (δ ^ 2 + σ2))) :=
          mul_le_mul hquot hexp_lb (by norm_num) (by positivity)

open Classical in
private theorem weighted_freq_test {t ℓ : ℝ} {A : Multiset ℕ} {E : Finset ℕ} {w : ℕ → ℝ}
    (ht : 10000 ≤ t)
    (hgap : ∀ S ≤ A, (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 →
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 - Real.exp (-t))
    (hℓ_lb : (10 ^ 10 : ℝ) * t ≤ ℓ)
    (hℓ_ub : ℓ ≤ 2 * Real.exp t)
    (hE_prop : ∀ p ∈ E, 2 ≤ p ∧ 2 * ℓ ≤ (p : ℝ) ∧ (p : ℝ) / ℓ ≤ (A.count p : ℝ))
    (hw_pos : ∀ p ∈ E, 0 < w p)
    (hw_le : ∀ p ∈ E, w p ≤ 1)
    {K : ℝ} (_hK : 0 ≤ K)
    (hwin : ∀ z : ℝ, ℓ / (32 * Real.pi) ≤ z → z ≤ Real.exp t ^ 2 / (2 * Real.pi) →
      (∑ p ∈ E.filter (fun (p : ℕ) => ∃ m : ℤ, |z - (m : ℝ) * (p : ℝ)| ≤ 200 * Real.sqrt (ℓ * t)),
        w p) ≤ K) :
    ∑ p ∈ E, w p ≤ max (8 * ℓ) (2 * K) := by
  classical
  set N : ℝ := Real.exp t
  set W : ℝ := ∑ p ∈ E, w p
  set R : ℝ := 200 * Real.sqrt (ℓ * t)
  by_contra hW_big
  push Not at hW_big
  have hW_gt_8ℓ : 8 * ℓ < W := (le_max_left _ _).trans_lt hW_big
  have hW_gt_2K : 2 * K < W := (le_max_right _ _).trans_lt hW_big
  have hℓ_pos : 0 < ℓ := by linarith
  have hN_pos : 0 < N := Real.exp_pos t
  have hN_big : t ^ 4 ≤ N := exp_ge_linear_sq (by linarith)
  -- Setup r_p, u_p, G, θ_p
  let r : ℕ → ℕ := fun p => Nat.floor ((p : ℝ) / ℓ)
  let u : ℕ → ℝ := fun p => (r p : ℝ) / (p : ℝ)
  have hr_props : ∀ p ∈ E, 2 ≤ r p ∧ r p ≤ A.count p ∧
      1 / (2 * ℓ) ≤ u p ∧ u p ≤ 1 / ℓ := by
    intro p hp
    obtain ⟨hp2, hp2ℓ, hcnt⟩ := hE_prop p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hdiv_ge2 : (2 : ℝ) ≤ (p : ℝ) / ℓ := by rw [le_div_iff₀ hℓ_pos]; linarith
    have hr2 : 2 ≤ r p := Nat.le_floor hdiv_ge2
    have hr_le_div : (r p : ℝ) ≤ (p : ℝ) / ℓ := Nat.floor_le (by positivity)
    have hr_cnt : r p ≤ A.count p := by
      have : (r p : ℝ) ≤ (A.count p : ℝ) := hr_le_div.trans hcnt
      exact_mod_cast this
    have hr_gt : (p : ℝ) / ℓ - 1 < (r p : ℝ) := Nat.sub_one_lt_floor _
    have hr_lb : (p : ℝ) / (2 * ℓ) ≤ (r p : ℝ) := by
      have : (p : ℝ) / (2 * ℓ) ≤ (p : ℝ) / ℓ - 1 := by
        rw [le_sub_iff_add_le]
        have : (p : ℝ) / (2 * ℓ) + 1 ≤ (p : ℝ) / (2 * ℓ) + (p : ℝ) / (2 * ℓ) := by
          have : (1 : ℝ) ≤ (p : ℝ) / (2 * ℓ) := by rw [le_div_iff₀ (by positivity)]; linarith
          linarith
        linarith [show (p : ℝ) / (2 * ℓ) + (p : ℝ) / (2 * ℓ) = (p : ℝ) / ℓ by ring]
      linarith
    have hu_lb : 1 / (2 * ℓ) ≤ u p := by
      dsimp only [u]
      rw [div_le_div_iff₀ (by positivity) hp_pos]
      have : (p : ℝ) ≤ (r p : ℝ) * (2 * ℓ) := by
        rw [div_le_iff₀ (by positivity)] at hr_lb; linarith
      linarith
    have hu_ub : u p ≤ 1 / ℓ := by
      dsimp only [u]
      rw [div_le_div_iff₀ hp_pos hℓ_pos]
      rw [le_div_iff₀ hℓ_pos] at hr_le_div
      linarith
    exact ⟨hr2, hr_cnt, hu_lb, hu_ub⟩
  let G : ℝ := ∑ p ∈ E, w p * u p
  have hG_lb : W / (2 * ℓ) ≤ G := by
    dsimp only [G, W]
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    have hu := (hr_props p hp).2.2.1
    rw [one_div] at hu
    exact mul_le_mul_of_nonneg_left hu (hw_pos p hp).le
  have hG_ub : G ≤ W / ℓ := by
    dsimp only [G, W]
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    have hu := (hr_props p hp).2.2.2
    rw [one_div] at hu
    exact mul_le_mul_of_nonneg_left hu (hw_pos p hp).le
  have hW_pos : 0 < W := by linarith
  have hG_pos : 0 < G := lt_of_lt_of_le (by positivity) hG_lb
  let θ : ℕ → ℝ := fun p => if p ∈ E then 2 * w p / G else 0
  have hθ_bounds : ∀ p : ℕ, 0 ≤ θ p ∧ θ p ≤ 1 / 2 := by
    intro p
    dsimp only [θ]
    split_ifs with hp
    · refine ⟨by have := hw_pos p hp; positivity, ?_⟩
      rw [div_le_iff₀ hG_pos]
      have h1 := hw_le p hp
      have h4 : 4 < G := by
        have h1' : 8 * ℓ / (2 * ℓ) < W / (2 * ℓ) := div_lt_div_of_pos_right hW_gt_8ℓ (by positivity)
        have h2' : 8 * ℓ / (2 * ℓ) = 4 := by field_simp [hℓ_pos.ne']; ring
        linarith
      linarith
    · constructor <;> norm_num
  have hθ_sum_lb : 2 * ℓ ≤ ∑ p ∈ E, θ p := by
    have heq : ∑ p ∈ E, θ p = 2 * W / G := by
      have : ∑ p ∈ E, θ p = ∑ p ∈ E, 2 * w p / G :=
        Finset.sum_congr rfl fun p hp => by simp [θ, hp]
      rw [this, ← Finset.sum_div, ← Finset.mul_sum]
    rw [heq, le_div_iff₀ hG_pos]
    have : G * ℓ ≤ W := by rwa [le_div_iff₀ hℓ_pos] at hG_ub
    linarith
  have hθ_sum_ub : ∑ p ∈ E, θ p ≤ 4 * ℓ := by
    have heq : ∑ p ∈ E, θ p = 2 * W / G := by
      have : ∑ p ∈ E, θ p = ∑ p ∈ E, 2 * w p / G :=
        Finset.sum_congr rfl fun p hp => by simp [θ, hp]
      rw [this, ← Finset.sum_div, ← Finset.mul_sum]
    rw [heq, div_le_iff₀ hG_pos]
    have : W ≤ G * (2 * ℓ) := by rwa [div_le_iff₀ (by positivity)] at hG_lb
    linarith
  -- Mean sum = 1 and variance bounds
  have hmean_sum : ∑ p ∈ E, factorMean (r p) p (θ p) = 1 := by
    have hterm : ∀ p ∈ E, factorMean (r p) p (θ p) = w p * u p / G := by
      intro p hp
      dsimp only [factorMean, θ, u]
      rw [if_pos hp]
      have hp_ne : (p : ℝ) ≠ 0 := by have := (hE_prop p hp).1; positivity
      field_simp [hG_pos.ne', hp_ne]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    exact div_self hG_pos.ne'
  set σ2 : ℝ := ∑ p ∈ E, factorVar (r p) p (θ p)
  have hσ2_lb : 1 / (12 * ℓ) ≤ σ2 := by
    have h1 : ∑ p ∈ E, θ p / (24 * ℓ ^ 2) ≤ σ2 := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hr2, _, hul, huu⟩ := hr_props p hp
      exact (factorVar_bounds (by have := (hE_prop p hp).1; omega) hr2 hℓ_pos
        (hθ_bounds p).1 (hθ_bounds p).2 hul huu).1
    rw [← Finset.sum_div] at h1
    calc 1 / (12 * ℓ) = (2 * ℓ) / (24 * ℓ ^ 2) := by field_simp [hℓ_pos.ne']; ring
      _ ≤ (∑ p ∈ E, θ p) / (24 * ℓ ^ 2) := div_le_div_of_nonneg_right hθ_sum_lb (by positivity)
      _ ≤ σ2 := h1
  have hσ2_ub : σ2 ≤ 2 / ℓ := by
    have h1 : σ2 ≤ ∑ p ∈ E, θ p / (2 * ℓ ^ 2) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hr2, _, hul, huu⟩ := hr_props p hp
      exact (factorVar_bounds (by have := (hE_prop p hp).1; omega) hr2 hℓ_pos
        (hθ_bounds p).1 (hθ_bounds p).2 hul huu).2
    rw [← Finset.sum_div] at h1
    calc σ2 ≤ (∑ p ∈ E, θ p) / (2 * ℓ ^ 2) := h1
      _ ≤ (4 * ℓ) / (2 * ℓ ^ 2) := div_le_div_of_nonneg_right hθ_sum_ub (by positivity)
      _ = 2 / ℓ := by field_simp [hℓ_pos.ne']; ring
  have hσ2_pos : 0 < σ2 := lt_of_lt_of_le (by positivity) hσ2_lb
  -- Characteristic function ψ(s) = e^{-i s} ∏_{p ∈ E} factorChar (r p) p (θ p) s
  let ψ : ℝ → ℂ := fun s =>
    Complex.exp (-(I * (s : ℂ))) * ∏ p ∈ E, factorChar (r p) p (θ p) s
  have hψ_norm_le_one : ∀ s : ℝ, ‖ψ s‖ ≤ 1 := by
    intro s
    dsimp only [ψ]
    rw [norm_mul, show -(I * (s : ℂ)) = ((-s : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod]
    exact Finset.prod_le_one (fun p _ => norm_nonneg _)
      (fun p _ => norm_factorChar_le_one (hθ_bounds p).1 (by linarith [(hθ_bounds p).2]) s)
  -- Gaussian smoothing parameter δ = 1 / (8 N √t)
  let δ : ℝ := 1 / (8 * N * Real.sqrt t)
  have hδ_pos : 0 < δ := by positivity
  let Gδ : ℝ → ℝ := fun x => Real.exp (-(x + 1 / (2 * N)) ^ 2 / (2 * δ ^ 2))
  -- Upper bound on E[Gδ(X - 1)] from the gap hypothesis
  have hGδ_gap : ∀ S ≤ A, Gδ ((S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum - 1) ≤ N ^ (-8 : ℤ) := by
    intro S hSA
    set x : ℝ := (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum
    have hfar : 1 / (2 * N) ≤ |x - 1 + 1 / (2 * N)| := by
      by_cases hx1 : x ≤ 1
      · have hx_le := hgap S hSA hx1
        have hN_inv : Real.exp (-t) = 1 / N := by dsimp only [N]; rw [Real.exp_neg, one_div]
        rw [hN_inv] at hx_le
        have hhalf : 1 / (2 * N) = (1 / N) / 2 := by ring
        have hinv_pos : 0 < 1 / N := by positivity
        rw [abs_of_nonpos (by linarith)]
        linarith
      · push Not at hx1
        rw [abs_of_nonneg (by positivity : 0 ≤ x - 1 + 1 / (2 * N))]
        linarith
    have hsq : (1 / (2 * N)) ^ 2 ≤ (x - 1 + 1 / (2 * N)) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hfar 2
      rwa [sq_abs] at this
    have hexp_le : -((x - 1 + 1 / (2 * N)) ^ 2) / (2 * δ ^ 2) ≤ -8 * t := by
      have hcalc : -((1 / (2 * N)) ^ 2) / (2 * δ ^ 2) = -8 * t := by
        dsimp only [δ]
        have hN_ne : N ≠ 0 := hN_pos.ne'
        have ht_nn : 0 ≤ t := by linarith
        have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        field_simp [hN_ne, hst_ne]
        rw [Real.sq_sqrt ht_nn]
        ring
      have hdiv : -((x - 1 + 1 / (2 * N)) ^ 2) / (2 * δ ^ 2) ≤
          -((1 / (2 * N)) ^ 2) / (2 * δ ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hN8 : Real.exp (-8 * t) = N ^ (-8 : ℤ) := by
      dsimp only [N]
      rw [zpow_neg, zpow_ofNat, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      ring
    dsimp only [Gδ]
    rw [← hN8]
    exact Real.exp_le_exp.mpr hexp_le
  -- Express E[Gδ(X - 1)] as the Gaussian Fourier integral of ψ
  let L : List ℕ := E.toList
  have hL_nd : L.Nodup := Finset.nodup_toList E
  have hLHS_ub :
      (evalExp r θ (fun x => (Gδ x : ℂ)) L (-1)).re ≤ N ^ (-8 : ℤ) := by
    have h := evalExp_real_le r θ Gδ (N ^ (-8 : ℤ)) A
      (fun p => ⟨(hθ_bounds p).1, by linarith [(hθ_bounds p).2]⟩)
      hGδ_gap L 0 hL_nd
      (fun p hp => ⟨by simp, (hr_props p (Finset.mem_toList.mp hp)).2.1⟩)
      (Multiset.zero_le A)
    simpa using h
  let K : ℝ → ℂ := fun s =>
    ((δ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
      Complex.exp (I * ((1 / (2 * N) : ℝ) : ℂ) * (s : ℂ)) *
      Complex.exp (-(((δ ^ 2 / 2 : ℝ) : ℂ)) * (s : ℂ) ^ 2)
  have hK_norm : ∀ s : ℝ, ‖K s‖ = (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 / 2) * s ^ 2) := by
    intro s
    dsimp only [K]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      show I * ((1 / (2 * N) : ℝ) : ℂ) * (s : ℂ) = ((1 / (2 * N) * s : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      show -((δ ^ 2 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 = ((-(δ ^ 2 / 2) * s ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal]
  have hK_int : ∀ x : ℝ, Integrable (fun s : ℝ => K s * Complex.exp (I * (x : ℂ) * (s : ℂ))) := by
    intro x
    have hdom : Integrable (fun s : ℝ =>
        (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 / 2) * s ^ 2)) :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < δ ^ 2 / 2)).const_mul _
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun s => ?_)
    · have hcK : Continuous K := by
        dsimp only [K]
        refine (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2)))
      exact (hcK.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · rw [norm_mul, hK_norm,
        show I * (x : ℂ) * (s : ℂ) = ((x * s : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hGδ_eq_int : ∀ x : ℝ, (Gδ x : ℂ) = ∫ s : ℝ, K s * Complex.exp (I * (x : ℂ) * (s : ℂ)) := by
    intro x
    have hkern := gaussian_kernel_integral hδ_pos (x + 1 / (2 * N))
    have hrew : (fun s : ℝ => K s * Complex.exp (I * (x : ℂ) * (s : ℂ))) =
        fun s : ℝ => ((δ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          (Complex.exp (I * ((x + 1 / (2 * N) : ℝ) : ℂ) * (s : ℂ)) *
            Complex.exp (-(((δ ^ 2 / 2 : ℝ) : ℂ)) * (s : ℂ) ^ 2)) := by
      ext s
      dsimp only [K]
      have he : Complex.exp (I * ((1 / (2 * N) : ℝ) : ℂ) * (s : ℂ)) *
          Complex.exp (I * (x : ℂ) * (s : ℂ)) =
          Complex.exp (I * ((x + 1 / (2 * N) : ℝ) : ℂ) * (s : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc _ = ((δ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
            ((Complex.exp (I * ((1 / (2 * N) : ℝ) : ℂ) * (s : ℂ)) *
              Complex.exp (I * (x : ℂ) * (s : ℂ))) *
            Complex.exp (-(((δ ^ 2 / 2 : ℝ) : ℂ)) * (s : ℂ) ^ 2)) := by ring
        _ = _ := by rw [he]
    rw [hrew, MeasureTheory.integral_const_mul, hkern]
  have hLHS_int : evalExp r θ (fun x => (Gδ x : ℂ)) L (-1) = ∫ s : ℝ, K s * ψ s := by
    have hf_eq : (fun x : ℝ => (Gδ x : ℂ)) =
        fun x : ℝ => ∫ s : ℝ, K s * Complex.exp (I * (x : ℂ) * (s : ℂ)) := funext hGδ_eq_int
    rw [hf_eq, evalExp_integral r θ K hK_int L (-1)]
    congr 1
    ext s
    rw [evalExp_cexp]
    congr 1
    dsimp only [ψ, L]
    have hprod : (E.toList.map fun p => factorChar (r p) p (θ p) s).prod =
        ∏ p ∈ E, factorChar (r p) p (θ p) s := by
      change (E.toList.map fun p => factorChar (r p) p (θ p) s).prod =
        (E.val.map fun p => factorChar (r p) p (θ p) s).prod
      rw [← Finset.coe_toList E, Multiset.map_coe, Multiset.prod_coe]
    rw [hprod]
    congr 1
    congr 1
    push_cast
    ring
  -- Gaussian main term M_int = ∫ K(s) * exp(-σ2 * s^2 / 2) ds
  let Main : ℝ := δ / Real.sqrt (δ ^ 2 + σ2) * Real.exp (-1 / (8 * N ^ 2 * (δ ^ 2 + σ2)))
  have hMain_both := main_term_bound (δ := δ) ht hℓ_pos hℓ_ub hσ2_lb hσ2_ub rfl
  have hMain_val :
      ∫ s : ℝ, K s * Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ)) = (Main : ℂ) := hMain_both.1
  have hMain_lb : δ * Real.sqrt ℓ / 6 ≤ Main := hMain_both.2
  -- Error bound: bound ‖∫ K(s) * (ψ s - exp(-σ2 * s^2 / 2)) ds‖ over all s ∈ ℝ
  have hsmall_freq : ∀ s : ℝ, |s| ≤ ℓ / 16 →
      ‖ψ s - Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))‖ ≤
        (2 * σ2 / (3 * ℓ)) * |s| ^ 3 * Real.exp (-(σ2 / 4) * s ^ 2) :=
    fun s hs => small_freq_bound hℓ_pos (fun p hp => by have := (hE_prop p hp).1; omega)
      (fun p hp => ⟨(hr_props p hp).1, (hr_props p hp).2.2.1, (hr_props p hp).2.2.2⟩)
      (fun p _ => hθ_bounds p) hmean_sum rfl hs
  have hmed_freq : ∀ s : ℝ, ℓ / 16 < |s| → |s| ≤ N ^ 2 → ‖ψ s‖ ≤ N ^ (-6 : ℤ) :=
    fun s hs_lb hs_ub => med_freq_bound ht hℓ_lb (fun p hp => by have := (hE_prop p hp).1; omega)
      (fun p hp => ⟨(hr_props p hp).1, (hr_props p hp).2.2.1⟩)
      (fun p _ => hθ_bounds p) (fun p hp => by simp [θ, hp])
      hG_pos hG_ub rfl hW_gt_2K hwin hs_lb hs_ub
  -- Pointwise integrable upper bound on ‖K s * (ψ s - exp(-σ2 * s^2 / 2))‖ over all s ∈ ℝ
  have hdiff_pt : ∀ s : ℝ,
      ‖K s * (ψ s - Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ)))‖ ≤
        ((δ / Real.sqrt (2 * Real.pi)) * (2 * σ2 / (3 * ℓ)) * |s| ^ 3 *
          Real.exp (-(σ2 / 4) * s ^ 2)) +
        (if |s| ≤ N ^ 2 then (δ / Real.sqrt (2 * Real.pi)) * N ^ (-6 : ℤ) else 0) +
        (2 * (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 * N ^ 4 / 4)) *
          Real.exp (-(δ ^ 2 / 4) * s ^ 2)) +
        ((δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(σ2 * (ℓ / 16) ^ 2 / 2)) *
          Real.exp (-(δ ^ 2 / 2) * s ^ 2)) := by
    intro s
    have hT1_nn : 0 ≤ (δ / Real.sqrt (2 * Real.pi)) * (2 * σ2 / (3 * ℓ)) * |s| ^ 3 *
        Real.exp (-(σ2 / 4) * s ^ 2) := by positivity
    have hT2_nn : 0 ≤ (if |s| ≤ N ^ 2 then (δ / Real.sqrt (2 * Real.pi)) * N ^ (-6 : ℤ) else 0) := by
      split_ifs <;> positivity
    have hT3_nn : 0 ≤ 2 * (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 * N ^ 4 / 4)) *
        Real.exp (-(δ ^ 2 / 4) * s ^ 2) := by positivity
    have hT4_nn : 0 ≤ (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(σ2 * (ℓ / 16) ^ 2 / 2)) *
        Real.exp (-(δ ^ 2 / 2) * s ^ 2) := by positivity
    rw [norm_mul, hK_norm]
    by_cases hs1 : |s| ≤ ℓ / 16
    · have h1 := hsmall_freq s hs1
      have hexp1 : Real.exp (-(δ ^ 2 / 2) * s ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg s))
      have hle : (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 / 2) * s ^ 2) *
          ‖ψ s - Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))‖ ≤
          (δ / Real.sqrt (2 * Real.pi)) * (2 * σ2 / (3 * ℓ)) * |s| ^ 3 *
            Real.exp (-(σ2 / 4) * s ^ 2) := by
        calc _ ≤ (δ / Real.sqrt (2 * Real.pi)) * 1 *
              ((2 * σ2 / (3 * ℓ)) * |s| ^ 3 * Real.exp (-(σ2 / 4) * s ^ 2)) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (by positivity)) h1
                (norm_nonneg _) (by positivity)
          _ = _ := by ring
      linarith
    · push Not at hs1
      by_cases hs2 : |s| ≤ N ^ 2
      · have hψ_le := hmed_freq s hs1 hs2
        have hgauss_le : ‖Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))‖ ≤
            Real.exp (-(σ2 * (ℓ / 16) ^ 2 / 2)) := by
          rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
          have hs2_ge : (ℓ / 16) ^ 2 ≤ s ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hs1.le 2
            rwa [sq_abs] at this
          have hmul : σ2 * (ℓ / 16) ^ 2 ≤ σ2 * s ^ 2 :=
            mul_le_mul_of_nonneg_left hs2_ge hσ2_pos.le
          exact Real.exp_le_exp.mpr (by linarith)
        have htri : ‖ψ s - Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))‖ ≤
            N ^ (-6 : ℤ) + Real.exp (-(σ2 * (ℓ / 16) ^ 2 / 2)) := by
          calc ‖ψ s - Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))‖
              ≤ ‖ψ s‖ + ‖Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))‖ := norm_sub_le _ _
            _ ≤ N ^ (-6 : ℤ) + Real.exp (-(σ2 * (ℓ / 16) ^ 2 / 2)) := add_le_add hψ_le hgauss_le
        have hexp1 : Real.exp (-(δ ^ 2 / 2) * s ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg s))
        have hle : (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 / 2) * s ^ 2) *
            ‖ψ s - Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))‖ ≤
            (δ / Real.sqrt (2 * Real.pi)) * N ^ (-6 : ℤ) +
            (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(σ2 * (ℓ / 16) ^ 2 / 2)) *
              Real.exp (-(δ ^ 2 / 2) * s ^ 2) := by
          have hA : (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 / 2) * s ^ 2) *
              N ^ (-6 : ℤ) ≤ (δ / Real.sqrt (2 * Real.pi)) * N ^ (-6 : ℤ) := by
            have h1 := mul_le_mul_of_nonneg_left hexp1 (by positivity : (0 : ℝ) ≤ δ / Real.sqrt (2 * Real.pi))
            have h2 := mul_le_mul_of_nonneg_right h1 (zpow_nonneg hN_pos.le (-6 : ℤ))
            simpa only [mul_one] using h2
          have hB : (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 / 2) * s ^ 2) *
              ‖ψ s - Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))‖ ≤
              (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 / 2) * s ^ 2) *
                (N ^ (-6 : ℤ) + Real.exp (-(σ2 * (ℓ / 16) ^ 2 / 2))) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
          linarith
        rw [if_pos hs2]
        linarith
      · push Not at hs2
        have htri : ‖ψ s - Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))‖ ≤ 2 := by
          have hg1 : ‖Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))‖ ≤ 1 := by
            rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
            have : 0 ≤ σ2 * s ^ 2 / 2 := by positivity
            linarith
          calc ‖ψ s - Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))‖
              ≤ ‖ψ s‖ + ‖Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (hψ_norm_le_one s) hg1
            _ = 2 := by norm_num
        have hs2_ge : N ^ 4 ≤ s ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hs2.le 2
          rw [sq_abs] at this
          linarith [show (N ^ 2) ^ 2 = N ^ 4 by ring]
        have hexp_split : Real.exp (-(δ ^ 2 / 2) * s ^ 2) ≤
            Real.exp (-(δ ^ 2 * N ^ 4 / 4)) * Real.exp (-(δ ^ 2 / 4) * s ^ 2) := by
          rw [← Real.exp_add]
          have hmul : δ ^ 2 * N ^ 4 ≤ δ ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_left hs2_ge (sq_nonneg δ)
          exact Real.exp_le_exp.mpr (by linarith)
        have hle : (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 / 2) * s ^ 2) *
            ‖ψ s - Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))‖ ≤
            2 * (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 * N ^ 4 / 4)) *
              Real.exp (-(δ ^ 2 / 4) * s ^ 2) := by
          calc _ ≤ (δ / Real.sqrt (2 * Real.pi)) *
                (Real.exp (-(δ ^ 2 * N ^ 4 / 4)) * Real.exp (-(δ ^ 2 / 4) * s ^ 2)) * 2 := by
                apply mul_le_mul (mul_le_mul_of_nonneg_left hexp_split (by positivity)) htri
                  (norm_nonneg _) (by positivity)
            _ = _ := by ring
        linarith
  -- Integrate each of the 4 error terms via helper lemma
  have hErr := err_integrals_bound (δ := δ) ht hℓ_lb hσ2_lb rfl
  have hI1_int : Integrable (fun s : ℝ =>
      (δ / Real.sqrt (2 * Real.pi)) * (2 * σ2 / (3 * ℓ)) * |s| ^ 3 *
        Real.exp (-(σ2 / 4) * s ^ 2)) := hErr.1
  have hI2_int : Integrable (fun s : ℝ =>
      if |s| ≤ N ^ 2 then (δ / Real.sqrt (2 * Real.pi)) * N ^ (-6 : ℤ) else 0) := hErr.2.1
  have hI3_int : Integrable (fun s : ℝ =>
      2 * (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 * N ^ 4 / 4)) *
        Real.exp (-(δ ^ 2 / 4) * s ^ 2)) := hErr.2.2.1
  have hI4_int : Integrable (fun s : ℝ =>
      (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(σ2 * (ℓ / 16) ^ 2 / 2)) *
        Real.exp (-(δ ^ 2 / 2) * s ^ 2)) := hErr.2.2.2.1
  have hE1_val :
      ∫ s : ℝ, (δ / Real.sqrt (2 * Real.pi)) * (2 * σ2 / (3 * ℓ)) * |s| ^ 3 *
        Real.exp (-(σ2 / 4) * s ^ 2) ≤ 2000 * δ := hErr.2.2.2.2.1
  have hE2_val :
      ∫ s : ℝ, (if |s| ≤ N ^ 2 then (δ / Real.sqrt (2 * Real.pi)) * N ^ (-6 : ℤ) else 0) ≤
        δ * N ^ (-4 : ℤ) := hErr.2.2.2.2.2.1
  have hE3_val :
      ∫ s : ℝ, 2 * (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 * N ^ 4 / 4)) *
        Real.exp (-(δ ^ 2 / 4) * s ^ 2) ≤ 4 * N ^ (-10 : ℤ) := hErr.2.2.2.2.2.2.1
  have hE4_val :
      ∫ s : ℝ, (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(σ2 * (ℓ / 16) ^ 2 / 2)) *
        Real.exp (-(δ ^ 2 / 2) * s ^ 2) ≤ N ^ (-10 : ℤ) := hErr.2.2.2.2.2.2.2
  -- Integrability of K * ψ and K * exp(-σ2 * s^2 / 2)
  have hKψ_int : Integrable (fun s : ℝ => K s * ψ s) := by
    have hdom : Integrable (fun s : ℝ =>
        (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 / 2) * s ^ 2)) :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < δ ^ 2 / 2)).const_mul _
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun s => ?_)
    · have hcK : Continuous K := by
        dsimp only [K]
        refine (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2)))
      have hcψ : Continuous ψ := by
        dsimp only [ψ]
        refine (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal).neg).mul
          (continuous_finsetProd _ fun p _ => ?_)
        unfold factorChar dirAvg
        refine continuous_const.add (continuous_const.mul (continuous_const.mul ?_))
        refine continuous_finsetSum _ fun j _ => ?_
        exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      exact (hcK.mul hcψ).aestronglyMeasurable
    · rw [norm_mul, hK_norm]
      have h1 := hψ_norm_le_one s
      have h2 : (0 : ℝ) ≤ (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 / 2) * s ^ 2) := by positivity
      calc ((δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 / 2) * s ^ 2)) * ‖ψ s‖
          ≤ ((δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 / 2) * s ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left h1 h2
        _ = _ := mul_one _
  have hKg_int : Integrable (fun s : ℝ => K s * Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))) := by
    have hdom : Integrable (fun s : ℝ =>
        (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 / 2) * s ^ 2)) :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < δ ^ 2 / 2)).const_mul _
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun s => ?_)
    · have hcK : Continuous K := by
        dsimp only [K]
        refine (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2)))
      have hcg : Continuous (fun s : ℝ => Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_pow 2)).div_const 2)).neg)
      exact (hcK.mul hcg).aestronglyMeasurable
    · rw [norm_mul, hK_norm, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hg1 : Real.exp (-(σ2 * s ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have h2 : (0 : ℝ) ≤ (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 / 2) * s ^ 2) := by positivity
      calc ((δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 / 2) * s ^ 2)) *
              Real.exp (-(σ2 * s ^ 2 / 2))
          ≤ ((δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 / 2) * s ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left hg1 h2
        _ = _ := mul_one _
  -- Combine integral difference bound to reach contradiction
  have hdiff_int_bound :
      ‖(∫ s : ℝ, K s * ψ s) - (∫ s : ℝ, K s * Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ)))‖ ≤
        2000 * δ + δ * N ^ (-4 : ℤ) + 4 * N ^ (-10 : ℤ) + N ^ (-10 : ℤ) := by
    rw [← MeasureTheory.integral_sub hKψ_int hKg_int]
    have hsub_eq : (fun s : ℝ => K s * ψ s - K s * Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))) =
        fun s : ℝ => K s * (ψ s - Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))) := by ext s; ring
    rw [hsub_eq]
    have hI12_int : Integrable (fun s : ℝ =>
        (δ / Real.sqrt (2 * Real.pi)) * (2 * σ2 / (3 * ℓ)) * |s| ^ 3 *
          Real.exp (-(σ2 / 4) * s ^ 2) +
        (if |s| ≤ N ^ 2 then (δ / Real.sqrt (2 * Real.pi)) * N ^ (-6 : ℤ) else 0)) :=
      hI1_int.add hI2_int
    have hI123_int : Integrable (fun s : ℝ =>
        ((δ / Real.sqrt (2 * Real.pi)) * (2 * σ2 / (3 * ℓ)) * |s| ^ 3 *
          Real.exp (-(σ2 / 4) * s ^ 2) +
        (if |s| ≤ N ^ 2 then (δ / Real.sqrt (2 * Real.pi)) * N ^ (-6 : ℤ) else 0)) +
        2 * (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 * N ^ 4 / 4)) *
          Real.exp (-(δ ^ 2 / 4) * s ^ 2)) :=
      hI12_int.add hI3_int
    have hdom_int : Integrable (fun s : ℝ =>
        (((δ / Real.sqrt (2 * Real.pi)) * (2 * σ2 / (3 * ℓ)) * |s| ^ 3 *
          Real.exp (-(σ2 / 4) * s ^ 2) +
        (if |s| ≤ N ^ 2 then (δ / Real.sqrt (2 * Real.pi)) * N ^ (-6 : ℤ) else 0)) +
        2 * (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 * N ^ 4 / 4)) *
          Real.exp (-(δ ^ 2 / 4) * s ^ 2)) +
        (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(σ2 * (ℓ / 16) ^ 2 / 2)) *
          Real.exp (-(δ ^ 2 / 2) * s ^ 2)) :=
      hI123_int.add hI4_int
    have h1 : ‖∫ s : ℝ, K s * (ψ s - Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ)))‖ ≤
        ∫ s : ℝ, ‖K s * (ψ s - Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ)))‖ :=
      MeasureTheory.norm_integral_le_integral_norm _
    have h2 : ∫ s : ℝ, ‖K s * (ψ s - Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ)))‖ ≤
        ∫ s : ℝ, (((δ / Real.sqrt (2 * Real.pi)) * (2 * σ2 / (3 * ℓ)) * |s| ^ 3 *
            Real.exp (-(σ2 / 4) * s ^ 2)) +
          (if |s| ≤ N ^ 2 then (δ / Real.sqrt (2 * Real.pi)) * N ^ (-6 : ℤ) else 0) +
          (2 * (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(δ ^ 2 * N ^ 4 / 4)) *
            Real.exp (-(δ ^ 2 / 4) * s ^ 2)) +
          ((δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(σ2 * (ℓ / 16) ^ 2 / 2)) *
            Real.exp (-(δ ^ 2 / 2) * s ^ 2))) :=
      MeasureTheory.integral_mono ((hKψ_int.sub hKg_int).congr (Filter.Eventually.of_forall
        fun s => by simp only [Pi.sub_apply]; ring)).norm hdom_int hdiff_pt
    rw [MeasureTheory.integral_add hI123_int hI4_int,
      MeasureTheory.integral_add hI12_int hI3_int,
      MeasureTheory.integral_add hI1_int hI2_int] at h2
    linarith
  have hMain_minus_LHS : Main - N ^ (-8 : ℤ) ≤
      ‖(∫ s : ℝ, K s * ψ s) - (∫ s : ℝ, K s * Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ)))‖ := by
    have hre_diff :
        Main - (evalExp r θ (fun x => (Gδ x : ℂ)) L (-1)).re =
          ((∫ s : ℝ, K s * Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))) - (∫ s : ℝ, K s * ψ s)).re := by
      rw [hLHS_int, hMain_val, Complex.sub_re, Complex.ofReal_re]
    have hre_le := Complex.re_le_norm
      ((∫ s : ℝ, K s * Complex.exp (-(σ2 * s ^ 2 / 2 : ℝ))) - (∫ s : ℝ, K s * ψ s))
    rw [norm_sub_rev] at hre_le
    linarith
  -- Numeric contradiction: Main ≥ δ √ℓ / 6 beats all error terms + N⁻⁸
  have hsqrt_ℓ_ge : 100000 ≤ Real.sqrt ℓ := by
    have : (100000 : ℝ) ^ 2 ≤ ℓ := by linarith
    calc (100000 : ℝ) = Real.sqrt (100000 ^ 2) := by norm_num
      _ ≤ Real.sqrt ℓ := Real.sqrt_le_sqrt this
  have hN_ge_100 : (100 : ℝ) ≤ N := by
    have ht1 : (1 : ℝ) ≤ t := by linarith
    have ht4 : (100 : ℝ) ≤ t ^ 4 := by
      calc (100 : ℝ) ≤ t := by linarith
        _ = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ 4 := pow_le_pow_right₀ ht1 (by norm_num)
    linarith
  have hN4_le : N ^ (-4 : ℤ) ≤ 1 := by
    rw [zpow_neg, zpow_ofNat]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hN8_le_δ : N ^ (-8 : ℤ) ≤ δ := by
    dsimp only [δ]
    rw [zpow_neg, zpow_ofNat, one_div]
    apply inv_anti₀ (by positivity)
    have hst : Real.sqrt t ≤ t := by
      have ht2 : t ≤ t ^ 2 := by
        calc t = t ^ 1 := (pow_one t).symm
          _ ≤ t ^ 2 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc Real.sqrt t ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt ht2
        _ = t := Real.sqrt_sq (by linarith)
    have hN7 : 8 * t ≤ N ^ 7 := by
      have hN1 : (1 : ℝ) ≤ N := by linarith
      have h8t : 8 * t ≤ t ^ 4 := by
        have h1 : (8 : ℝ) ≤ t ^ 3 := by
          calc (8 : ℝ) ≤ t := by linarith
            _ = t ^ 1 := (pow_one t).symm
            _ ≤ t ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ t)
        linarith [show t ^ 3 * t = t ^ 4 by ring]
      have hN_pow : N ≤ N ^ 7 := by
        calc N = N ^ 1 := (pow_one N).symm
          _ ≤ N ^ 7 := pow_le_pow_right₀ hN1 (by norm_num)
      linarith
    have hmul1 : 8 * N * Real.sqrt t ≤ 8 * N * t := mul_le_mul_of_nonneg_left hst (by positivity)
    have hmul2 : 8 * N * t ≤ N ^ 8 := by
      calc 8 * N * t = N * (8 * t) := by ring
        _ ≤ N * N ^ 7 := mul_le_mul_of_nonneg_left hN7 hN_pos.le
        _ = N ^ 8 := by ring
    exact hmul1.trans hmul2
  have hN10_le_δ : N ^ (-10 : ℤ) ≤ δ := by
    have h1 : N ^ (-10 : ℤ) ≤ N ^ (-8 : ℤ) := by
      rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    exact h1.trans hN8_le_δ
  have hMain_big : 100000 * δ / 6 ≤ Main := by
    have hmul : 100000 * δ ≤ Real.sqrt ℓ * δ := mul_le_mul_of_nonneg_right hsqrt_ℓ_ge hδ_pos.le
    linarith [hMain_lb]
  have hδN4 : δ * N ^ (-4 : ℤ) ≤ δ := by
    simpa using mul_le_mul_of_nonneg_left hN4_le hδ_pos.le
  linarith [hMain_big, hMain_minus_LHS, hdiff_int_bound, hδN4, hN8_le_δ, hN10_le_δ, hδ_pos]

/- ### Part 6: Window divisor bounds and assembly of `H1` -/

private lemma card_int_window_le {z R : ℝ} (hR : 1 ≤ R) :
    ((Finset.Icc (Int.ceil (z - R)) (Int.floor (z + R))).card : ℝ) ≤ 3 * R := by
  by_cases hle : Int.ceil (z - R) ≤ Int.floor (z + R)
  · rw [Int.card_Icc]
    have hcast : ((Int.floor (z + R) + 1 - Int.ceil (z - R)).toNat : ℝ) =
        ((Int.floor (z + R) + 1 - Int.ceil (z - R) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [hcast]
    push_cast
    have h1 : (Int.floor (z + R) : ℝ) ≤ z + R := Int.floor_le _
    have h2 : z - R ≤ (Int.ceil (z - R) : ℝ) := Int.le_ceil _
    linarith
  · push Not at hle
    have : Finset.Icc (Int.ceil (z - R)) (Int.floor (z + R)) = ∅ :=
      Finset.Icc_eq_empty (by omega)
    rw [this, Finset.card_empty, Nat.cast_zero]
    linarith

private lemma sum_log_prime_divisors_le {q : ℕ} (hq : 0 < q) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ P.filter (fun p => p ∣ q), Real.log (p : ℝ) ≤ Real.log (q : ℝ) := by
  let S := P.filter (fun p => p ∣ q)
  have hsub : S ⊆ q.primeFactors := by
    intro p hp
    obtain ⟨hpP, hdvd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hP p hpP, hdvd, hq.ne'⟩
  have hdvd : (∏ p ∈ S, p) ∣ q :=
    (Finset.prod_dvd_prod_of_subset S q.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd q)
  have hpos : ∀ p ∈ S, (0 : ℝ) < (p : ℝ) := fun p hp => by
    exact_mod_cast (hP p (Finset.mem_filter.mp hp).1).pos
  rw [← Real.log_prod (fun p hp => (hpos p hp).ne')]
  apply Real.log_le_log (Finset.prod_pos hpos)
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd hq hdvd

private lemma card_large_prime_divisors_le {q : ℕ} {M : ℝ} (hq : 0 < q) (hM : 1 < M)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ M ≤ (p : ℝ)) :
    ((P.filter (fun p => p ∣ q)).card : ℝ) * Real.log M ≤ Real.log (q : ℝ) := by
  have hsum := sum_log_prime_divisors_le hq P (fun p hp => (hP p hp).1)
  have hlb : ((P.filter (fun p => p ∣ q)).card : ℝ) * Real.log M ≤
      ∑ p ∈ P.filter (fun p => p ∣ q), Real.log (p : ℝ) := by
    calc ((P.filter (fun p => p ∣ q)).card : ℝ) * Real.log M
        = ∑ _p ∈ P.filter (fun p => p ∣ q), Real.log M := by simp
      _ ≤ ∑ p ∈ P.filter (fun p => p ∣ q), Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact Real.log_le_log (by linarith) (hP p (Finset.mem_filter.mp hp).1).2
  exact hlb.trans hsum

private lemma multiset_mass_eq_finset_sum (A : Multiset ℕ) :
    (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum =
      ∑ p ∈ A.toFinset, (A.count p : ℝ) / (p : ℝ) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have hterm : ∀ p ∈ s.toFinset,
          ((a ::ₘ s).count p : ℝ) / (p : ℝ) =
            (s.count p : ℝ) / (p : ℝ) + if p = a then (a : ℝ)⁻¹ else 0 := by
        intro p _
        by_cases hpa : p = a
        · subst hpa
          rw [Multiset.count_cons_self, if_pos rfl]
          push_cast
          rw [add_div, one_div]
        · rw [Multiset.count_cons_of_ne hpa, if_neg hpa, add_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' s.toFinset a,
        if_pos ha]
      ring
    · rw [Finset.sum_insert ha]
      have ha_cnt : s.count a = 0 := Multiset.count_eq_zero.mpr (by simpa using ha)
      rw [Multiset.count_cons_self, ha_cnt, zero_add, Nat.cast_one, one_div]
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpa : p ≠ a := fun h => ha (h ▸ hp)
      rw [Multiset.count_cons_of_ne hpa]

private lemma h1_partA {t : ℝ} {A : Multiset ℕ}
    (ht10k : 10000 ≤ t)
    (hlogt_ge : 2 * (10 ^ 10 : ℝ) ≤ Real.log t)
    (hA : ∀ p ∈ A, Nat.Prime p ∧ max t (t * Real.log t) < (p : ℝ) ∧ (p : ℝ) < Real.exp t ∧
      Real.log (p : ℝ) < (A.count p : ℝ) ∧ A.count p < p ∧
      t * (A.count p : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ))
    (hgap : ∀ S ≤ A, (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 →
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 - Real.exp (-t)) :
    let B : ℝ := 10 ^ 10
    let L : ℝ := B * t
    ∑ p ∈ A.toFinset.filter (fun p => 1 / L ≤ (A.count p : ℝ) / (p : ℝ)),
      (A.count p : ℝ) / (p : ℝ) ≤ (8 * B + 2400 * Real.sqrt B) * t := by
  classical
  intro B L
  have ht : 0 < t := by linarith
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  set N : ℝ := Real.exp t
  have hL_pos : 0 < L := by positivity
  have hN_big : t ^ 4 ≤ N := exp_ge_linear_sq (by linarith)
  have h2L_le_N : 2 * L ≤ N := by
    dsimp only [L, B]
    have : 2 * (10 ^ 10 : ℝ) * t ≤ t ^ 4 := by
      have h1 : (2 * 10 ^ 10 : ℝ) ≤ t ^ 3 := by
        have ha : (2 * 10 ^ 10 : ℝ) ≤ (10000 : ℝ) ^ 3 := by norm_num
        have hb : (10000 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht10k 3
        linarith
      have h2 : t ^ 4 = t ^ 3 * t := by ring
      nlinarith
    linarith
  let P_big : Finset ℕ := A.toFinset.filter fun p => 1 / L ≤ (A.count p : ℝ) / (p : ℝ)
  let w : ℕ → ℝ := fun p => (A.count p : ℝ) / (p : ℝ)
  have hE_prop : ∀ p ∈ P_big, 2 ≤ p ∧ 2 * L ≤ (p : ℝ) ∧ (p : ℝ) / L ≤ (A.count p : ℝ) := by
    intro p hp
    obtain ⟨hp_all, hm_ge⟩ := Finset.mem_filter.mp hp
    have hpA := hA p (Multiset.mem_toFinset.mp hp_all)
    have h2L : 2 * L ≤ (p : ℝ) := by
      have h1 : t * Real.log t < (p : ℝ) := (le_max_right t (t * Real.log t)).trans_lt hpA.2.1
      have h2 : 2 * L ≤ t * Real.log t := by
        dsimp only [L, B]; nlinarith
      linarith
    have hcnt : (p : ℝ) / L ≤ (A.count p : ℝ) := by
      rw [div_le_iff₀ hL_pos]
      rw [div_le_div_iff₀ hL_pos (by exact_mod_cast hpA.1.pos)] at hm_ge
      linarith
    exact ⟨hpA.1.two_le, h2L, hcnt⟩
  have hw_pos : ∀ p ∈ P_big, 0 < w p := fun p hp =>
    lt_of_lt_of_le (by positivity) (Finset.mem_filter.mp hp).2
  have hw_le : ∀ p ∈ P_big, w p ≤ 1 := by
    intro p hp
    have hpA := hA p (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
    dsimp only [w]
    rw [div_le_one (by exact_mod_cast hpA.1.pos)]
    exact_mod_cast hpA.2.2.2.2.1.le
  have hwin : ∀ z : ℝ, L / (32 * Real.pi) ≤ z → z ≤ N ^ 2 / (2 * Real.pi) →
      ∑ p ∈ P_big.filter (fun (p : ℕ) => ∃ m : ℤ, |z - (m : ℝ) * (p : ℝ)| ≤ 200 * Real.sqrt (L * t)),
        w p ≤ 1200 * Real.sqrt B * t := by
    intro z hz_lb hz_ub
    set R := 200 * Real.sqrt (L * t)
    have hR_eq : R = 200 * Real.sqrt B * t := by
      dsimp only [R, L]
      rw [show B * t * t = B * t ^ 2 by ring, Real.sqrt_mul hB_pos.le, Real.sqrt_sq ht.le]
      ring
    have hR_le_half : R ≤ L / (64 * Real.pi) := by
      rw [hR_eq]
      dsimp only [L]
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hBsq : Real.sqrt B = 10 ^ 5 := by dsimp only [B]; norm_num
      rw [hBsq]
      rw [le_div_iff₀ (by positivity)]
      dsimp only [B]
      nlinarith
    have hz_sub_pos : 1 ≤ z - R := by
      have h1 : L / (64 * Real.pi) ≤ z - R := by
        linarith [show L / (32 * Real.pi) = 2 * (L / (64 * Real.pi)) by ring]
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have h2 : (1 : ℝ) ≤ L / (64 * Real.pi) := by
        rw [le_div_iff₀ (by positivity)]
        dsimp only [L, B]
        nlinarith
      linarith
    have hz_add_le : z + R ≤ N ^ 2 := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h1 : N ^ 2 / (2 * Real.pi) ≤ N ^ 2 / 6 := by
        apply div_le_div_of_nonneg_left (sq_nonneg N) (by norm_num) (by linarith)
      have h2 : R ≤ L := by
        have : L / (64 * Real.pi) ≤ L := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [Real.pi_gt_three]
        linarith
      have hN2 : (1 : ℝ) ≤ N := by
        have ha : (1 : ℝ) ≤ t ^ 2 := by nlinarith
        have hb : (1 : ℝ) ≤ t ^ 4 := by nlinarith [sq_nonneg t]
        linarith
      nlinarith
    let Qset : Finset ℤ := Finset.Icc (Int.ceil (z - R)) (Int.floor (z + R))
    let Pwin : Finset ℕ := P_big.filter fun (p : ℕ) => ∃ m : ℤ, |z - (m : ℝ) * (p : ℝ)| ≤ R
    have hcover : ∀ p ∈ Pwin, ∃ q ∈ Qset, 0 < q ∧ p ∣ q.toNat := by
      intro p hp
      obtain ⟨hp_big, m, hm⟩ := Finset.mem_filter.mp hp
      have hq_lo : z - R ≤ (m : ℝ) * (p : ℝ) := by linarith [(abs_le.mp hm).2]
      have hq_hi : (m : ℝ) * (p : ℝ) ≤ z + R := by linarith [(abs_le.mp hm).1]
      let q : ℤ := m * (p : ℤ)
      have hqR : (q : ℝ) = (m : ℝ) * (p : ℝ) := by dsimp only [q]; push_cast; rfl
      have hq_mem : q ∈ Qset := by
        rw [Finset.mem_Icc]
        exact ⟨Int.ceil_le.mpr (hqR ▸ hq_lo), Int.le_floor.mpr (hqR ▸ hq_hi)⟩
      have hq_pos : 0 < q := by
        have : (1 : ℝ) ≤ (q : ℝ) := by linarith
        have : (1 : ℤ) ≤ q := by exact_mod_cast this
        omega
      have hdvd : p ∣ q.toNat := by
        have hm_nn : 0 ≤ m := by
          have hp_pos : (0 : ℤ) < (p : ℤ) := by have := (hE_prop p hp_big).1; omega
          nlinarith
        refine ⟨m.toNat, ?_⟩
        have : (q.toNat : ℤ) = (p : ℤ) * (m.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hq_pos.le, Int.toNat_of_nonneg hm_nn]
          dsimp only [q]; ring
        exact_mod_cast this
      exact ⟨q, hq_mem, hq_pos, hdvd⟩
    have hsum_le_double :
        ∑ p ∈ Pwin, w p ≤
          ∑ q ∈ Qset, ∑ p ∈ Pwin.filter (fun p => p ∣ q.toNat), Real.log (p : ℝ) / t := by
      have h1 : ∑ p ∈ Pwin, w p ≤ ∑ p ∈ Pwin, Real.log (p : ℝ) / t := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpA := hA p (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        dsimp only [w]
        rw [div_le_div_iff₀ (by exact_mod_cast hpA.1.pos) ht]
        linarith [hpA.2.2.2.2.2]
      have h2 : ∑ p ∈ Pwin, Real.log (p : ℝ) / t ≤
          ∑ p ∈ Pwin, ∑ q ∈ Qset, if p ∣ q.toNat then Real.log (p : ℝ) / t else 0 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨q₀, hq₀, _, hdvd₀⟩ := hcover p hp
        have hle := Finset.single_le_sum
          (f := fun q => if p ∣ q.toNat then Real.log (p : ℝ) / t else 0)
          (fun q _ => by
            split_ifs
            · have hpA := hA p (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
              have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpA.1.one_lt.le
              exact div_nonneg (Real.log_nonneg this) ht.le
            · exact le_rfl) hq₀
        simpa [hdvd₀] using hle
      rw [Finset.sum_comm] at h2
      have h3 : ∑ q ∈ Qset, ∑ p ∈ Pwin, (if p ∣ q.toNat then Real.log (p : ℝ) / t else 0) =
          ∑ q ∈ Qset, ∑ p ∈ Pwin.filter (fun p => p ∣ q.toNat), Real.log (p : ℝ) / t :=
        Finset.sum_congr rfl fun q _ => (Finset.sum_filter _ _).symm
      linarith
    have hper_q : ∀ q ∈ Qset,
        ∑ p ∈ Pwin.filter (fun p => p ∣ q.toNat), Real.log (p : ℝ) / t ≤ 2 := by
      intro q hq
      have hq_lo : z - R ≤ (q : ℝ) := le_trans (Int.le_ceil _) (by exact_mod_cast (Finset.mem_Icc.mp hq).1)
      have hq_hi : (q : ℝ) ≤ z + R := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hq).2) (Int.floor_le _)
      have hq_pos : 0 < q.toNat := by
        have : (1 : ℝ) ≤ (q : ℝ) := by linarith
        have : (1 : ℤ) ≤ q := by exact_mod_cast this
        omega
      have hq_cast : (q.toNat : ℝ) = (q : ℝ) := by
        have : (1 : ℝ) ≤ (q : ℝ) := by linarith
        have : (0 : ℤ) ≤ q := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (q : ℝ))
        exact_mod_cast Int.toNat_of_nonneg this
      rw [← Finset.sum_div, div_le_iff₀ ht]
      have hlog := sum_log_prime_divisors_le hq_pos Pwin fun p hp =>
        (hA p (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)).1
      have hlog_q : Real.log (q.toNat : ℝ) ≤ 2 * t := by
        rw [hq_cast]
        have hleN2 : (q : ℝ) ≤ Real.exp (2 * t) := by
          have : N ^ 2 = Real.exp (2 * t) := by dsimp only [N]; rw [← Real.exp_nat_mul]; congr 1
          linarith
        have := Real.log_le_log (by linarith) hleN2
        rwa [Real.log_exp] at this
      linarith
    have hQcard : (Qset.card : ℝ) ≤ 3 * R := card_int_window_le (by rw [hR_eq]; dsimp only [B]; norm_num; nlinarith)
    calc ∑ p ∈ Pwin, w p
        ≤ ∑ q ∈ Qset, ∑ p ∈ Pwin.filter (fun p => p ∣ q.toNat), Real.log (p : ℝ) / t := hsum_le_double
      _ ≤ ∑ _q ∈ Qset, (2 : ℝ) := Finset.sum_le_sum hper_q
      _ = (Qset.card : ℝ) * 2 := by simp
      _ ≤ (3 * R) * 2 := by linarith
      _ = 1200 * Real.sqrt B * t := by rw [hR_eq]; ring
  have htest := weighted_freq_test ht10k hgap (by dsimp only [L, B]; exact le_rfl)
    (by linarith) hE_prop hw_pos hw_le (by positivity) hwin
  have hmax : max (8 * L) (2 * (1200 * Real.sqrt B * t)) ≤ (8 * B + 2400 * Real.sqrt B) * t := by
    rw [max_le_iff]
    dsimp only [L]
    constructor <;> nlinarith [Real.sqrt_nonneg B]
  exact htest.trans hmax

private lemma h1_partB_band {t : ℝ} {A : Multiset ℕ} {j : ℕ}
    (ht10k : 10000 ≤ t)
    (hlogt_ge : 2 * (10 ^ 10 : ℝ) ≤ Real.log t)
    (hA : ∀ p ∈ A, Nat.Prime p ∧ max t (t * Real.log t) < (p : ℝ) ∧ (p : ℝ) < Real.exp t ∧
      Real.log (p : ℝ) < (A.count p : ℝ) ∧ A.count p < p ∧
      t * (A.count p : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ))
    (hgap : ∀ S ≤ A, (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 →
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 - Real.exp (-t))
    (hℓ_ub : (2 : ℝ) ^ j * ((10 ^ 10 : ℝ) * t) ≤ 2 * Real.exp t) :
    let B : ℝ := 10 ^ 10
    let L : ℝ := B * t
    let P_sml : Finset ℕ := A.toFinset.filter fun p => (A.count p : ℝ) / (p : ℝ) < 1 / L
    let band_j : Finset ℕ :=
      P_sml.filter fun p =>
        1 / ((2 : ℝ) ^ j * L) ≤ (A.count p : ℝ) / (p : ℝ) ∧
        (A.count p : ℝ) / (p : ℝ) ≤ 2 / ((2 : ℝ) ^ j * L)
    ∑ p ∈ band_j, (A.count p : ℝ) / (p : ℝ) ≤
      20 + 4800 * t / (Real.sqrt B * Real.log t) * ((1 / Real.sqrt 2) ^ j) := by
  classical
  intro B L P_sml band_j
  have ht : 0 < t := by linarith
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  set N : ℝ := Real.exp t
  have hL_pos : 0 < L := by positivity
  have hN_big : t ^ 4 ≤ N := exp_ge_linear_sq (by linarith)
  set ℓ : ℝ := (2 : ℝ) ^ j * L
  have hℓ_ge_L : L ≤ ℓ := by
    dsimp only [ℓ]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le hL_pos hℓ_ge_L
  let B_lo : Finset ℕ := band_j.filter fun (p : ℕ) => (p : ℝ) < 2 * ℓ
  let B_hi : Finset ℕ := band_j.filter fun (p : ℕ) => 2 * ℓ ≤ (p : ℝ)
  have hB_split :
      ∑ p ∈ band_j, (A.count p : ℝ) / (p : ℝ) =
        (∑ p ∈ B_lo, (A.count p : ℝ) / (p : ℝ)) + (∑ p ∈ B_hi, (A.count p : ℝ) / (p : ℝ)) := by
    have hdisj : Disjoint B_lo B_hi := by
      rw [Finset.disjoint_left]; intro p h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hunion : B_lo ∪ B_hi = band_j := by
      ext p; simp only [B_lo, B_hi, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hp => by
        rcases lt_or_ge (p : ℝ) (2 * ℓ) with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩⟩
    rw [← hunion, Finset.sum_union hdisj]
  have hlo_bound : ∑ p ∈ B_lo, (A.count p : ℝ) / (p : ℝ) ≤ 4 := by
    have hsub2 : B_lo ⊆ Finset.Ico 2 (Nat.ceil (2 * ℓ)) := by
      intro p hp
      rw [Finset.mem_Ico]
      have hpA := hA p (Multiset.mem_toFinset.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1)
      exact ⟨hpA.1.two_le, Nat.lt_ceil.mpr (Finset.mem_filter.mp hp).2⟩
    have hcard_le : (B_lo.card : ℝ) ≤ 2 * ℓ := by
      have h1 : B_lo.card ≤ Nat.ceil (2 * ℓ) - 2 :=
        (Finset.card_le_card hsub2).trans_eq (Nat.card_Ico 2 _)
      have hceil2 : 2 ≤ Nat.ceil (2 * ℓ) := by
        have : (2 : ℝ) ≤ (Nat.ceil (2 * ℓ) : ℝ) := le_trans (by dsimp only [L, B] at hℓ_ge_L; linarith) (Nat.le_ceil _)
        exact_mod_cast this
      have h2 : (B_lo.card : ℝ) ≤ (Nat.ceil (2 * ℓ) : ℝ) - 2 := by
        have : (B_lo.card : ℝ) ≤ ((Nat.ceil (2 * ℓ) - 2 : ℕ) : ℝ) := by exact_mod_cast h1
        rwa [Nat.cast_sub hceil2, Nat.cast_ofNat] at this
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * ℓ)]
    calc ∑ p ∈ B_lo, (A.count p : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ B_lo, (2 / ℓ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
      _ = (B_lo.card : ℝ) * (2 / ℓ) := by simp
      _ ≤ (2 * ℓ) * (2 / ℓ) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 4 := by field_simp [hℓ_pos.ne']; ring
  have hhi_bound : ∑ p ∈ B_hi, (A.count p : ℝ) / (p : ℝ) ≤
      16 + 4800 * t / (Real.sqrt B * Real.log t) * ((1 / Real.sqrt 2) ^ j) := by
    have hE_prop : ∀ p ∈ B_hi, 2 ≤ p ∧ 2 * ℓ ≤ (p : ℝ) ∧ (p : ℝ) / ℓ ≤ (A.count p : ℝ) := by
      intro p hp
      obtain ⟨hp_band, hp2ℓ⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_sml, hm_lb, _⟩ := Finset.mem_filter.mp hp_band
      have hpA := hA p (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp_sml).1)
      have hcnt : (p : ℝ) / ℓ ≤ (A.count p : ℝ) := by
        rw [div_le_iff₀ hℓ_pos]
        rw [div_le_div_iff₀ hℓ_pos (by exact_mod_cast hpA.1.pos)] at hm_lb
        linarith
      exact ⟨hpA.1.two_le, hp2ℓ, hcnt⟩
    have hwin : ∀ z : ℝ, ℓ / (32 * Real.pi) ≤ z → z ≤ N ^ 2 / (2 * Real.pi) →
        ∑ p ∈ B_hi.filter (fun (p : ℕ) => ∃ m : ℤ, |z - (m : ℝ) * (p : ℝ)| ≤ 200 * Real.sqrt (ℓ * t)),
          (1 : ℝ) ≤ 1200 * Real.sqrt (ℓ * t) * t / Real.log t := by
      intro z hz_lb hz_ub
      set R := 200 * Real.sqrt (ℓ * t)
      have hR_le_half : R ≤ ℓ / (64 * Real.pi) := by
        dsimp only [R]
        have hpi : Real.pi < 3.15 := Real.pi_lt_d2
        have hsq : (200 * Real.sqrt (ℓ * t) * (64 * Real.pi)) ^ 2 ≤ ℓ ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          have h1 : (200 * (64 * Real.pi)) ^ 2 ≤ B := by
            have ha : 200 * (64 * Real.pi) ≤ 50000 := by linarith
            have hb : (200 * (64 * Real.pi)) ^ 2 ≤ (50000 : ℝ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) ha 2
            dsimp only [B]; norm_num at hb ⊢; linarith
          have h2 : (200 * (64 * Real.pi)) ^ 2 * (ℓ * t) ≤ ℓ ^ 2 := by
            calc (200 * (64 * Real.pi)) ^ 2 * (ℓ * t)
                ≤ B * (ℓ * t) := mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = (B * t) * ℓ := by ring
              _ ≤ ℓ * ℓ := mul_le_mul_of_nonneg_right hℓ_ge_L hℓ_pos.le
              _ = ℓ ^ 2 := (sq ℓ).symm
          linarith [show 200 ^ 2 * (ℓ * t) * (64 * Real.pi) ^ 2 = (200 * (64 * Real.pi)) ^ 2 * (ℓ * t) by ring]
        rw [le_div_iff₀ (by positivity)]
        nlinarith [Real.sqrt_nonneg (ℓ * t), Real.pi_pos]
      have hz_sub_pos : 1 ≤ z - R := by
        have h1 : ℓ / (64 * Real.pi) ≤ z - R := by
          linarith [show ℓ / (32 * Real.pi) = 2 * (ℓ / (64 * Real.pi)) by ring]
        have hpi : Real.pi < 3.15 := Real.pi_lt_d2
        have h2 : (1 : ℝ) ≤ ℓ / (64 * Real.pi) := by
          rw [le_div_iff₀ (by positivity)]
          dsimp only [L, B] at hℓ_ge_L
          nlinarith
        linarith
      have hz_add_le : z + R ≤ N ^ 2 := by
        have h1 : N ^ 2 / (2 * Real.pi) ≤ N ^ 2 / 6 :=
          div_le_div_of_nonneg_left (sq_nonneg N) (by norm_num) (by linarith [Real.pi_gt_three])
        have h2 : R ≤ ℓ := by
          have : ℓ / (64 * Real.pi) ≤ ℓ := by
            rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
          linarith
        have hN2 : (1 : ℝ) ≤ N := by
          have ha : (1 : ℝ) ≤ t ^ 2 := by nlinarith
          have hb : (1 : ℝ) ≤ t ^ 4 := by nlinarith [sq_nonneg t]
          linarith
        nlinarith
      let Qset : Finset ℤ := Finset.Icc (Int.ceil (z - R)) (Int.floor (z + R))
      let Pwin : Finset ℕ := B_hi.filter fun (p : ℕ) => ∃ m : ℤ, |z - (m : ℝ) * (p : ℝ)| ≤ R
      have hcover : ∀ p ∈ Pwin, ∃ q ∈ Qset, 0 < q ∧ p ∣ q.toNat := by
        intro p hp
        obtain ⟨hp_hi, m, hm⟩ := Finset.mem_filter.mp hp
        have hq_lo : z - R ≤ (m : ℝ) * (p : ℝ) := by linarith [(abs_le.mp hm).2]
        have hq_hi : (m : ℝ) * (p : ℝ) ≤ z + R := by linarith [(abs_le.mp hm).1]
        let q : ℤ := m * (p : ℤ)
        have hqR : (q : ℝ) = (m : ℝ) * (p : ℝ) := by dsimp only [q]; push_cast; rfl
        have hq_mem : q ∈ Qset := by
          rw [Finset.mem_Icc]
          exact ⟨Int.ceil_le.mpr (hqR ▸ hq_lo), Int.le_floor.mpr (hqR ▸ hq_hi)⟩
        have hq_pos : 0 < q := by
          have : (1 : ℝ) ≤ (q : ℝ) := by linarith
          have : (1 : ℤ) ≤ q := by exact_mod_cast this
          omega
        have hdvd : p ∣ q.toNat := by
          have hm_nn : 0 ≤ m := by
            have hp_pos : (0 : ℤ) < (p : ℤ) := by have := (hE_prop p hp_hi).1; omega
            nlinarith
          refine ⟨m.toNat, ?_⟩
          have : (q.toNat : ℤ) = (p : ℤ) * (m.toNat : ℤ) := by
            rw [Int.toNat_of_nonneg hq_pos.le, Int.toNat_of_nonneg hm_nn]
            dsimp only [q]; ring
          exact_mod_cast this
        exact ⟨q, hq_mem, hq_pos, hdvd⟩
      have hsum_le_double :
          ∑ _p ∈ Pwin, (1 : ℝ) ≤
            ∑ q ∈ Qset, ((Pwin.filter (fun p => p ∣ q.toNat)).card : ℝ) := by
        have h2 : ∑ p ∈ Pwin, (1 : ℝ) ≤
            ∑ p ∈ Pwin, ∑ q ∈ Qset, if p ∣ q.toNat then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨q₀, hq₀, _, hdvd₀⟩ := hcover p hp
          have hle := Finset.single_le_sum
            (f := fun q => if p ∣ q.toNat then (1 : ℝ) else 0)
            (fun q _ => by split_ifs <;> norm_num) hq₀
          simpa [hdvd₀] using hle
        rw [Finset.sum_comm] at h2
        have h3 : ∑ q ∈ Qset, ∑ p ∈ Pwin, (if p ∣ q.toNat then (1 : ℝ) else 0) =
            ∑ q ∈ Qset, ((Pwin.filter (fun p => p ∣ q.toNat)).card : ℝ) :=
          Finset.sum_congr rfl fun q _ => by rw [← Finset.sum_filter]; simp
        linarith
      have hper_q : ∀ q ∈ Qset,
          ((Pwin.filter (fun p => p ∣ q.toNat)).card : ℝ) ≤ 2 * t / Real.log t := by
        intro q hq
        have hq_lo : z - R ≤ (q : ℝ) := le_trans (Int.le_ceil _) (by exact_mod_cast (Finset.mem_Icc.mp hq).1)
        have hq_hi : (q : ℝ) ≤ z + R := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hq).2) (Int.floor_le _)
        have hq_pos : 0 < q.toNat := by
          have : (1 : ℝ) ≤ (q : ℝ) := by linarith
          have : (1 : ℤ) ≤ q := by exact_mod_cast this
          omega
        have hq_cast : (q.toNat : ℝ) = (q : ℝ) := by
          have : (0 : ℤ) ≤ q := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (q : ℝ))
          exact_mod_cast Int.toNat_of_nonneg this
        have hlogt_pos : 0 < Real.log t := by linarith
        rw [le_div_iff₀ hlogt_pos]
        have hdiv := card_large_prime_divisors_le (M := t) hq_pos (by linarith) Pwin fun p hp => by
          have hp_hi := (Finset.mem_filter.mp hp).1
          have hpA := hA p (Multiset.mem_toFinset.mp
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp_hi).1).1).1)
          exact ⟨hpA.1, (le_max_left t (t * Real.log t)).trans hpA.2.1.le⟩
        have hlog_q : Real.log (q.toNat : ℝ) ≤ 2 * t := by
          rw [hq_cast]
          have hleN2 : (q : ℝ) ≤ Real.exp (2 * t) := by
            have : N ^ 2 = Real.exp (2 * t) := by dsimp only [N]; rw [← Real.exp_nat_mul]; congr 1
            linarith
          have := Real.log_le_log (by linarith) hleN2
          rwa [Real.log_exp] at this
        exact hdiv.trans hlog_q
      have hQcard : (Qset.card : ℝ) ≤ 3 * R := card_int_window_le (by
        dsimp only [R]; have : (1 : ℝ) ≤ Real.sqrt (ℓ * t) := by
          rw [Real.one_le_sqrt]; dsimp only [L, B] at hℓ_ge_L; nlinarith
        linarith)
      calc ∑ _p ∈ Pwin, (1 : ℝ)
          ≤ ∑ q ∈ Qset, ((Pwin.filter (fun p => p ∣ q.toNat)).card : ℝ) := hsum_le_double
        _ ≤ ∑ _q ∈ Qset, (2 * t / Real.log t) := Finset.sum_le_sum hper_q
        _ = (Qset.card : ℝ) * (2 * t / Real.log t) := by simp
        _ ≤ (3 * R) * (2 * t / Real.log t) :=
            mul_le_mul_of_nonneg_right hQcard (by positivity)
        _ = 1200 * Real.sqrt (ℓ * t) * t / Real.log t := by dsimp only [R]; ring
    have htest := weighted_freq_test ht10k hgap hℓ_ge_L hℓ_ub hE_prop
      (fun _ _ => by norm_num) (fun _ _ => le_rfl) (by positivity) hwin
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at htest
    have hcard_le : (B_hi.card : ℝ) ≤ 8 * ℓ + 2400 * Real.sqrt (ℓ * t) * t / Real.log t := by
      have hmax := htest
      rcases le_total (8 * ℓ) (2 * (1200 * Real.sqrt (ℓ * t) * t / Real.log t)) with h | h
      · rw [max_eq_right h] at hmax
        linarith [show 2 * (1200 * Real.sqrt (ℓ * t) * t / Real.log t) =
          2400 * Real.sqrt (ℓ * t) * t / Real.log t by ring]
      · rw [max_eq_left h] at hmax; linarith [show 0 ≤ 2400 * Real.sqrt (ℓ * t) * t / Real.log t by positivity]
    have hgeom_eq :
        (2 / ℓ) * (2400 * Real.sqrt (ℓ * t) * t / Real.log t) =
          4800 * t / (Real.sqrt B * Real.log t) * ((1 / Real.sqrt 2) ^ j) := by
      have hsqrt_2j : Real.sqrt ((2 : ℝ) ^ j) = (Real.sqrt 2) ^ j := by
        rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm,
          pow_mul, Real.sq_sqrt (by norm_num)]
      have hsqrt_ℓ : Real.sqrt ℓ = (Real.sqrt 2) ^ j * (Real.sqrt B * Real.sqrt t) := by
        dsimp only [ℓ, L]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hB_pos.le, hsqrt_2j]
      have hsqrt_ℓt : Real.sqrt (ℓ * t) = Real.sqrt ℓ * Real.sqrt t := Real.sqrt_mul hℓ_pos.le t
      have hℓ_eq : ℓ = Real.sqrt ℓ * Real.sqrt ℓ := (Real.mul_self_sqrt hℓ_pos.le).symm
      have hdiv : 2 / ℓ = 2 / (Real.sqrt ℓ * Real.sqrt ℓ) := by rw [← hℓ_eq]
      rw [hdiv, hsqrt_ℓt, one_div_pow, hsqrt_ℓ]
      have hsq2_ne : (Real.sqrt 2) ^ j ≠ 0 := by positivity
      have hsqB_ne : Real.sqrt B ≠ 0 := by positivity
      have hsqt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      have hlogt_ne : Real.log t ≠ 0 := by linarith
      field_simp [hsq2_ne, hsqB_ne, hsqt_ne, hlogt_ne]
      ring
    calc ∑ p ∈ B_hi, (A.count p : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ B_hi, (2 / ℓ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
      _ = (B_hi.card : ℝ) * (2 / ℓ) := by simp
      _ ≤ (8 * ℓ + 2400 * Real.sqrt (ℓ * t) * t / Real.log t) * (2 / ℓ) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 16 + (2 / ℓ) * (2400 * Real.sqrt (ℓ * t) * t / Real.log t) := by
          field_simp [hℓ_pos.ne']; ring
      _ = 16 + 4800 * t / (Real.sqrt B * Real.log t) * ((1 / Real.sqrt 2) ^ j) := by
          rw [hgeom_eq]
  linarith

private lemma h1_partB {t : ℝ} {A : Multiset ℕ}
    (ht10k : 10000 ≤ t)
    (hlogt_ge : 2 * (10 ^ 10 : ℝ) ≤ Real.log t)
    (hA : ∀ p ∈ A, Nat.Prime p ∧ max t (t * Real.log t) < (p : ℝ) ∧ (p : ℝ) < Real.exp t ∧
      Real.log (p : ℝ) < (A.count p : ℝ) ∧ A.count p < p ∧
      t * (A.count p : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ))
    (hgap : ∀ S ≤ A, (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 →
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 - Real.exp (-t)) :
    let B : ℝ := 10 ^ 10
    let L : ℝ := B * t
    ∑ p ∈ A.toFinset.filter (fun p => (A.count p : ℝ) / (p : ℝ) < 1 / L),
      (A.count p : ℝ) / (p : ℝ) ≤ 200 * t := by
  classical
  intro B L
  have ht : 0 < t := by linarith
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  set N : ℝ := Real.exp t
  have hN_pos : 0 < N := Real.exp_pos t
  have hL_pos : 0 < L := by positivity
  let P_sml : Finset ℕ := A.toFinset.filter fun p => (A.count p : ℝ) / (p : ℝ) < 1 / L
  let J : ℕ := Nat.ceil (2 * t) + 1
  let scales : Finset ℕ := (Finset.Ico 1 J).filter fun j => (2 : ℝ) ^ j * L ≤ 2 * N
  let band (j : ℕ) : Finset ℕ :=
    P_sml.filter fun p =>
      1 / ((2 : ℝ) ^ j * L) ≤ (A.count p : ℝ) / (p : ℝ) ∧
      (A.count p : ℝ) / (p : ℝ) ≤ 2 / ((2 : ℝ) ^ j * L)
  have hcover_sml : P_sml ⊆ scales.biUnion band := by
    intro p hp
    obtain ⟨hp_all, hltL⟩ := Finset.mem_filter.mp hp
    have hpA := hA p (Multiset.mem_toFinset.mp hp_all)
    have hcnt_pos : 1 ≤ A.count p := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp_all)
    have hm_pos : 0 < (A.count p : ℝ) / (p : ℝ) := by
      have : (0 : ℝ) < (A.count p : ℝ) := by exact_mod_cast hcnt_pos
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpA.1.pos
      positivity
    have hratio_gt1 : 1 < 1 / (L * ((A.count p : ℝ) / (p : ℝ))) := by
      rw [one_lt_div (by positivity)]
      have : (A.count p : ℝ) / (p : ℝ) * L < 1 := by rwa [lt_div_iff₀ hL_pos] at hltL
      linarith
    set X : ℝ := 1 / (L * ((A.count p : ℝ) / (p : ℝ)))
    let k : ℕ := Nat.floor X
    have hk1 : 1 ≤ k := Nat.le_floor (by simpa using hratio_gt1.le)
    let j : ℕ := Nat.log 2 k + 1
    have hj_pow_le : (2 : ℝ) ^ (j - 1) ≤ X := by
      have h1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
      have h2 : ((2 ^ Nat.log 2 k : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
      have h3 : (k : ℝ) ≤ X := Nat.floor_le (by positivity)
      simpa [j] using h2.trans h3
    have hj_pow_gt : X < (2 : ℝ) ^ j := by
      have h1 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
      have h2 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
        have : k + 1 ≤ 2 ^ j := h1
        exact_mod_cast this
      have h3 : X < (k : ℝ) + 1 := Nat.lt_floor_add_one X
      linarith
    have h2pow : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
      have : j = (j - 1) + 1 := by dsimp only [j]; omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hm_lb : 1 / ((2 : ℝ) ^ j * L) ≤ (A.count p : ℝ) / (p : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 < (2 : ℝ) ^ j * (L * ((A.count p : ℝ) / (p : ℝ))) := by
        dsimp only [X] at hj_pow_gt
        rwa [div_lt_iff₀ (by positivity)] at hj_pow_gt
      linarith
    have hm_ub : (A.count p : ℝ) / (p : ℝ) ≤ 2 / ((2 : ℝ) ^ j * L) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (2 : ℝ) ^ (j - 1) * (L * ((A.count p : ℝ) / (p : ℝ))) ≤ 1 := by
        dsimp only [X] at hj_pow_le
        rwa [le_div_iff₀ (by positivity)] at hj_pow_le
      rw [h2pow]
      linarith
    have h2j : (2 : ℝ) ^ j * L ≤ 2 * N := by
      have hm_ge_invN : 1 / N < (A.count p : ℝ) / (p : ℝ) := by
        rw [div_lt_div_iff₀ hN_pos (by exact_mod_cast hpA.1.pos)]
        have h1 : (1 : ℝ) ≤ (A.count p : ℝ) := by exact_mod_cast hcnt_pos
        nlinarith [hpA.2.2.1]
      have hX_lt : X < N / L := by
        dsimp only [X]
        rw [div_lt_div_iff₀ (by positivity) hL_pos]
        have h1 : 1 < ((A.count p : ℝ) / (p : ℝ)) * N := (div_lt_iff₀ hN_pos).mp hm_ge_invN
        have h2 : L * 1 < L * (((A.count p : ℝ) / (p : ℝ)) * N) := mul_lt_mul_of_pos_left h1 hL_pos
        linarith
      rw [h2pow]
      have : (2 : ℝ) ^ (j - 1) * L < N := by
        have := mul_lt_mul_of_pos_right (hj_pow_le.trans_lt hX_lt) hL_pos
        rwa [div_mul_cancel₀ _ hL_pos.ne'] at this
      linarith
    have hj_lt_J : j < J := by
      have hpow_lt : (2 : ℝ) ^ j < (2 : ℝ) ^ (2 * t) := by
        have hL2 : (2 : ℝ) < L := by dsimp only [L, B]; linarith
        have h2j_lt : (2 : ℝ) ^ j * 2 < (2 : ℝ) ^ j * L :=
          mul_lt_mul_of_pos_left hL2 (pow_pos (by norm_num) j)
        have h1 : (2 : ℝ) ^ j < N := by linarith
        have h2 : N < (2 : ℝ) ^ (2 * t) := by
          dsimp only [N]
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          apply Real.exp_lt_exp.mpr
          have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
            have h2' : Real.exp (1 / 2 : ℝ) < 2 := by
              by_contra hge; push Not at hge
              have hsq1 : (2 : ℝ) ^ 2 ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by norm_num) hge 2
              have hsq2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
                rw [← Real.exp_nat_mul]; norm_num
              have h3 := Real.exp_one_lt_d9
              linarith
            have hlog := Real.log_lt_log (Real.exp_pos _) h2'
            rwa [Real.log_exp] at hlog
          have hmul : (1 / 2 : ℝ) * (2 * t) < Real.log 2 * (2 * t) :=
            mul_lt_mul_of_pos_right hlog2_gt (by linarith)
          linarith
        exact h1.trans h2
      have hj_lt : (j : ℝ) < 2 * t := by
        by_contra hge; push Not at hge
        have : (2 : ℝ) ^ (2 * t) ≤ (2 : ℝ) ^ (j : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hge
        rw [Real.rpow_natCast] at this
        linarith
      have : (j : ℝ) < (Nat.ceil (2 * t) : ℝ) + 1 :=
        lt_of_lt_of_le hj_lt (by linarith [Nat.le_ceil (2 * t)])
      exact_mod_cast this
    exact Finset.mem_biUnion.mpr ⟨j,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp only [j]; omega, hj_lt_J⟩, h2j⟩,
      Finset.mem_filter.mpr ⟨hp, hm_lb, hm_ub⟩⟩
  have hband_bound : ∀ j ∈ scales,
      ∑ p ∈ band j, (A.count p : ℝ) / (p : ℝ) ≤
        20 + 4800 * t / (Real.sqrt B * Real.log t) * ((1 / Real.sqrt 2) ^ j) :=
    fun j hj => h1_partB_band ht10k hlogt_ge hA hgap (Finset.mem_filter.mp hj).2
  have hscales_card : (scales.card : ℝ) ≤ 3 * t := by
    have hsub : scales ⊆ Finset.Ico 1 J := Finset.filter_subset _ _
    have h1 : scales.card ≤ J - 1 := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico 1 J)
    have hJ1 : J - 1 = Nat.ceil (2 * t) := by dsimp only [J]; omega
    rw [hJ1] at h1
    have h2 : (scales.card : ℝ) ≤ (Nat.ceil (2 * t) : ℝ) := by exact_mod_cast h1
    linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * t)]
  have hgeom_sum : ∑ j ∈ scales, (1 / Real.sqrt 2) ^ j ≤ 4 := by
    have hsub : scales ⊆ Finset.range J := fun j hj => by
      rw [Finset.mem_range]
      exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
    have h1 : ∑ j ∈ scales, (1 / Real.sqrt 2) ^ j ≤ ∑ j ∈ Finset.range J, (1 / Real.sqrt 2) ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hr_lt1 : 1 / Real.sqrt 2 < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      calc (1 : ℝ) = Real.sqrt 1 := by norm_num
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : ∑ j ∈ Finset.range J, (1 / Real.sqrt 2) ^ j ≤ 1 / (1 - 1 / Real.sqrt 2) := by
      rw [geom_sum_eq hr_lt1.ne]
      have hneg : 1 / Real.sqrt 2 - 1 = -(1 - 1 / Real.sqrt 2) := by ring
      rw [hneg, div_neg, neg_div', div_le_div_iff_of_pos_right (by linarith)]
      linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) J]
    have h3 : 1 / (1 - 1 / Real.sqrt 2) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]
      have hsq2 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
        calc (4 / 3 : ℝ) = Real.sqrt ((4 / 3) ^ 2) := by norm_num
          _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
      have hinv : 1 / Real.sqrt 2 ≤ 3 / 4 := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
        linarith
      linarith
    linarith
  have hbiUnion :
      ∑ p ∈ scales.biUnion band, (A.count p : ℝ) / (p : ℝ) ≤
        ∑ j ∈ scales, ∑ p ∈ band j, (A.count p : ℝ) / (p : ℝ) := by
    induction scales using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hj]
      have huni := Finset.sum_union_inter (s₁ := band j) (s₂ := s.biUnion band)
        (f := fun p => (A.count p : ℝ) / (p : ℝ))
      have hinter_nn : 0 ≤ ∑ p ∈ band j ∩ s.biUnion band, (A.count p : ℝ) / (p : ℝ) :=
        Finset.sum_nonneg fun p _ => by positivity
      linarith
  calc ∑ p ∈ P_sml, (A.count p : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ scales.biUnion band, (A.count p : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover_sml fun p _ _ => by positivity
    _ ≤ ∑ j ∈ scales, ∑ p ∈ band j, (A.count p : ℝ) / (p : ℝ) := hbiUnion
    _ ≤ ∑ j ∈ scales, (20 + 4800 * t / (Real.sqrt B * Real.log t) * ((1 / Real.sqrt 2) ^ j)) :=
        Finset.sum_le_sum hband_bound
    _ = (scales.card : ℝ) * 20 +
          (4800 * t / (Real.sqrt B * Real.log t)) * ∑ j ∈ scales, (1 / Real.sqrt 2) ^ j := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
    _ ≤ (3 * t) * 20 + (4800 * t / (Real.sqrt B * Real.log t)) * 4 := by
        have h1 := mul_le_mul_of_nonneg_left hgeom_sum (by positivity : 0 ≤ 4800 * t / (Real.sqrt B * Real.log t))
        linarith
    _ ≤ 200 * t := by
        have hcoef : 4800 * t / (Real.sqrt B * Real.log t) * 4 ≤ t := by
          have hBsq : Real.sqrt B = 10 ^ 5 := by dsimp only [B]; norm_num
          rw [hBsq]
          have h1 : (1 : ℝ) ≤ Real.log t := by linarith
          have h2 : 4800 * t * 4 ≤ 10 ^ 5 * Real.log t * t := by nlinarith
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith
        linarith

private theorem h1_proof : OMA.R_Erdos312_erdos_312_R3_H1_R1.H1 := by
  classical
  let B : ℝ := 10 ^ 10
  let T₀ : ℝ := Real.exp (2 * B)
  let C_small : ℝ := Real.exp T₀ / Real.log 2
  let C_large : ℝ := 8 * B + 2400 * Real.sqrt B + 200
  refine ⟨C_small + C_large, by positivity, fun t ht A hA hgap => ?_⟩
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hT₀_ge : 10000 ≤ T₀ := by
    have h1 : 1 + 2 * B ≤ Real.exp (2 * B) := by linarith [Real.add_one_le_exp (2 * B)]
    dsimp only [T₀, B] at h1 ⊢
    norm_num at h1 ⊢
    linarith
  by_cases ht_small : t ≤ T₀
  · -- Small t ≤ T₀: trivial bound via p < exp t and count < p
    rw [multiset_mass_eq_finset_sum]
    by_cases hexp2 : Real.exp t ≤ 2
    · have hEmpty : A.toFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hpA := (hA p (Multiset.mem_toFinset.mp hp))
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpA.1.two_le
        linarith [hpA.2.2.1]
      rw [hEmpty, Finset.sum_empty]
      positivity
    · push Not at hexp2
      have hlog2 : Real.log 2 < t := by
        have := Real.log_lt_log (by norm_num) hexp2
        rwa [Real.log_exp] at this
      have hsub2 : A.toFinset ⊆ Finset.Ico 2 (Nat.ceil (Real.exp t)) := by
        intro p hp
        rw [Finset.mem_Ico]
        have hpA := hA p (Multiset.mem_toFinset.mp hp)
        exact ⟨hpA.1.two_le, Nat.lt_ceil.mpr hpA.2.2.1⟩
      have hcard2 : (A.toFinset.card : ℝ) ≤ Real.exp t := by
        have h1' : A.toFinset.card ≤ Nat.ceil (Real.exp t) - 2 :=
          (Finset.card_le_card hsub2).trans_eq (Nat.card_Ico 2 _)
        have hceil2 : 2 ≤ Nat.ceil (Real.exp t) := by
          have : (2 : ℝ) ≤ (Nat.ceil (Real.exp t) : ℝ) := le_trans hexp2.le (Nat.le_ceil _)
          exact_mod_cast this
        have h2' : (A.toFinset.card : ℝ) ≤ (Nat.ceil (Real.exp t) : ℝ) - 2 := by
          have : (A.toFinset.card : ℝ) ≤ ((Nat.ceil (Real.exp t) - 2 : ℕ) : ℝ) := by
            exact_mod_cast h1'
          rwa [Nat.cast_sub hceil2, Nat.cast_ofNat] at this
        linarith [Nat.ceil_lt_add_one (Real.exp_pos t).le]
      calc ∑ p ∈ A.toFinset, (A.count p : ℝ) / (p : ℝ)
          ≤ ∑ _p ∈ A.toFinset, (1 : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpA := hA p (Multiset.mem_toFinset.mp hp)
            rw [div_le_one (by exact_mod_cast hpA.1.pos)]
            exact_mod_cast hpA.2.2.2.2.1.le
        _ = (A.toFinset.card : ℝ) := by simp
        _ ≤ Real.exp t := hcard2
        _ ≤ Real.exp T₀ := Real.exp_le_exp.mpr ht_small
        _ ≤ C_small * t := by
            dsimp only [C_small]
            rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num))]
            nlinarith [Real.exp_pos T₀]
        _ ≤ (C_small + C_large) * t := by nlinarith [show 0 < C_large by positivity]
  · -- Large t > T₀
    push Not at ht_small
    have ht10k : 10000 ≤ t := hT₀_ge.trans ht_small.le
    have hlogt_ge : 2 * B ≤ Real.log t := by
      have := Real.log_le_log (Real.exp_pos _) ht_small.le
      rwa [Real.log_exp] at this
    set L : ℝ := B * t
    rw [multiset_mass_eq_finset_sum]
    let P_all : Finset ℕ := A.toFinset
    let P_big : Finset ℕ := P_all.filter fun p => 1 / L ≤ (A.count p : ℝ) / (p : ℝ)
    let P_sml : Finset ℕ := P_all.filter fun p => (A.count p : ℝ) / (p : ℝ) < 1 / L
    have hP_split :
        ∑ p ∈ P_all, (A.count p : ℝ) / (p : ℝ) =
          (∑ p ∈ P_big, (A.count p : ℝ) / (p : ℝ)) + (∑ p ∈ P_sml, (A.count p : ℝ) / (p : ℝ)) := by
      have hdisj : Disjoint P_big P_sml := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      have hunion : P_big ∪ P_sml = P_all := by
        ext p; simp only [P_big, P_sml, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun hp => by
          rcases le_or_gt (1 / L) ((A.count p : ℝ) / (p : ℝ)) with h | h
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, h⟩⟩
      rw [← hunion, Finset.sum_union hdisj]
    have hPartA : ∑ p ∈ P_big, (A.count p : ℝ) / (p : ℝ) ≤ (8 * B + 2400 * Real.sqrt B) * t :=
      h1_partA ht10k hlogt_ge hA hgap
    have hPartB : ∑ p ∈ P_sml, (A.count p : ℝ) / (p : ℝ) ≤ 200 * t :=
      h1_partB ht10k hlogt_ge hA hgap
    have htotal : ∑ p ∈ P_all, (A.count p : ℝ) / (p : ℝ) ≤ C_large * t := by
      dsimp only [C_large]
      linarith
    have hC_pos : 0 ≤ C_small * t := by positivity
    linarith

end OMA.Proof_Erdos312_R3_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos312_erdos_312_R3_H1_R1.H1 :=
  OMA.Proof_Erdos312_R3_H1_R1_H1.h1_proof
