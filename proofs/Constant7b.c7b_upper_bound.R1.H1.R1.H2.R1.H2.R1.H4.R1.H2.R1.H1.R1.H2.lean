import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1

-- Credit: @Brian-Otten
-- Jacobi theta estimates and translation identities for reduction #373486.

-- Helper lemmas for Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2
namespace LaneOneTheta

open Complex
open scoped Real
noncomputable section

def theta (z : ℂ) : ℂ :=
  exp (π * I * z - π / 4) * jacobiTheta₂ (z + I / 2) I

def E₀ (z : ℂ) : ℂ := exp (π * z ^ 2) * theta z ^ 2

def E₁ (w : ℝ) (z : ℂ) : ℂ :=
  -(1 / (4 * (w : ℂ) ^ 2)) * exp (π * z ^ 2) *
    (π * theta z ^ 2 + (deriv (deriv theta) z * theta z - deriv theta z ^ 2))

def E₂ (w : ℝ) (z : ℂ) : ℂ :=
  (1 / (2 * (w : ℂ))) * exp (π * z ^ 2) *
    ((π / 2 + π * z) * theta z ^ 2 + deriv theta z * theta z)

lemma theta_diff : Differentiable ℂ theta := by
  have hj : Differentiable ℂ (fun z : ℂ => jacobiTheta₂ z I) :=
    fun z => differentiableAt_jacobiTheta₂_fst z (τ := I) (by simp)
  have ht : Differentiable ℂ (fun z : ℂ => jacobiTheta₂ (z + I / 2) I) :=
    hj.comp (differentiable_id.add_const (I / 2))
  have he : Differentiable ℂ (fun z : ℂ => exp (π * I * z - π / 4)) := by fun_prop
  exact he.mul ht

lemma entire (w : ℝ) :
    Differentiable ℂ E₀ ∧ Differentiable ℂ (E₁ w) ∧ Differentiable ℂ (E₂ w) := by
  have h := theta_diff
  have h' := h.deriv
  have h'' := h'.deriv
  unfold E₀ E₁ E₂
  exact ⟨by fun_prop, by fun_prop, by fun_prop⟩

lemma even_theta (z : ℂ) : theta (-z) = theta z := by
  unfold theta
  rw [show -z + I / 2 = -(z - I / 2) by ring, jacobiTheta₂_neg_left,
      show z + I / 2 = z - I / 2 + I by ring, jacobiTheta₂_add_left',
      ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

lemma deriv_zero : deriv theta 0 = 0 := by
  have he : (fun z => theta (-z)) = theta := funext even_theta
  have hd := deriv_comp_neg theta 0
  rw [he, neg_zero] at hd
  exact CharZero.eq_neg_self_iff.mp hd

-- The second coordinate is the logarithmic derivative of the multiplier.
-- Recording it in an additive subgroup handles negative periods as well.
def shifts : AddSubgroup (ℂ × ℂ) where
  carrier := {p | ∃ A : ℂ, ∀ z : ℂ, theta (p.1 + z) = exp (A + p.2 * z) * theta z}
  zero_mem' := by
    refine ⟨0, ?_⟩
    intro z
    simp
  add_mem' := by
    rintro ⟨u, b⟩ ⟨v, c⟩ ⟨A, hA⟩ ⟨D, hD⟩
    refine ⟨A + b * v + D, ?_⟩
    intro z
    change theta (u + v + z) = exp (A + b * v + D + (b + c) * z) * theta z
    change ∀ z, theta (u + z) = exp (A + b * z) * theta z at hA
    change ∀ z, theta (v + z) = exp (D + c * z) * theta z at hD
    rw [add_assoc, hA, hD, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  neg_mem' := by
    rintro ⟨u, b⟩ ⟨A, hA⟩
    refine ⟨-A + b * u, ?_⟩
    intro z
    change theta (-u + z) = exp (-A + b * u + -b * z) * theta z
    have h := hA (-u + z)
    change theta (u + (-u + z)) = exp (A + b * (-u + z)) * theta (-u + z) at h
    rw [add_neg_cancel_left] at h
    conv_rhs => rw [h, ← mul_assoc, ← Complex.exp_add,
      show -A + b * u + -b * z + (A + b * (-u + z)) = 0 by ring, exp_zero, one_mul]

lemma shift_one : ((1, 0) : ℂ × ℂ) ∈ shifts := by
  refine ⟨π * I, ?_⟩
  intro z
  change theta (1 + z) = exp (π * I + 0 * z) * theta z
  unfold theta
  rw [show 1 + z + I / 2 = z + I / 2 + 1 by ring, jacobiTheta₂_add_left,
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

lemma shift_I : (I, -2 * π * I) ∈ shifts := by
  refine ⟨-(π : ℂ) * I * I, ?_⟩
  intro z
  change theta (I + z) = exp (-↑π * I * I + -2 * ↑π * I * z) * theta z
  unfold theta
  rw [show I + z + I / 2 = z + I / 2 + I by ring, jacobiTheta₂_add_left',
    ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  ring

lemma shift_gauss (a b : ℤ) :
    ∃ A : ℂ, ∀ z : ℂ, theta ((a : ℂ) + (b : ℂ) * I + z) =
      exp (A + (-2 * π * I * b) * z) * theta z := by
  have h := shifts.add_mem (shifts.zsmul_mem shift_one a) (shifts.zsmul_mem shift_I b)
  have he : a • ((1, 0) : ℂ × ℂ) + b • (I, -2 * π * I) =
      ((a : ℂ) + b * I, -2 * π * I * b) := by
    ext1 <;> simp [zsmul_eq_mul] <;> ring
  rw [he] at h
  exact h

lemma affine_exp_deriv (A B z : ℂ) :
    HasDerivAt (fun x : ℂ => exp (A + B * x)) (exp (A + B * z) * B) z := by
  simpa only [mul_one] using (((hasDerivAt_id' z).const_mul B).const_add A).cexp

lemma first_shift {u A B : ℂ}
    (h : ∀ z, theta (u + z) = exp (A + B * z) * theta z) (z : ℂ) :
    deriv theta (u + z) = exp (A + B * z) * (B * theta z + deriv theta z) := by
  have hd := (theta_diff (u + z)).hasDerivAt.comp_const_add u z
  rw [funext h] at hd
  calc
    _ = exp (A + B * z) * B * theta z + exp (A + B * z) * deriv theta z :=
      hd.unique ((affine_exp_deriv A B z).mul (theta_diff z).hasDerivAt)
    _ = _ := by ring

lemma second_shift {u A B : ℂ}
    (h : ∀ z, theta (u + z) = exp (A + B * z) * theta z) (z : ℂ) :
    deriv (deriv theta) (u + z) = exp (A + B * z) *
      (B ^ 2 * theta z + 2 * B * deriv theta z + deriv (deriv theta) z) := by
  have hd := (theta_diff.deriv (u + z)).hasDerivAt.comp_const_add u z
  rw [funext (first_shift h)] at hd
  have h' := ((theta_diff z).hasDerivAt.const_mul B).add (theta_diff.deriv z).hasDerivAt
  calc
    _ = exp (A + B * z) * B * (B * theta z + deriv theta z) +
        exp (A + B * z) * (B * deriv theta z + deriv (deriv theta) z) :=
      hd.unique ((affine_exp_deriv A B z).mul h')
    _ = _ := by ring

lemma theta_ne {z : ℂ} (hl : (1 / 10 : ℝ) ≤ ‖E₀ z‖) : theta z ≠ 0 := by
  intro h
  norm_num [E₀, h] at hl

lemma ratio₁ (w : ℝ) (hw : 0 < w) (z : ℂ) (hz : theta z ≠ 0) :
    E₁ w z / E₀ z =
      -(1 / (4 * (w : ℂ) ^ 2)) *
        (π + (deriv (deriv theta) z * theta z - deriv theta z ^ 2) / theta z ^ 2) := by
  have hw' : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  have he := exp_ne_zero (π * z ^ 2)
  unfold E₁ E₀
  field_simp
  <;> ring

lemma ratio₂ (w : ℝ) (hw : 0 < w) (z : ℂ) (hz : theta z ≠ 0) :
    E₂ w z / E₀ z =
      (1 / (2 * (w : ℂ))) * (π / 2 + π * z + deriv theta z / theta z) := by
  have hw' : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  have he := exp_ne_zero (π * z ^ 2)
  unfold E₂ E₀
  field_simp
  <;> ring

lemma quotients (w : ℝ) (hw : 0 < w) (a b : ℤ) (z : ℂ) (hz : theta z ≠ 0) :
    E₁ w (a + b * I + z) / E₀ (a + b * I + z) = E₁ w z / E₀ z ∧
    E₂ w (a + b * I + z) / E₀ (a + b * I + z) =
      E₂ w z / E₀ z + ((2 * (a : ℂ) - 2 * (b : ℂ) * I) / 4) * ((π / w : ℝ) : ℂ) := by
  obtain ⟨A, h⟩ := shift_gauss a b
  have hw' : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  have he := exp_ne_zero (A + (-2 * π * I * b) * z)
  have ht : theta ((a : ℂ) + (b : ℂ) * I + z) ≠ 0 := by rw [h]; exact mul_ne_zero he hz
  constructor
  · rw [ratio₁ w hw _ ht, ratio₁ w hw _ hz, second_shift h, first_shift h, h]
    congr 2
    field_simp
    <;> ring
  · rw [ratio₂ w hw _ ht, ratio₂ w hw _ hz, first_shift h, h, Complex.ofReal_div]
    field_simp
    <;> ring

lemma at_origin (w : ℝ) (hw : 0 < w) (hl : (1 / 10 : ℝ) ≤ ‖E₀ 0‖) :
    E₂ w 0 / E₀ 0 = (1 / 4 : ℂ) * ((π / w : ℝ) : ℂ) := by
  rw [ratio₂ w hw _ (theta_ne hl), deriv_zero, zero_div, Complex.ofReal_div]
  try push_cast
  ring

end
end LaneOneTheta

namespace LaneOneTheta
open Complex
open scoped Real
noncomputable section

def weight (z : ℂ) : ℝ := Real.exp (-π * z.im ^ 2) * ‖theta z‖

def normalized (z : ℂ) : ℂ :=
  exp (-(π : ℂ) * (z.im : ℂ) ^ 2) * theta z

lemma norm_normalized (z : ℂ) : ‖normalized z‖ = weight z := by
  unfold normalized weight
  rw [norm_mul, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.norm_exp_ofReal]

def term (z : ℂ) (n : ℤ) : ℂ :=
  exp (-(π : ℂ) * (z.im : ℂ) ^ 2) *
    (exp (π * I * z - π / 4) * jacobiTheta₂_term n (z + I / 2) I)

lemma term_sum (z : ℂ) : HasSum (term z) (normalized z) := by
  exact ((hasSum_jacobiTheta₂_term (z + I / 2) (τ := I) (by simp)).mul_left
    (exp (π * I * z - π / 4))).mul_left (exp (-(π : ℂ) * (z.im : ℂ) ^ 2))

lemma term_norm (z : ℂ) (n : ℤ) :
    ‖term z n‖ = Real.exp (-π * ((n : ℝ) + 1 / 2 + z.im) ^ 2) := by
  unfold term
  rw [norm_mul, norm_mul, norm_jacobiTheta₂_term, Complex.norm_exp, Complex.norm_exp,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, pow_two, div_ofNat_re, div_ofNat_im]
  <;> ring

lemma term_small (z : ℂ) (n : ℤ) : ‖term z n‖ ≤ 1 := by
  rw [term_norm, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)

lemma decay (n : ℕ) (u : ℝ) (hu : (n : ℝ) ≤ u ^ 2) :
    Real.exp (-π * u ^ 2) ≤ (1 / 16 : ℝ) ^ n := by
  have he : 16 ≤ Real.exp π := by
    calc
      (16 : ℝ) ≤ (5 / 2 + 1 / 10 : ℝ) ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.exp_one_gt_d9]) _
      _ = Real.exp (3 * 1) := by simpa using (Real.exp_nat_mul 1 3).symm
      _ ≤ Real.exp π := Real.exp_le_exp.mpr (by linarith [Real.pi_gt_d2])
  calc
    _ ≤ Real.exp ((n : ℝ) * -π) := Real.exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_left hu Real.pi_pos.le])
    _ = (1 / Real.exp π) ^ n := by rw [Real.exp_nat_mul, Real.exp_neg, one_div]
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le (by norm_num) he) _

lemma tail (z : ℂ) (hy : |z.im| ≤ 1 / 2) :
    ‖normalized z - (term z 0 + term z (-1))‖ ≤ 2 / 15 := by
  let f : ℕ → ℂ := fun n => term z n + term z (-(n + 1 : ℤ))
  have hs : HasSum f (normalized z) := (term_sum z).nat_add_neg_add_one
  have ht := (hasSum_nat_add_iff' 1).mpr hs
  have hg : HasSum (fun n : ℕ => 2 * (1 / 16 : ℝ) ^ (n + 1)) (2 / 15) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
      (by norm_num)).mul_left (2 * (1 / 16 : ℝ))
    have hterms : (fun n : ℕ => 2 * (1 / 16 : ℝ) ^ (n + 1)) =
        (fun n : ℕ => 2 * (1 / 16 : ℝ) * (1 / 16 : ℝ) ^ n) := by
      funext n
      rw [pow_succ]
      ring
    have hvalue : (2 / 15 : ℝ) = 2 * (1 / 16) * (1 - 1 / 16)⁻¹ := by norm_num
    rw [hterms, hvalue]
    exact h
  have eq : ∑ i ∈ Finset.range 1, f i = term z 0 + term z (-1) := by simp [f]
  rw [eq] at ht
  apply ht.norm_le_of_bounded hg
  intro n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨hl, hr⟩ := abs_le.mp hy
  unfold f
  refine (norm_add_le _ _).trans ?_
  rw [term_norm, term_norm, two_mul]
  apply add_le_add
  · apply decay
    push_cast
    nlinarith [mul_nonneg hn (show 0 ≤ z.im + 1 / 2 by linarith),
      sq_nonneg (z.im + 1 / 2)]
  · apply decay
    push_cast
    nlinarith [mul_nonneg hn (show 0 ≤ 1 / 2 - z.im by linarith),
      sq_nonneg (1 / 2 - z.im)]

lemma strip_upper (z : ℂ) (hy : |z.im| ≤ 1 / 2) : weight z ≤ 3 := by
  rw [← norm_normalized]
  have h := norm_sub_norm_le (normalized z) (term z 0 + term z (-1))
  linarith [tail z hy, norm_add_le (term z 0) (term z (-1)), term_small z 0, term_small z (-1)]


lemma leading_re (z : ℂ) :
    (term z 0 + term z (-1)).re =
      (‖term z 0‖ + ‖term z (-1)‖) * Real.cos (π * z.re) := by
  rw [Complex.add_re, add_mul]
  congr 1
  · unfold term jacobiTheta₂_term
    rw [← Complex.exp_add, ← Complex.exp_add, Complex.exp_re, Complex.norm_exp]
    congr 2
    simp [pow_two, Complex.mul_re, Complex.mul_im, div_ofNat_im]
    <;> ring
  · unfold term jacobiTheta₂_term
    rw [← Complex.exp_add, ← Complex.exp_add, Complex.exp_re, Complex.norm_exp,
      ← Real.cos_neg (π * z.re)]
    congr 2
    simp [pow_two, Complex.mul_re, Complex.mul_im, div_ofNat_im]
    <;> ring

lemma leading_size (z : ℂ) (hy : |z.im| ≤ 1 / 4) :
    2 / 3 ≤ ‖term z 0‖ + ‖term z (-1)‖ := by
  rw [term_norm, term_norm]
  push_cast
  let x := -π * (0 + 1 / 2 + z.im) ^ 2
  let y := -π * (-1 + 1 / 2 + z.im) ^ 2
  have hxy : -2 ≤ x + y := by
    have hs : z.im ^ 2 ≤ 1 / 16 := by
      obtain ⟨hl, hr⟩ := abs_le.mp hy
      nlinarith
    unfold x y
    nlinarith [mul_le_mul_of_nonneg_left hs Real.pi_pos.le, Real.pi_lt_d2]
  have aux (t : ℝ) : Real.exp (-1) * (t + 1 + 1) ≤ Real.exp t := by
    calc
      _ ≤ Real.exp (-1) * Real.exp (t + 1) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = Real.exp t := by rw [← Real.exp_add]; ring_nf
  change 2 / 3 ≤ Real.exp x + Real.exp y
  nlinarith [aux x, aux y, Real.exp_neg_one_gt_d9,
    mul_le_mul_of_nonneg_left hxy (Real.exp_pos (-1)).le]

lemma local_lower (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) : 1 / 3 ≤ weight z := by
  have hy := (abs_im_le_norm z).trans hz
  have hx := (abs_re_le_norm z).trans hz
  have hc : 7 / 10 ≤ Real.cos (π * z.re) := by
    have hp : |π * z.re| ≤ π / 4 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
    rw [← Real.cos_abs]
    refine le_trans ?_ (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [Real.pi_pos] : π / 4 ≤ π) hp)
    rw [Real.cos_pi_div_four]
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hs : 7 / 15 ≤ (term z 0 + term z (-1)).re := by
    rw [leading_re]
    nlinarith [mul_le_mul (leading_size z hy) hc (by norm_num)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have ht := tail z (by linarith)
  rw [← norm_normalized]
  have hr := (abs_le.mp ((abs_re_le_norm _).trans ht)).1
  rw [Complex.sub_re] at hr
  linarith [Complex.re_le_norm (normalized z)]

lemma weight_one : Function.Periodic weight 1 := by
  intro z
  have h : theta (z + 1) = exp (π * I) * theta z := by
    unfold theta
    rw [show z + 1 + I / 2 = z + I / 2 + 1 by ring, jacobiTheta₂_add_left,
      ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  unfold weight
  rw [h, norm_mul, Complex.norm_exp]
  simp

lemma weight_I : Function.Periodic weight I := by
  intro z
  have h : theta (z + I) = exp (-(π : ℂ) * I * I + -2 * π * I * z) * theta z := by
    unfold theta
    rw [show z + I + I / 2 = z + I / 2 + I by ring, jacobiTheta₂_add_left',
      ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    ring
  unfold weight
  rw [h, norm_mul, Complex.norm_exp, ← mul_assoc, ← Real.exp_add]
  congr 2
  simp [Complex.mul_re, Complex.mul_im]
  <;> ring

lemma global_upper (z : ℂ) : weight z ≤ 3 := by
  let b : ℤ := ⌊z.im + 1 / 2⌋
  have hb : |(z - b * I).im| ≤ 1 / 2 := by
    simp only [sub_im, mul_I_im, intCast_re]
    have h₁ : (b : ℝ) ≤ z.im + 1 / 2 := Int.floor_le _
    have h₂ : z.im + 1 / 2 < (b : ℝ) + 1 := Int.lt_floor_add_one _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he := (weight_I.int_mul b).sub_eq z
  rw [← he]
  exact strip_upper _ hb

lemma E₀_norm (z : ℂ) :
    ‖E₀ z‖ = Real.exp (π * ‖z‖ ^ 2) * weight z ^ 2 := by
  unfold E₀ weight
  rw [norm_mul, norm_pow, Complex.norm_exp, mul_pow, sq (Real.exp _),
    ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
  congr 2
  rw [Complex.sq_norm, normSq_apply]
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  <;> ring

lemma E₀_lower (a b : ℤ) (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) :
    1 / 10 ≤ ‖E₀ (a + b * I + z)‖ := by
  have h : weight (a + b * I + z) = weight z := by
    rw [show (a : ℂ) + b * I + z = z + (a : ℂ) + b * I by ring, weight_I.int_mul b (z + (a : ℂ))]
    simpa using weight_one.int_mul a z
  rw [E₀_norm, h]
  have he : 1 ≤ Real.exp (π * ‖(a : ℂ) + b * I + z‖ ^ 2) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hw : 1 / 10 ≤ weight z ^ 2 := by nlinarith [local_lower z hz]
  exact hw.trans (le_mul_of_one_le_left (sq_nonneg _) he)

end
end LaneOneTheta

namespace LaneOneTheta
open Complex Metric
open scoped Real ComplexConjugate
noncomputable section

def A (z : ℂ) : ℂ := -(π : ℂ) * (z.im : ℂ) ^ 2
def B (z : ℂ) : ℂ := 2 * (π : ℂ) * I * (z.im : ℂ)

-- Center the Gaussian before differentiating.
def centered (z t : ℂ) : ℂ := exp (A z + B z * t) * theta (z + t)

lemma centered_norm (z t : ℂ) :
    ‖centered z t‖ = Real.exp (π * t.im ^ 2) * weight (z + t) := by
  unfold centered weight
  rw [norm_mul, Complex.norm_exp, ← mul_assoc, ← Real.exp_add]
  congr 2
  simp [A, B, Complex.mul_re, Complex.mul_im, pow_two]
  <;> ring

lemma centered_diff (z : ℂ) : Differentiable ℂ (centered z) := by
  have ht : Differentiable ℂ (fun t => theta (z + t)) :=
    theta_diff.comp (show Differentiable ℂ (fun t : ℂ => z + t) from by fun_prop)
  have he : Differentiable ℂ (fun t : ℂ => exp (A z + B z * t)) := by fun_prop
  exact he.mul ht

lemma centered_d (z t : ℂ) :
    deriv (centered z) t =
      exp (A z + B z * t) * (B z * theta (z + t) + deriv theta (z + t)) := by
  have ht := (theta_diff (z + t)).hasDerivAt.comp_const_add z t
  calc
    _ = exp (A z + B z * t) * B z * theta (z + t) +
        exp (A z + B z * t) * deriv theta (z + t) :=
      ((affine_exp_deriv (A z) (B z) t).mul ht).deriv
    _ = _ := by ring

lemma centered_dd (z : ℂ) :
    deriv (deriv (centered z)) 0 = exp (A z) *
      (B z ^ 2 * theta z + 2 * B z * deriv theta z + deriv (deriv theta) z) := by
  rw [funext (centered_d z)]
  have ht := (theta_diff (z + 0)).hasDerivAt.comp_const_add z 0
  have ht' := (theta_diff.deriv (z + 0)).hasDerivAt.comp_const_add z 0
  have hp := (ht.const_mul (B z)).add ht'
  calc
    _ = exp (A z + B z * 0) * B z * (B z * theta (z + 0) + deriv theta (z + 0)) +
        exp (A z + B z * 0) * (B z * deriv theta (z + 0) + deriv (deriv theta) (z + 0)) :=
      ((affine_exp_deriv (A z) (B z) 0).mul hp).deriv
    _ = _ := by simp only [mul_zero, add_zero]; ring

lemma jet_bounds (z : ℂ) :
    ‖centered z 0‖ ≤ 3 ∧ ‖deriv (centered z) 0‖ ≤ 18 ∧
      ‖deriv (deriv (centered z)) 0‖ ≤ 72 := by
  have hc : ∀ t ∈ sphere (0 : ℂ) (1 / 2), ‖centered z t‖ ≤ 9 := by
    intro t ht
    have htn : ‖t‖ = 1 / 2 := by simpa [mem_sphere_iff_norm] using ht
    have him : |t.im| ≤ 1 / 2 := (abs_im_le_norm t).trans htn.le
    have hs : t.im ^ 2 ≤ 1 / 4 := by
      obtain ⟨hl, hr⟩ := abs_le.mp him
      nlinarith
    have he : Real.exp (π * t.im ^ 2) ≤ 3 :=
      (Real.exp_le_exp.mpr (show π * t.im ^ 2 ≤ 1 by
        nlinarith [mul_le_mul_of_nonneg_left hs Real.pi_pos.le, Real.pi_lt_d2])).trans
        Real.exp_one_lt_three.le
    rw [centered_norm]
    have hn : 0 ≤ weight (z + t) := by unfold weight; positivity
    exact (mul_le_mul he (global_upper _) hn (by norm_num)).trans (by norm_num)
  have hd : DiffContOnCl ℂ (centered z) (ball 0 (1 / 2)) := (centered_diff z).diffContOnCl
  refine ⟨?_, ?_, ?_⟩
  · rw [centered_norm]
    simpa using global_upper z
  · have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hd hc
    norm_num at h
    exact h
  · have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by norm_num) hd hc
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
    norm_num [Nat.factorial] at h
    exact h

def factor (z : ℂ) : ℂ := exp (π * z ^ 2 - 2 * A z)

lemma factor_norm (z : ℂ) : ‖factor z‖ = Real.exp (π * ‖z‖ ^ 2) := by
  rw [factor, Complex.norm_exp, Complex.sq_norm, normSq_apply]
  congr 1
  simp [A, pow_two, Complex.mul_re, Complex.mul_im]
  <;> ring

lemma factor_cancel (z : ℂ) : factor z * exp (A z) ^ 2 = exp (π * z ^ 2) := by
  rw [factor, pow_two (exp (A z)), ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

lemma factor₁ (w : ℝ) (z : ℂ) :
    E₁ w z = -(1 / (4 * (w : ℂ) ^ 2)) * factor z *
      ((π : ℂ) * centered z 0 ^ 2 +
        (deriv (deriv (centered z)) 0 * centered z 0 - deriv (centered z) 0 ^ 2)) := by
  rw [E₁, ← factor_cancel z, centered_dd, centered_d]
  simp only [centered, mul_zero, add_zero]
  ring

lemma factor₂ (w : ℝ) (z : ℂ) :
    E₂ w z = (1 / (2 * (w : ℂ))) * factor z *
      (((π : ℂ) / 2 + π * conj z) * centered z 0 ^ 2 +
        deriv (centered z) 0 * centered z 0) := by
  have hid : (π : ℂ) * conj z + B z = π * z := by
    rw [Complex.ext_iff]
    constructor <;> simp [B, Complex.mul_re, Complex.mul_im] <;> ring
  rw [E₂, ← factor_cancel z, centered_d, ← hid]
  simp only [centered, mul_zero, add_zero]
  try push_cast
  ring


lemma coeff₁ (w : ℝ) (hw : 1 ≤ w) :
    ‖-(1 / (4 * (w : ℂ) ^ 2))‖ ≤ 1 := by
  rw [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < w)]
  exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
    (show (1 : ℝ) ≤ 4 * w ^ 2 by nlinarith) |>.trans (by norm_num)

lemma coeff₂ (w : ℝ) (hw : 1 ≤ w) :
    ‖1 / (2 * (w : ℂ))‖ ≤ 1 := by
  rw [norm_div, norm_one, norm_mul, Complex.norm_two, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith : 0 < w)]
  exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
    (show (1 : ℝ) ≤ 2 * w by linarith)).trans (by norm_num)

lemma pi_norm : ‖(π : ℂ)‖ ≤ 4 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  linarith [Real.pi_lt_d2]

lemma growth₀ (z : ℂ) : ‖E₀ z‖ ≤ (10 : ℝ) ^ 6 * Real.exp (π * ‖z‖ ^ 2) := by
  rw [E₀_norm, mul_comm]
  have hw : 0 ≤ weight z := by unfold weight; positivity
  exact mul_le_mul_of_nonneg_right (by nlinarith [global_upper z]) (Real.exp_pos _).le

lemma growth₁ (w : ℝ) (hw : 1 ≤ w) (z : ℂ) :
    ‖E₁ w z‖ ≤ (10 : ℝ) ^ 6 * Real.exp (π * ‖z‖ ^ 2) := by
  obtain ⟨h0, h1, h2⟩ := jet_bounds z
  have hp := pi_norm
  have hinner : ‖(π : ℂ) * centered z 0 ^ 2 +
      (deriv (deriv (centered z)) 0 * centered z 0 - deriv (centered z) 0 ^ 2)‖ ≤
      (10 : ℝ) ^ 6 := by
    refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_sub_le _ _)).trans ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    calc
      _ ≤ 4 * (3 : ℝ) ^ 2 + (72 * 3 + 18 ^ 2) := by gcongr
      _ ≤ _ := by norm_num
  rw [factor₁, norm_mul, norm_mul, factor_norm]
  calc
    _ ≤ 1 * Real.exp (π * ‖z‖ ^ 2) * (10 : ℝ) ^ 6 := by
      have hh := coeff₁ w hw
      gcongr
    _ = _ := by ring

lemma growth₂ (w : ℝ) (hw : 1 ≤ w) (z : ℂ) :
    ‖E₂ w z‖ ≤ (10 : ℝ) ^ 6 * (1 + ‖z‖) * Real.exp (π * ‖z‖ ^ 2) := by
  obtain ⟨h0, h1, _⟩ := jet_bounds z
  have hp := pi_norm
  have hlin : ‖(π : ℂ) / 2 + π * conj z‖ ≤ 2 + 4 * ‖z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_two, norm_mul, Complex.norm_conj]
    nlinarith [mul_le_mul_of_nonneg_right hp (norm_nonneg z)]
  have hinner : ‖((π : ℂ) / 2 + π * conj z) * centered z 0 ^ 2 +
      deriv (centered z) 0 * centered z 0‖ ≤ (10 : ℝ) ^ 6 * (1 + ‖z‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    calc
      _ ≤ (2 + 4 * ‖z‖) * 3 ^ 2 + 18 * 3 := by gcongr
      _ ≤ _ := by linarith [norm_nonneg z]
  rw [factor₂, norm_mul, norm_mul, factor_norm]
  calc
    _ ≤ 1 * Real.exp (π * ‖z‖ ^ 2) * ((10 : ℝ) ^ 6 * (1 + ‖z‖)) := by
      have hh := coeff₂ w hw
      gcongr
    _ = _ := by ring

end
end LaneOneTheta

namespace LaneOneTheta
open Real Complex Metric Set Filter Topology

private noncomputable def ω₀ : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.lean (@bigdegenenergy)
private lemma ω₀_bounds : 1 ≤ ω₀ ∧ ω₀ ≤ 2 := by
  have hdom_ii : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 1 := by
    have h1 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (r := -(1 / 2 : ℝ)) (by norm_num)
    simpa using (h1.comp_sub_left 1).symm
  have hdom_on : MeasureTheory.IntegrableOn (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ))) (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hdom_ii
  have hdom_val : ∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ (-(1 / 2 : ℝ)) = 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_sub_left (f := fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (a := (0 : ℝ)) (b := 1) 1
    simp only [sub_zero, sub_self] at hcomp
    rw [hcomp, integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))]
    norm_num
  have h1_on : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
    MeasureTheory.integrableOn_const (hs := by simp)
  have h1_val : ∫ _t in Set.Ioo (0 : ℝ) 1, (1 : ℝ) = 1 := by
    simp
  have hf_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 1 ≤ 1 / Real.sqrt (1 - t ^ 4) ∧
      1 / Real.sqrt (1 - t ^ 4) ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have ht4 : t ^ 4 ≤ t := by
      have h1 : t ^ 3 ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
      nlinarith [ht.1]
    have h1t4 : 1 - t ≤ 1 - t ^ 4 := by linarith
    have h0 : 0 < 1 - t ^ 4 := lt_of_lt_of_le h1t h1t4
    have hsq_pos : 0 < Real.sqrt (1 - t ^ 4) := Real.sqrt_pos.mpr h0
    constructor
    · rw [one_le_div hsq_pos, Real.sqrt_le_one]
      nlinarith [pow_nonneg ht.1.le 4]
    · rw [Real.rpow_neg h1t.le, ← Real.sqrt_eq_rpow, one_div]
      exact inv_anti₀ (Real.sqrt_pos.mpr h1t) (Real.sqrt_le_sqrt h1t4)
  have hf_on : MeasureTheory.IntegrableOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) := by
    have hcont_on : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) := by
      refine ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop)) fun t ht => ?_
      have h0 : 0 < 1 - t ^ 4 := sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 (by decide))
      exact (Real.sqrt_pos.mpr h0).ne'
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4))
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      hcont_on.aestronglyMeasurable measurableSet_Ioo
    refine hdom_on.mono' hmeas (Filter.Eventually.mono (MeasureTheory.ae_restrict_mem measurableSet_Ioo) fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (hf_le t ht).2
  constructor
  · rw [← h1_val]
    exact MeasureTheory.setIntegral_mono_on h1_on hf_on measurableSet_Ioo fun t ht => (hf_le t ht).1
  · rw [← hdom_val]
    exact MeasureTheory.setIntegral_mono_on hf_on hdom_on measurableSet_Ioo fun t ht => (hf_le t ht).2

theorem result : OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  obtain ⟨hl, hu⟩ := ω₀_bounds
  have hw : 0 < ω₀ := zero_lt_one.trans_le hl
  obtain ⟨hd0, hd1, hd2⟩ := entire ω₀
  have h0 (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) : (1 / 10 : ℝ) ≤ ‖E₀ z‖ := by
    simpa using E₀_lower 0 0 z hz
  refine ⟨hl, hu, hd0, hd1, hd2, growth₀, growth₁ ω₀ hl, growth₂ ω₀ hl, ?_,
    at_origin ω₀ hw (h0 0 (by norm_num))⟩
  intro a b z hz
  exact ⟨E₀_lower a b z hz, quotients ω₀ hw a b z (theta_ne (h0 z hz))⟩

end LaneOneTheta

theorem OMA.solution : OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 :=
  LaneOneTheta.result
